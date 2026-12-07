module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, "Dual Gauss--Legendre
   polynomials", arXiv:2606.11355 (v1), https://arxiv.org/abs/2606.11355. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11355.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# General Dual Polynomial Bases and Dual Lagrange Basis

Formalizes the general dual-basis representation and least-squares optimality properties
(Section 2), the construction of dual polynomial bases and Christoffel--Darboux kernel
identities in terms of orthogonal polynomials (Theorems 2.1 and 2.2), and the explicit
closed-form and orthogonal-expansion formulas for the dual basis of the Lagrange polynomials
(Section 4.3, Theorem 4.1) from Paweł Woźny, *Dual Gauss--Legendre polynomials*.

## Main declarations

* `Papers.arxiv_2606_11355.dualBasis_repr`,
  `Papers.arxiv_2606_11355.dualBasis_leastSquares`: basis representation and positive
  semidefinite least-squares (Pythagorean) optimality for `IsDualBasisOn`.
* `Papers.arxiv_2606_11355.dualPolyBasis_of_ortho`: Theorem 2.1
  constructing the dual basis of any polynomial basis of `Polynomial.degreeLE ℝ m` from
  orthogonal polynomials `q_0, ..., q_m`.
* `Papers.arxiv_2606_11355.christoffelDarbouxKernel_eq_sum_dual`,
  `Papers.arxiv_2606_11355.christoffelDarbouxKernel_eq_quotient`: Theorem 2.2
  (`\label{T:Thm-LW2006-II}` and `\label{E:Ch-D-kernel}`) expressing the Christoffel--Darboux
  kernel both as `∑ i, b_i(x) d_i(y)` and as the quotient `(ℓ_m / (ℓ_{m+1} h_m)) * ...`.
* `Papers.arxiv_2606_11355.dualLagrangePoly`,
  `Papers.arxiv_2606_11355.isDualBasisOn_lagrange`,
  `Papers.arxiv_2606_11355.eval_dualLagrangePoly_eq_sum`,
  `Papers.arxiv_2606_11355.eval_dualLagrangePoly_eq_quotient`: Section 4.3
  (`\label{E:Proof-I}` and `\label{E:Proof-II}`) dual basis of Lagrange polynomials.

## Source correspondence

* Compiled source `GL-dual-basis.tex` (`arXiv:2606.11355v2`):
  - Section 2: `dualBasis_repr`, `dualBasis_leastSquares`.
  - Theorem 2.1: `dualPolyBasis_of_ortho`.
  - Theorem 2.2:
    `christoffelDarbouxKernel_eq_sum_dual`, `christoffelDarbouxKernel_eq_quotient`.
  - Section 4.3:
    `dualLagrangePoly`, `isDualBasisOn_lagrange`, `eval_dualLagrangePoly_eq_sum`,
    `eval_dualLagrangePoly_eq_quotient`.
-/

public section

noncomputable section

open Finset Polynomial

namespace Papers.arxiv_2606_11355

section BilinearHelpers

private lemma bilinear_zero_left {E : Type*} [AddCommGroup E]
    {B : E → E → ℝ} (hB_add : ∀ x y z, B (x + y) z = B x z + B y z) (y : E) :
    B 0 y = 0 := by
  have h := hB_add 0 0 y
  rw [zero_add] at h
  linarith

private lemma bilinear_neg_left {E : Type*} [AddCommGroup E]
    {B : E → E → ℝ} (hB_add : ∀ x y z, B (x + y) z = B x z + B y z) (x y : E) :
    B (-x) y = -B x y := by
  have h := hB_add x (-x) y
  rw [add_neg_cancel, bilinear_zero_left hB_add] at h
  linarith

private lemma bilinear_sub_left {E : Type*} [AddCommGroup E]
    {B : E → E → ℝ} (hB_add : ∀ x y z, B (x + y) z = B x z + B y z) (x₁ x₂ y : E) :
    B (x₁ - x₂) y = B x₁ y - B x₂ y := by
  rw [sub_eq_add_neg, hB_add, bilinear_neg_left hB_add, ← sub_eq_add_neg]

private lemma bilinear_sum_left {E : Type*} [AddCommGroup E]
    {B : E → E → ℝ} (hB_add : ∀ x y z, B (x + y) z = B x z + B y z)
    {ι : Type*} (s : Finset ι) (f : ι → E) (y : E) :
    B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bilinear_zero_left hB_add]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, hB_add, ih]

private lemma bilinear_add_right {E : Type*} [AddCommGroup E]
    {B : E → E → ℝ} (hB_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (hB_symm : ∀ x y, B x y = B y x) (x y₁ y₂ : E) :
    B x (y₁ + y₂) = B x y₁ + B x y₂ := by
  rw [hB_symm, hB_add, hB_symm y₁ x, hB_symm y₂ x]

private lemma bilinear_smul_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : E → E → ℝ} (hB_smul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hB_symm : ∀ x y, B x y = B y x) (c : ℝ) (x y : E) :
    B x (c • y) = c * B x y := by
  rw [hB_symm, hB_smul, hB_symm y x]

private lemma bilinear_sum_right {E : Type*} [AddCommGroup E]
    {B : E → E → ℝ} (hB_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (hB_symm : ∀ x y, B x y = B y x)
    {ι : Type*} (s : Finset ι) (x : E) (g : ι → E) :
    B x (∑ i ∈ s, g i) = ∑ i ∈ s, B x (g i) := by
  rw [hB_symm, bilinear_sum_left hB_add]
  refine sum_congr rfl fun i _ ↦ hB_symm (g i) x

end BilinearHelpers

section GeneralDualBases

/-- Basis representation property of a dual basis (Section 2):
every `f ∈ V` expands in `b` with coefficients `B f (d k)`, i.e.
`f = ∑ k : Fin (m + 1), B f (d k) • b k`. -/
theorem dualBasis_repr {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Submodule ℝ E} {B : E → E → ℝ} {m : ℕ}
    {b d : Fin (m + 1) → E}
    (hDual : IsDualBasisOn V B b d)
    (hB_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (hB_smul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    {f : E} (hf : f ∈ V) :
    f = ∑ k : Fin (m + 1), B f (d k) • b k := by
  rw [isDualBasisOn_iff] at hDual
  obtain ⟨_, hb_span, _, _, hbd⟩ := hDual
  have hf_span : f ∈ Submodule.span ℝ (Set.range b) := hb_span.symm ▸ hf
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf_span
  rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℝ (b i))] at hc
  have hcoeff : ∀ k : Fin (m + 1), B f (d k) = c k := by
    intro k
    rw [← hc, bilinear_sum_left hB_add]
    simp_rw [hB_smul, hbd]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  simp_rw [hcoeff]
  exact hc.symm

/-- Least-squares approximation property of a dual basis (Section 2):
for a positive semidefinite symmetric bilinear form `B`, the dual-basis projection
`pStar = ∑ k : Fin (m + 1), B g (d k) • b k` belongs to `V`, satisfies `B (g - pStar) (b k) = 0`
for all `k`, and minimizes `B (g - p) (g - p)` over `p ∈ V`. -/
theorem dualBasis_leastSquares {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Submodule ℝ E} {B : E → E → ℝ} {m : ℕ}
    {b d : Fin (m + 1) → E}
    (hDual : IsDualBasisOn V B b d)
    (hB_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (hB_smul : ∀ (c : ℝ) x y, B (c • x) y = c * B x y)
    (hB_symm : ∀ x y, B x y = B y x)
    (hB_nonneg : ∀ x, 0 ≤ B x x)
    (g : E) {p : E} (hp : p ∈ V) :
    let pStar : E := ∑ k : Fin (m + 1), B g (d k) • b k
    pStar ∈ V ∧ (∀ k : Fin (m + 1), B (g - pStar) (b k) = 0) ∧
      B (g - pStar) (g - pStar) ≤ B (g - p) (g - p) := by
  intro pStar
  rw [isDualBasisOn_iff] at hDual
  obtain ⟨_, hb_span, _, hd_span, hbd⟩ := hDual
  have hb_mem : ∀ k : Fin (m + 1), b k ∈ V := fun k ↦
    hb_span ▸ Submodule.subset_span ⟨k, rfl⟩
  have hpStar_mem : pStar ∈ V := V.sum_mem fun k _ ↦ V.smul_mem _ (hb_mem k)
  have horth_d : ∀ j : Fin (m + 1), B (g - pStar) (d j) = 0 := by
    intro j
    rw [bilinear_sub_left hB_add]
    have hpStar_dj : B pStar (d j) = B g (d j) := by
      dsimp [pStar]
      rw [bilinear_sum_left hB_add]
      simp_rw [hB_smul, hbd]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    linarith
  have horth_V : ∀ v ∈ V, B (g - pStar) v = 0 := by
    intro v hv
    have hv_span : v ∈ Submodule.span ℝ (Set.range d) := hd_span.symm ▸ hv
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv_span
    rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℝ (d i))] at hc
    rw [← hc, bilinear_sum_right hB_add hB_symm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [bilinear_smul_right hB_smul hB_symm, horth_d j, mul_zero]
  have horth_b : ∀ k : Fin (m + 1), B (g - pStar) (b k) = 0 := fun k ↦
    horth_V (b k) (hb_mem k)
  have hdiff_mem : pStar - p ∈ V := V.sub_mem hpStar_mem hp
  have hcross1 : B (g - pStar) (pStar - p) = 0 := horth_V (pStar - p) hdiff_mem
  have hcross2 : B (pStar - p) (g - pStar) = 0 := by rw [hB_symm, hcross1]
  have hpyth : B (g - p) (g - p) = B (g - pStar) (g - pStar) + B (pStar - p) (pStar - p) := by
    have hsplit : g - p = (g - pStar) + (pStar - p) := by abel
    rw [hsplit, hB_add, bilinear_add_right hB_add hB_symm, bilinear_add_right hB_add hB_symm,
      hcross1, hcross2]
    ring
  refine ⟨hpStar_mem, horth_b, ?_⟩
  linarith [hB_nonneg (pStar - p)]

end GeneralDualBases

section OrthogonalPolynomialHelpers

private lemma poly_bilinear_smul_left {B : ℝ[X] → ℝ[X] → ℝ}
    (hB_smul : ∀ (c : ℝ) f g, B (C c * f) g = c * B f g) (c : ℝ) (f g : ℝ[X]) :
    B (c • f) g = c * B f g := by
  rw [smul_eq_C_mul]
  exact hB_smul c f g

private lemma poly_exists_sum_repr {q : ℕ → ℝ[X]} {m : ℕ}
    (hq_deg : ∀ k ≤ m, (q k).natDegree = k)
    (hq_ne : ∀ k ≤ m, q k ≠ 0) :
    ∀ d ≤ m, ∀ p : ℝ[X], p.natDegree ≤ d →
      ∃ a : ℕ → ℝ, p = ∑ j ∈ Finset.range (d + 1), C (a j) * q j := by
  intro d
  induction d with
  | zero =>
    intro hm p hp
    have hq0_deg : (q 0).natDegree = 0 := hq_deg 0 hm
    have hq0_eq : q 0 = C ((q 0).coeff 0) := eq_C_of_natDegree_eq_zero hq0_deg
    have hq0_c : (q 0).coeff 0 ≠ 0 := by
      intro h0
      apply hq_ne 0 hm
      rw [hq0_eq, h0, map_zero]
    refine ⟨fun _ ↦ p.coeff 0 / (q 0).coeff 0, ?_⟩
    rw [Finset.sum_range_one]
    conv_rhs => enter [2]; rw [hq0_eq]
    rw [← map_mul, div_mul_cancel₀ _ hq0_c]
    exact eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp)
  | succ d ih =>
    intro hm p hp
    have hd1_le : d + 1 ≤ m := hm
    have hq_lc : (q (d + 1)).coeff (d + 1) ≠ 0 := by
      have h := leadingCoeff_ne_zero.mpr (hq_ne (d + 1) hd1_le)
      rwa [leadingCoeff, hq_deg (d + 1) hd1_le] at h
    let α : ℝ := p.coeff (d + 1) / (q (d + 1)).coeff (d + 1)
    let r : ℝ[X] := p - C α * q (d + 1)
    have hr_deg : r.natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [r, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · simp [α, div_mul_cancel₀ _ hq_lc]
      · have hpk : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hlt)
        have hqk : (q (d + 1)).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [hq_deg (d + 1) hd1_le]; exact hlt)
        simp [hpk, hqk]
    obtain ⟨a', ha'⟩ := ih (Nat.le_of_succ_le hm) r hr_deg
    refine ⟨fun j ↦ if j = d + 1 then α else a' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range (d + 1), C (if j = d + 1 then α else a' j) * q j = r := by
      rw [ha']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ d + 1 := Nat.ne_of_lt (Finset.mem_range.mp hj)
      simp [hne]
    rw [hsum]
    simp [r]

private lemma ortho_poly_eq_sum_proj {B : ℝ[X] → ℝ[X] → ℝ}
    (hB_add : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g)
    (hB_smul : ∀ (c : ℝ) f g, B (C c * f) g = c * B f g)
    {q : ℕ → ℝ[X]} {h : ℕ → ℝ} {m : ℕ}
    (hq_deg : ∀ k ≤ m, (q k).natDegree = k)
    (hq_ortho : ∀ i j, i ≤ m → j ≤ m → B (q i) (q j) = if i = j then h i else 0)
    (hh_pos : ∀ k ≤ m, 0 < h k)
    {d : ℕ} (hdm : d ≤ m) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    p = ∑ j ∈ Finset.range (d + 1), C (B p (q j) / h j) * q j := by
  have hq_ne : ∀ k ≤ m, q k ≠ 0 := by
    intro k hk h0
    have h1 := hq_ortho k k hk hk
    rw [h0, bilinear_zero_left hB_add] at h1
    simp only [↓reduceIte] at h1
    linarith [hh_pos k hk]
  obtain ⟨a, ha⟩ := poly_exists_sum_repr hq_deg hq_ne d hdm p hp
  conv_lhs => rw [ha]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hdm
  have hproj : B p (q j) = a j * h j := by
    conv_lhs => rw [ha]
    rw [bilinear_sum_left hB_add]
    simp_rw [hB_smul]
    rw [Finset.sum_eq_single j]
    · rw [hq_ortho j j hjm hjm]
      simp only [↓reduceIte]
    · intro i hi hij
      have him : i ≤ m := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hdm
      rw [hq_ortho i j him hjm]
      simp only [hij, ↓reduceIte, mul_zero]
    · intro hnot
      exact False.elim (hnot hj)
  rw [hproj, mul_div_cancel_right₀ _ (hh_pos j hjm).ne']

private lemma ortho_poly_ortho_of_natDegree_lt {B : ℝ[X] → ℝ[X] → ℝ}
    (hB_add : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g)
    (hB_smul : ∀ (c : ℝ) f g, B (C c * f) g = c * B f g)
    {q : ℕ → ℝ[X]} {h : ℕ → ℝ} {m : ℕ}
    (hq_deg : ∀ k ≤ m, (q k).natDegree = k)
    (hq_ortho : ∀ i j, i ≤ m → j ≤ m → B (q i) (q j) = if i = j then h i else 0)
    (hh_pos : ∀ k ≤ m, 0 < h k)
    {Q : ℝ[X]} {n : ℕ} (hnm : n ≤ m) (hQ : Q = 0 ∨ Q.natDegree < n) :
    B Q (q n) = 0 := by
  rcases hQ with rfl | hdeg
  · exact bilinear_zero_left hB_add _
  · have hq_ne : ∀ k ≤ m, q k ≠ 0 := by
      intro k hk h0
      have h1 := hq_ortho k k hk hk
      rw [h0, bilinear_zero_left hB_add] at h1
      simp only [↓reduceIte] at h1
      linarith [hh_pos k hk]
    have hQm : Q.natDegree ≤ m := by omega
    obtain ⟨a, ha⟩ := poly_exists_sum_repr hq_deg hq_ne Q.natDegree hQm Q le_rfl
    rw [ha, bilinear_sum_left hB_add]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : j < Q.natDegree + 1 := Finset.mem_range.mp hj
    have hjn : j ≠ n := by omega
    have hjm : j ≤ m := by omega
    rw [hB_smul, hq_ortho j n hjm hnm]
    simp only [hjn, ↓reduceIte, mul_zero]

end OrthogonalPolynomialHelpers

section DualPolyBases

/-- Construction of the dual polynomial basis in terms of orthogonal polynomials
(Theorem 2.1, cf. Lemma 2.1 in Lewanowicz & Woźny 2006):
if `b` is a basis of `Polynomial.degreeLE ℝ m` and `q_i = ∑ j, c_{ij} b_j` for orthogonal
polynomials `q_0, ..., q_m` with `B (q_i) (q_j) = δ_{ij} h_i`, then
`d_i = ∑ j, h_j⁻¹ c_{ji} q_j` forms the dual basis of `b` on `Polynomial.degreeLE ℝ m`. -/
theorem dualPolyBasis_of_ortho {B : ℝ[X] → ℝ[X] → ℝ}
    (hB_add : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g)
    (hB_smul : ∀ (c : ℝ) f g, B (C c * f) g = c * B f g)
    (hB_symm : ∀ f g, B f g = B g f)
    {q : ℕ → ℝ[X]} {h : ℕ → ℝ} {m : ℕ}
    (hq_deg : ∀ k ≤ m, (q k).natDegree = k)
    (hq_ortho : ∀ i j, i ≤ m → j ≤ m → B (q i) (q j) = if i = j then h i else 0)
    (hh_pos : ∀ k ≤ m, 0 < h k)
    {b : Fin (m + 1) → ℝ[X]}
    (hb_li : LinearIndependent ℝ b)
    (hb_span : Submodule.span ℝ (Set.range b) = Polynomial.degreeLE ℝ m)
    (c : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hq_eq : ∀ i : Fin (m + 1), q i = ∑ j : Fin (m + 1), C (c i j) * b j) :
    IsDualBasisOn (Polynomial.degreeLE ℝ m) B b
      (fun i : Fin (m + 1) ↦ ∑ j : Fin (m + 1), C ((h j)⁻¹ * c j i) * q j) := by
  rw [isDualBasisOn_iff]
  let d : Fin (m + 1) → ℝ[X] :=
    fun i ↦ ∑ j : Fin (m + 1), C ((h j)⁻¹ * c j i) * q j
  have hq_mem : ∀ j : Fin (m + 1), q j ∈ Polynomial.degreeLE ℝ m := by
    intro j
    rw [mem_degreeLE]
    refine degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_)
    rw [hq_deg j (Nat.lt_succ_iff.mp j.isLt)]
    exact Nat.lt_succ_iff.mp j.isLt
  have hd_mem : ∀ i : Fin (m + 1), d i ∈ Polynomial.degreeLE ℝ m := by
    intro i
    refine (Polynomial.degreeLE ℝ m).sum_mem fun j _ ↦ ?_
    rw [← smul_eq_C_mul]
    exact (Polynomial.degreeLE ℝ m).smul_mem _ (hq_mem j)
  have hb_exp : ∀ r : Fin (m + 1),
      b r = ∑ j : Fin (m + 1), C (B (b r) (q j) / h j) * q j := by
    intro r
    have hbr_mem : b r ∈ Polynomial.degreeLE ℝ m :=
      hb_span ▸ Submodule.subset_span ⟨r, rfl⟩
    have hbr_deg : (b r).natDegree ≤ m :=
      natDegree_le_of_degree_le (mem_degreeLE.mp hbr_mem)
    have hproj := ortho_poly_eq_sum_proj hB_add hB_smul hq_deg hq_ortho hh_pos
      (le_rfl : m ≤ m) (b r) hbr_deg
    rwa [← Fin.sum_univ_eq_sum_range] at hproj
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of c
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun r j ↦ B (b r) (q j) / h j
  have hMN : M * N = 1 := by
    ext i k
    have hik_le : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
    have hkk_le : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
    have hqi : q i = ∑ l : Fin (m + 1), C ((M * N) i l) * q l := by
      have hexp : ∑ j : Fin (m + 1), C (c i j) * b j =
          ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
            C (c i j) * (C (B (b j) (q l) / h l) * q l) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [hb_exp j, Finset.mul_sum]
      rw [hq_eq i, hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_apply]
      simp only [M, N, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hB_qi : B (q i) (q k) = (M * N) i k * h k := by
      conv_lhs => rw [hqi]
      rw [bilinear_sum_left hB_add]
      simp_rw [hB_smul]
      rw [Finset.sum_eq_single k]
      · rw [hq_ortho k k hkk_le hkk_le]
        simp only [↓reduceIte]
      · intro l _ hlk
        have hlk_le : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.isLt
        have hlk_nat : (l : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hlk
        rw [hq_ortho l k hlk_le hkk_le]
        simp only [hlk_nat, ↓reduceIte, mul_zero]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    rw [hq_ortho i k hik_le hkk_le] at hB_qi
    have hhk_ne : h k ≠ 0 := (hh_pos k hkk_le).ne'
    rw [Matrix.one_apply]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte] at hB_qi ⊢
      exact mul_right_cancel₀ hhk_ne (hB_qi.symm.trans (one_mul _).symm)
    · have hik_nat : (i : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hik
      simp only [hik, hik_nat, ↓reduceIte] at hB_qi ⊢
      exact mul_right_cancel₀ hhk_ne (hB_qi.symm.trans (zero_mul _).symm)
  have hNM : N * M = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hMN
  have hbd : ∀ i k : Fin (m + 1), B (b i) (d k) = if i = k then 1 else 0 := by
    intro i k
    dsimp [d]
    rw [bilinear_sum_right hB_add hB_symm]
    have hsum : ∑ j : Fin (m + 1), B (b i) (C ((h j)⁻¹ * c j k) * q j) = (N * M) i k := by
      simp only [Matrix.mul_apply, N, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_eq_C_mul, bilinear_smul_right (poly_bilinear_smul_left hB_smul) hB_symm]
      ring
    rw [hsum, hNM, Matrix.one_apply]
  have hd_li : LinearIndependent ℝ d := by
    rw [Fintype.linearIndependent_iff]
    intro α hα k
    have h0 := congrArg (fun p ↦ B (b k) p) hα
    rw [bilinear_sum_right hB_add hB_symm, hB_symm (b k) 0,
      bilinear_zero_left hB_add] at h0
    simp_rw [bilinear_smul_right (poly_bilinear_smul_left hB_smul) hB_symm, hbd] at h0
    rw [Finset.sum_eq_single k] at h0
    · simpa using h0
    · intro j _ hjk
      simp [Ne.symm hjk]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  have hd_span : Submodule.span ℝ (Set.range d) = Polynomial.degreeLE ℝ m := by
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have hle : Submodule.span ℝ (Set.range d) ≤ Submodule.span ℝ (Set.range b) := by
      rw [hb_span]
      exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hd_mem)
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_eq_card hd_li, finrank_span_eq_card hb_li])
    exact heq.trans hb_span
  exact ⟨hb_li, hb_span, hd_mem, hd_span, hbd⟩

/-- Reproducing-kernel expansion of the Christoffel--Darboux kernel in terms of any polynomial
basis `b` and its dual basis `d` (Theorem 2.2):
`christoffelDarbouxKernel q h (m + 1) x y = ∑ i : Fin (m + 1), (b i).eval x * (d i).eval y`. -/
theorem christoffelDarbouxKernel_eq_sum_dual
    {q : ℕ → ℝ[X]} {h : ℕ → ℝ} {m : ℕ}
    {b : Fin (m + 1) → ℝ[X]}
    (c : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hq_eq : ∀ i : Fin (m + 1), q i = ∑ j : Fin (m + 1), C (c i j) * b j)
    (x y : ℝ) :
    let d : Fin (m + 1) → ℝ[X] :=
      fun j ↦ ∑ i : Fin (m + 1), C ((h i)⁻¹ * c i j) * q i
    christoffelDarbouxKernel q h (m + 1) x y =
      ∑ j : Fin (m + 1), (b j).eval x * (d j).eval y := by
  intro d
  dsimp [d]
  simp_rw [eval_finsetSum, eval_mul, eval_C]
  have hswap :
      ∑ j : Fin (m + 1), (b j).eval x * ∑ i : Fin (m + 1), (h i)⁻¹ * c i j * (q i).eval y =
        ∑ i : Fin (m + 1), (h i)⁻¹ * (q i).eval y *
          ∑ j : Fin (m + 1), c i j * (b j).eval x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hswap, christoffelDarbouxKernel_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hqi_x : (q i).eval x = ∑ j : Fin (m + 1), c i j * (b j).eval x := by
    rw [hq_eq i]
    simp [eval_finsetSum]
  rw [← hqi_x]
  ring

private lemma monic_three_term_recurrence_truncated {B : ℝ[X] → ℝ[X] → ℝ}
    (hB_add : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g)
    (hB_smul : ∀ (c : ℝ) f g, B (C c * f) g = c * B f g)
    (hB_symm : ∀ f g, B f g = B g f)
    (hB_mul_X : ∀ f g, B (X * f) g = B f (X * g))
    {P : ℕ → ℝ[X]} {h' : ℕ → ℝ} {m : ℕ}
    (hP_monic : ∀ k ≤ m + 1, (P k).Monic)
    (hP_deg : ∀ k ≤ m + 1, (P k).natDegree = k)
    (hP_ortho : ∀ i j, i ≤ m + 1 → j ≤ m + 1 → B (P i) (P j) = if i = j then h' i else 0)
    (hh'_pos : ∀ k ≤ m + 1, 0 < h' k)
    {k : ℕ} (hk : k ≤ m) :
    X * P k = P (k + 1) + C (B (X * P k) (P k) / h' k) * P k +
      C (if k = 0 then 0 else h' k / h' (k - 1)) * P (k - 1) := by
  have hk1 : k + 1 ≤ m + 1 := Nat.succ_le_succ hk
  have hXP_monic : (X * P k).Monic := monic_X.mul (hP_monic k (Nat.le_succ_of_le hk))
  have hXP_deg : (X * P k).natDegree = k + 1 := by
    rw [natDegree_X_mul (hP_monic k (Nat.le_succ_of_le hk)).ne_zero,
      hP_deg k (Nat.le_succ_of_le hk)]
  have hproj := ortho_poly_eq_sum_proj hB_add hB_smul hP_deg hP_ortho hh'_pos hk1 (X * P k)
    (le_of_eq hXP_deg)
  have hshift : ∀ j ≤ m, B (X * P (j + 1)) (P j) = h' (j + 1) := by
    intro j hj
    have hj1 : j + 1 ≤ m + 1 := Nat.succ_le_succ hj
    have hdiff_deg : (X * P j - P (j + 1)).natDegree ≤ j + 1 := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (le_of_eq (hP_deg (j + 1) hj1)))
      rw [natDegree_X_mul (hP_monic j (Nat.le_succ_of_le hj)).ne_zero,
        hP_deg j (Nat.le_succ_of_le hj)]
    have hdiff_lt : (X * P j - P (j + 1)) = 0 ∨ (X * P j - P (j + 1)).natDegree < j + 1 := by
      by_cases h0 : X * P j - P (j + 1) = 0
      · exact Or.inl h0
      · refine Or.inr ?_
        by_contra hge
        push Not at hge
        have heq_deg : (X * P j - P (j + 1)).natDegree = j + 1 := le_antisymm hdiff_deg hge
        have hlc : (X * P j - P (j + 1)).leadingCoeff = 0 := by
          rw [leadingCoeff, heq_deg, coeff_sub]
          have h1 : (X * P j).coeff (j + 1) = 1 := by
            have := (monic_X.mul (hP_monic j (Nat.le_succ_of_le hj))).coeff_natDegree
            rwa [natDegree_X_mul (hP_monic j (Nat.le_succ_of_le hj)).ne_zero,
              hP_deg j (Nat.le_succ_of_le hj)] at this
          have h2 : (P (j + 1)).coeff (j + 1) = 1 := by
            have := (hP_monic (j + 1) hj1).coeff_natDegree
            rwa [hP_deg (j + 1) hj1] at this
          rw [h1, h2, sub_self]
        exact (leadingCoeff_ne_zero.mpr h0) hlc
    have hzero := ortho_poly_ortho_of_natDegree_lt hB_add hB_smul hP_deg hP_ortho hh'_pos hj1
      hdiff_lt
    rw [bilinear_sub_left hB_add, hP_ortho (j + 1) (j + 1) hj1 hj1] at hzero
    simp only [↓reduceIte] at hzero
    rw [hB_mul_X, hB_symm]
    linarith
  have htop : B (X * P k) (P (k + 1)) / h' (k + 1) = 1 := by
    rw [hB_mul_X, hB_symm (P k), hshift k hk, div_self (hh'_pos (k + 1) hk1).ne']
  cases k with
  | zero =>
    conv_lhs => rw [hproj, Finset.sum_range_succ, Finset.sum_range_one, htop]
    simp only [↓reduceIte, map_zero, zero_mul, add_zero, map_one, one_mul]
    ring
  | succ r =>
    have hsub : B (X * P (r + 1)) (P r) / h' r = h' (r + 1) / h' r := by
      rw [hshift r (Nat.le_of_succ_le hk)]
    have hlow : ∑ j ∈ Finset.range r, C (B (X * P (r + 1)) (P j) / h' j) * P j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have hXPj_deg : (X * P j).natDegree < r + 1 := by
        rw [natDegree_X_mul (hP_monic j (by omega)).ne_zero, hP_deg j (by omega)]
        omega
      have hint : B (X * P (r + 1)) (P j) = 0 := by
        rw [hB_mul_X, hB_symm]
        exact ortho_poly_ortho_of_natDegree_lt hB_add hB_smul hP_deg hP_ortho hh'_pos
          (Nat.le_succ_of_le hk) (Or.inr hXPj_deg)
      rw [hint]
      simp
    conv_lhs =>
      rw [hproj, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, htop,
        hlow, hsub, zero_add]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_one, one_mul]
    ring

private lemma monic_christoffelDarboux_truncated {B : ℝ[X] → ℝ[X] → ℝ}
    (hB_add : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g)
    (hB_smul : ∀ (c : ℝ) f g, B (C c * f) g = c * B f g)
    (hB_symm : ∀ f g, B f g = B g f)
    (hB_mul_X : ∀ f g, B (X * f) g = B f (X * g))
    {P : ℕ → ℝ[X]} {h' : ℕ → ℝ} {m : ℕ}
    (hP_monic : ∀ k ≤ m + 1, (P k).Monic)
    (hP_deg : ∀ k ≤ m + 1, (P k).natDegree = k)
    (hP_ortho : ∀ i j, i ≤ m + 1 → j ≤ m + 1 → B (P i) (P j) = if i = j then h' i else 0)
    (hh'_pos : ∀ k ≤ m + 1, 0 < h' k) :
    ∀ k ≤ m, ∀ x y : ℝ,
      (x - y) * christoffelDarbouxKernel P h' (k + 1) x y =
        ((P (k + 1)).eval x * (P k).eval y - (P k).eval x * (P (k + 1)).eval y) / h' k := by
  intro k
  induction k with
  | zero =>
    intro hm x y
    have hP0 : P 0 = 1 := eq_one_of_monic_natDegree_zero (hP_monic 0 (Nat.zero_le _))
      (hP_deg 0 (Nat.zero_le _))
    have hx := congrArg (Polynomial.eval x)
      (monic_three_term_recurrence_truncated hB_add hB_smul hB_symm hB_mul_X
        hP_monic hP_deg hP_ortho hh'_pos hm)
    have hy := congrArg (Polynomial.eval y)
      (monic_three_term_recurrence_truncated hB_add hB_smul hB_symm hB_mul_X
        hP_monic hP_deg hP_ortho hh'_pos hm)
    simp only [hP0, eval_X, mul_one, eval_add, eval_C, ↓reduceIte, add_zero] at hx hy
    have hdiff : (P 1).eval x - (P 1).eval y = x - y := by linarith
    rw [christoffelDarbouxKernel_succ, christoffelDarbouxKernel_zero, zero_add, hP0]
    simp only [eval_one, mul_one, one_mul, hdiff]
    ring
  | succ r ih =>
    intro hm x y
    rw [christoffelDarbouxKernel_succ, mul_add, ih (Nat.le_of_succ_le hm) x y]
    have hx := congrArg (Polynomial.eval x)
      (monic_three_term_recurrence_truncated hB_add hB_smul hB_symm hB_mul_X
        hP_monic hP_deg hP_ortho hh'_pos hm)
    have hy := congrArg (Polynomial.eval y)
      (monic_three_term_recurrence_truncated hB_add hB_smul hB_symm hB_mul_X
        hP_monic hP_deg hP_ortho hh'_pos hm)
    simp only [eval_mul, eval_X, eval_add, eval_C, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel] at hx hy
    have hstep :
        (x - y) * ((P (r + 1)).eval x * (P (r + 1)).eval y) =
          ((P (r + 2)).eval x * (P (r + 1)).eval y -
            (P (r + 1)).eval x * (P (r + 2)).eval y) +
            h' (r + 1) / h' r *
              ((P r).eval x * (P (r + 1)).eval y -
                (P (r + 1)).eval x * (P r).eval y) := by
      have h1 : x * (P (r + 1)).eval x * (P (r + 1)).eval y -
          y * (P (r + 1)).eval y * (P (r + 1)).eval x =
          (x - y) * ((P (r + 1)).eval x * (P (r + 1)).eval y) := by ring
      rw [← h1, hx, hy]
      ring
    have hr : h' r ≠ 0 := (hh'_pos r (by omega)).ne'
    have hr1 : h' (r + 1) ≠ 0 := (hh'_pos (r + 1) (by omega)).ne'
    have hmul : (x - y) * ((P (r + 1)).eval x * (P (r + 1)).eval y / h' (r + 1)) =
        (x - y) * ((P (r + 1)).eval x * (P (r + 1)).eval y) / h' (r + 1) := by ring
    rw [hmul, hstep]
    field_simp [hr, hr1]
    ring

/-- Christoffel--Darboux quotient identity for non-monic orthogonal polynomials
(Theorem 2.2): for `x ≠ y`,
`christoffelDarbouxKernel q h (m + 1) x y =`
`((q m).leadingCoeff / ((q (m + 1)).leadingCoeff * h m)) *`
`(((q (m + 1)).eval x * (q m).eval y - (q m).eval x * (q (m + 1)).eval y) / (x - y))`. -/
theorem christoffelDarbouxKernel_eq_quotient
    {B : ℝ[X] → ℝ[X] → ℝ}
    (hB_add : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g)
    (hB_smul : ∀ (c : ℝ) f g, B (C c * f) g = c * B f g)
    (hB_symm : ∀ f g, B f g = B g f)
    (hB_mul_X : ∀ f g, B (X * f) g = B f (X * g))
    {q : ℕ → ℝ[X]} {h : ℕ → ℝ} {m : ℕ}
    (hq_deg : ∀ k ≤ m + 1, (q k).natDegree = k)
    (hq_ortho : ∀ i j, i ≤ m + 1 → j ≤ m + 1 → B (q i) (q j) = if i = j then h i else 0)
    (hh_pos : ∀ k ≤ m + 1, 0 < h k)
    {x y : ℝ} (hxy : x ≠ y) :
    christoffelDarbouxKernel q h (m + 1) x y =
      ((q m).leadingCoeff / ((q (m + 1)).leadingCoeff * h m)) *
        (((q (m + 1)).eval x * (q m).eval y - (q m).eval x * (q (m + 1)).eval y) / (x - y)) := by
  let ℓ : ℕ → ℝ := fun k ↦ (q k).leadingCoeff
  let P : ℕ → ℝ[X] := fun k ↦ C ((ℓ k)⁻¹) * q k
  let h' : ℕ → ℝ := fun k ↦ h k / (ℓ k) ^ 2
  have hℓ_ne : ∀ k ≤ m + 1, ℓ k ≠ 0 := by
    intro k hk h0
    have hq0 : q k = 0 := leadingCoeff_eq_zero.mp h0
    have h1 := hq_ortho k k hk hk
    rw [hq0, bilinear_zero_left hB_add] at h1
    simp only [↓reduceIte] at h1
    linarith [hh_pos k hk]
  have hP_monic : ∀ k ≤ m + 1, (P k).Monic := by
    intro k hk
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (hℓ_ne k hk)]
  have hP_deg : ∀ k ≤ m + 1, (P k).natDegree = k := by
    intro k hk
    rw [natDegree_C_mul (inv_ne_zero (hℓ_ne k hk)), hq_deg k hk]
  have hh'_pos : ∀ k ≤ m + 1, 0 < h' k := fun k hk ↦
    div_pos (hh_pos k hk) (sq_pos_of_ne_zero (hℓ_ne k hk))
  have hP_ortho :
      ∀ i j, i ≤ m + 1 → j ≤ m + 1 → B (P i) (P j) = if i = j then h' i else 0 := by
    intro i j hi hj
    dsimp [P, h']
    rw [hB_smul, ← smul_eq_C_mul,
      bilinear_smul_right (poly_bilinear_smul_left hB_smul) hB_symm, hq_ortho i j hi hj]
    split_ifs with hij
    · subst hij
      have hℓi : ℓ i ≠ 0 := hℓ_ne i hi
      field_simp [hℓi]
    · simp
  have hcd := monic_christoffelDarboux_truncated hB_add hB_smul hB_symm hB_mul_X
    hP_monic hP_deg hP_ortho hh'_pos m le_rfl x y
  have hK_eq : christoffelDarbouxKernel P h' (m + 1) x y =
      christoffelDarbouxKernel q h (m + 1) x y := by
    simp only [christoffelDarbouxKernel_def, P, h', eval_mul, eval_C]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hℓj : ℓ j ≠ 0 := hℓ_ne j (by have := Finset.mem_range.mp hj; omega)
    field_simp [hℓj]
  rw [hK_eq] at hcd
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hℓm : ℓ m ≠ 0 := hℓ_ne m (Nat.le_succ m)
  have hℓm1 : ℓ (m + 1) ≠ 0 := hℓ_ne (m + 1) le_rfl
  have hhm : h m ≠ 0 := (hh_pos m (Nat.le_succ m)).ne'
  have hquot : christoffelDarbouxKernel q h (m + 1) x y =
      (((P (m + 1)).eval x * (P m).eval y - (P m).eval x * (P (m + 1)).eval y) / h' m) /
        (x - y) := by
    rw [eq_div_iff hsub, mul_comm]
    exact hcd
  rw [hquot]
  dsimp [P, h', ℓ]
  simp only [eval_mul, eval_C]
  field_simp [hsub, hℓm, hℓm1, hhm]

end DualPolyBases

section LagrangeDualBasis

/-- The `j`-th dual Lagrange polynomial `dλ^m_j(t) = ∑_{i=0}^m h_i⁻¹ q_i(x_j) q_i(t)`
associated with distinct interpolation nodes `x_0, ..., x_m` and orthogonal polynomials
`q_0, ..., q_m` (Section 4.3). -/
def dualLagrangePoly (q : ℕ → ℝ[X]) (h : ℕ → ℝ) (m : ℕ)
    (x : Fin (m + 1) → ℝ) (j : Fin (m + 1)) : ℝ[X] :=
  ∑ i : Fin (m + 1), C ((h i)⁻¹ * (q i).eval (x j)) * q i

/-- Definitional unfolding of `dualLagrangePoly`. -/
theorem dualLagrangePoly_def (q : ℕ → ℝ[X]) (h : ℕ → ℝ) (m : ℕ)
    (x : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    dualLagrangePoly q h m x j =
      ∑ i : Fin (m + 1), C ((h i)⁻¹ * (q i).eval (x j)) * q i :=
  (rfl)

/-- Orthogonal-expansion evaluation formula for `dualLagrangePoly`
(Theorem 4.1):
`(dλ^m_j).eval t = ∑ i : Fin (m + 1), (h i)⁻¹ * (q i).eval (x j) * (q i).eval t`. -/
@[simp]
theorem eval_dualLagrangePoly_eq_sum (q : ℕ → ℝ[X]) (h : ℕ → ℝ) (m : ℕ)
    (x : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (t : ℝ) :
    (dualLagrangePoly q h m x j).eval t =
      ∑ i : Fin (m + 1), (h i)⁻¹ * (q i).eval (x j) * (q i).eval t := by
  rw [dualLagrangePoly_def]
  simp [eval_finsetSum]

/-- Dual-basis property of `dualLagrangePoly q h m x` with respect to the Lagrange basis
`fun i ↦ Lagrange.basis Finset.univ x i` on `Polynomial.degreeLE ℝ m`
(Section 4.3). -/
theorem isDualBasisOn_lagrange {B : ℝ[X] → ℝ[X] → ℝ}
    (hB_add : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g)
    (hB_smul : ∀ (c : ℝ) f g, B (C c * f) g = c * B f g)
    (hB_symm : ∀ f g, B f g = B g f)
    {q : ℕ → ℝ[X]} {h : ℕ → ℝ} {m : ℕ}
    (hq_deg : ∀ k ≤ m, (q k).natDegree = k)
    (hq_ortho : ∀ i j, i ≤ m → j ≤ m → B (q i) (q j) = if i = j then h i else 0)
    (hh_pos : ∀ k ≤ m, 0 < h k)
    {x : Fin (m + 1) → ℝ} (hx : Function.Injective x) :
    IsDualBasisOn (Polynomial.degreeLE ℝ m) B
      (fun i : Fin (m + 1) ↦ Lagrange.basis Finset.univ x i)
      (dualLagrangePoly q h m x) := by
  let lam : Fin (m + 1) → ℝ[X] := fun i ↦ Lagrange.basis Finset.univ x i
  have hlam_li : LinearIndependent ℝ lam := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have h0 := congrArg (Polynomial.eval (x j)) ha
    simp only [eval_finsetSum, eval_zero, smul_eq_C_mul, eval_mul, eval_C] at h0
    rw [Finset.sum_eq_single j] at h0
    · have hself : (lam j).eval (x j) = 1 :=
        Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j)
      simpa [hself] using h0
    · intro i _ hij
      have hne : (lam i).eval (x j) = 0 :=
        Lagrange.eval_basis_of_ne hij (Finset.mem_univ j)
      simp [hne]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hlam_span : Submodule.span ℝ (Set.range lam) = Polynomial.degreeLE ℝ m := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
      change lam i ∈ Polynomial.degreeLE ℝ m
      rw [mem_degreeLE]
      have hdeg := Lagrange.degree_basis hx.injOn (Finset.mem_univ i)
      simpa [lam] using hdeg.le
    · intro p hp
      have hdeg : p.degree < ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
        have hle := mem_degreeLE.mp hp
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
      have hinterp := Lagrange.eq_interpolate hx.injOn hdeg
      rw [Lagrange.interpolate_apply] at hinterp
      rw [hinterp]
      refine (Submodule.span ℝ (Set.range lam)).sum_mem fun i _ ↦ ?_
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hq_exp : ∀ i : Fin (m + 1), q i = ∑ j : Fin (m + 1), C ((q i).eval (x j)) * lam j := by
    intro i
    have hdeg : (q i).degree < ((Finset.univ : Finset (Fin (m + 1))).card : WithBot ℕ) := by
      have hle : (q i).degree ≤ (m : WithBot ℕ) :=
        degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
          (by rw [hq_deg i (Nat.lt_succ_iff.mp i.isLt)]; exact Nat.lt_succ_iff.mp i.isLt))
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))
    have hinterp := Lagrange.eq_interpolate hx.injOn hdeg
    rw [Lagrange.interpolate_apply] at hinterp
    exact hinterp
  exact dualPolyBasis_of_ortho hB_add hB_smul hB_symm hq_deg hq_ortho hh_pos
    hlam_li hlam_span (fun i j ↦ (q i).eval (x j)) hq_exp

/-- Closed-form Christoffel--Darboux evaluation formula for `dualLagrangePoly`
(Theorem 4.1): for `t ≠ x j`,
`(dλ^m_j).eval t = ((q m).leadingCoeff / ((q (m + 1)).leadingCoeff * h m)) *`
`(((q (m + 1)).eval (x j) * (q m).eval t - (q m).eval (x j) * (q (m + 1)).eval t) / (x j - t))`. -/
theorem eval_dualLagrangePoly_eq_quotient
    {B : ℝ[X] → ℝ[X] → ℝ}
    (hB_add : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g)
    (hB_smul : ∀ (c : ℝ) f g, B (C c * f) g = c * B f g)
    (hB_symm : ∀ f g, B f g = B g f)
    (hB_mul_X : ∀ f g, B (X * f) g = B f (X * g))
    {q : ℕ → ℝ[X]} {h : ℕ → ℝ} {m : ℕ}
    (hq_deg : ∀ k ≤ m + 1, (q k).natDegree = k)
    (hq_ortho : ∀ i j, i ≤ m + 1 → j ≤ m + 1 → B (q i) (q j) = if i = j then h i else 0)
    (hh_pos : ∀ k ≤ m + 1, 0 < h k)
    (x : Fin (m + 1) → ℝ) (j : Fin (m + 1)) {t : ℝ} (ht : t ≠ x j) :
    (dualLagrangePoly q h m x j).eval t =
      ((q m).leadingCoeff / ((q (m + 1)).leadingCoeff * h m)) *
        (((q (m + 1)).eval (x j) * (q m).eval t - (q m).eval (x j) * (q (m + 1)).eval t) /
          (x j - t)) := by
  have hK : (dualLagrangePoly q h m x j).eval t =
      christoffelDarbouxKernel q h (m + 1) (x j) t := by
    rw [eval_dualLagrangePoly_eq_sum, christoffelDarbouxKernel_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hK]
  exact christoffelDarbouxKernel_eq_quotient hB_add hB_smul hB_symm hB_mul_X
    hq_deg hq_ortho hh_pos ht.symm

end LagrangeDualBasis

end Papers.arxiv_2606_11355
