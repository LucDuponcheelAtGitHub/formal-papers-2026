module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Mahmud, Rebekah Herrman,
   "Moment-Structured Block Encodings of Periodic Finite-Difference Operators", arXiv:2607.11596
   (v1), https://arxiv.org/abs/2607.11596v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11596.SafeBand

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetric Stencils, Multi-Dimensional Laplacian, and 1D Biharmonic Stencil

Formalization of the general parity properties of reflection-symmetric stencils
(`subsec:app-symmetric`, Eq. `eq:sym-parity`), the $d$-dimensional normalized Laplacian family
`laplacianND d` ($d \ge 1$, $m = 2$, $\kappa_2 = 1/(4d)$), the 1D normalized biharmonic stencil
`biharmonic1D` ($m = 4$, $\kappa_4 = 1/16$, Eqs. `eq:biharm-stencil`–`eq:biharm-psucc`) wired into
`SafeBand` guarantees, and spatial stencil reflection `reflectStencil` (`Remark 7.1`) of Mahmud
and Herrman (`arXiv:2607.11596v1`).
-/

public section

namespace Papers.arxiv_2607_11596

open Finset

section SymmetricStencils

/-- Reflection symmetry $c_{-t} = c_t$ for a $d$-dimensional shift stencil
(`subsec:app-symmetric`). -/
@[expose] def IsSymmetricStencil {d : ℕ} (S : ShiftStencil d) : Prop :=
  ∀ t : Fin d → ℤ, S.coeff (-t) = S.coeff t

/-- **Eq. (`eq:sym-parity`)**: every odd-order discrete moment $\mu_\alpha$ ($|\alpha|$ odd) of a
reflection-symmetric shift stencil vanishes. -/
theorem discreteMoment_eq_zero_of_isSymmetric_odd {d : ℕ} {S : ShiftStencil d}
    (hsym : IsSymmetricStencil S) {α : MultiIndex d} (hodd : Odd (MultiIndex.degree α)) :
    discreteMoment S α = 0 := by
  classical
  let Tsym : Finset (Fin d → ℤ) := S.offsets ∪ S.offsets.image Neg.neg
  have hsum_Tsym :
      discreteMoment S α =
        ∑ t ∈ Tsym, S.coeff t * MultiIndex.monomial (fun i ↦ (t i : ℂ)) α := by
    rw [discreteMoment_def]
    refine Finset.sum_subset Finset.subset_union_left fun t _ ht ↦ ?_
    simp [S.coeff_of_notMem t ht]
  have hneg_mem : ∀ t ∈ Tsym, -t ∈ Tsym := by
    intro t ht
    rw [Finset.mem_union, Finset.mem_image] at ht ⊢
    rcases ht with ht0 | ⟨s, hs, rfl⟩
    · exact Or.inr ⟨t, ht0, rfl⟩
    · rw [neg_neg]; exact Or.inl hs
  have hreidx :
      (∑ t ∈ Tsym, S.coeff t * MultiIndex.monomial (fun i ↦ (t i : ℂ)) α) =
        ∑ t ∈ Tsym, S.coeff (-t) * MultiIndex.monomial (fun i ↦ ((-t) i : ℂ)) α :=
    (Finset.sum_nbij' (fun t ↦ -t) (fun t ↦ -t) hneg_mem hneg_mem
      (fun t _ ↦ neg_neg t) (fun t _ ↦ neg_neg t) (fun _ _ ↦ rfl)).symm
  have hneg_eq :
      (∑ t ∈ Tsym, S.coeff (-t) * MultiIndex.monomial (fun i ↦ ((-t) i : ℂ)) α) =
        -discreteMoment S α := by
    rw [hsum_Tsym, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfun : (fun i : Fin d ↦ ((-t) i : ℂ)) = (-1 : ℂ) • (fun i : Fin d ↦ (t i : ℂ)) := by
      ext i; simp
    rw [hsym t, hfun, MultiIndex.monomial_smul, hodd.neg_one_pow]
    ring
  have hself : discreteMoment S α = -discreteMoment S α := hsum_Tsym.trans (hreidx.trans hneg_eq)
  have h2 : (2 : ℂ) * discreteMoment S α = 0 := by linear_combination hself
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Every reflection-symmetric stencil with moment order $m$ has even moment order $m$. -/
theorem even_momentOrder_of_isSymmetric {d m : ℕ} {S : ShiftStencil d}
    (hsym : IsSymmetricStencil S) (hm : HasMomentOrder S m) :
    Even m := by
  rcases hm with ⟨_, α, hdeg, hne⟩
  rw [← hdeg]
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  exact hne (discreteMoment_eq_zero_of_isSymmetric_odd hsym hnot)

/-- Every real reflection-symmetric stencil has a real-valued Fourier symbol
($\mathrm{Im}\,\widehat{H}(\theta) = 0$ for all $\theta \in \mathbb{R}^d$). -/
theorem fourierSymbol_im_eq_zero_of_isSymmetric {d : ℕ} {S : ShiftStencil d}
    (hsym : IsSymmetricStencil S) (hreal : ∀ t ∈ S.offsets, (S.coeff t).im = 0)
    (θ : Fin d → ℝ) :
    (fourierSymbol S θ).im = 0 := by
  classical
  let Tsym : Finset (Fin d → ℤ) := S.offsets ∪ S.offsets.image Neg.neg
  have hsum_Tsym :
      fourierSymbol S θ =
        ∑ t ∈ Tsym, S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)) := by
    rw [fourierSymbol_def]
    refine Finset.sum_subset Finset.subset_union_left fun t _ ht ↦ ?_
    simp [S.coeff_of_notMem t ht]
  have hneg_mem : ∀ t ∈ Tsym, -t ∈ Tsym := by
    intro t ht
    rw [Finset.mem_union, Finset.mem_image] at ht ⊢
    rcases ht with ht0 | ⟨s, hs, rfl⟩
    · exact Or.inr ⟨t, ht0, rfl⟩
    · rw [neg_neg]; exact Or.inl hs
  have hreidx :
      (∑ t ∈ Tsym, S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ))) =
        ∑ t ∈ Tsym,
          S.coeff (-t) * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * ((-t) i : ℂ)) :=
    (Finset.sum_nbij' (fun t ↦ -t) (fun t ↦ -t) hneg_mem hneg_mem
      (fun t _ ↦ neg_neg t) (fun t _ ↦ neg_neg t) (fun _ _ ↦ rfl)).symm
  have hconj : starRingEnd ℂ (fourierSymbol S θ) = fourierSymbol S θ := by
    rw [fourierSymbol_def, map_sum]
    have hconj_Tsym :
        (∑ t ∈ S.offsets,
          starRingEnd ℂ
            (S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ)))) =
          ∑ t ∈ Tsym,
            starRingEnd ℂ
              (S.coeff t * Complex.exp (-Complex.I * ∑ i : Fin d, (θ i : ℂ) * (t i : ℂ))) := by
      refine Finset.sum_subset Finset.subset_union_left fun t _ ht ↦ ?_
      simp [S.coeff_of_notMem t ht]
    rw [hconj_Tsym, ← fourierSymbol_def, hsum_Tsym, hreidx]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hc_real : starRingEnd ℂ (S.coeff t) = S.coeff t := by
      by_cases ht0 : t ∈ S.offsets
      · exact Complex.conj_eq_iff_im.mpr (hreal t ht0)
      · simp [S.coeff_of_notMem t ht0]
    rw [map_mul, hc_real, hsym t, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, map_sum, Complex.conj_ofReal,
      map_intCast, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

end SymmetricStencils

section MultiDimLaplacian

private lemma cos_eq_one_sub_two_sin_sq_half' (x : ℝ) :
    Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
  have h2 := Real.cos_two_mul (x / 2)
  have hsin2 := Real.sin_sq_add_cos_sq (x / 2)
  have harg : 2 * (x / 2) = x := by ring
  rw [harg] at h2; linarith

private lemma exp_I_add_exp_neg_I' (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
      2 * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos]; dsimp only [Complex.cos]
  simp only [neg_mul, mul_comm (x : ℂ) Complex.I]; ring

private lemma exp_I_pi' : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private lemma exp_neg_I_mul_pi' :
    Complex.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
  have harg : -(Complex.I * (Real.pi : ℂ)) = -(Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- Offset set $\{0\} \cup \{\pm e_i : i \in \mathrm{Fin}\, d\} \subset \mathbb{Z}^d$ of the
$d$-dimensional normalized Laplacian stencil. -/
def laplacianNDOffsets (d : ℕ) : Finset (Fin d → ℤ) :=
  insert 0 ((Finset.univ.image fun i : Fin d ↦ (Pi.single i (1 : ℤ) : Fin d → ℤ)) ∪
    (Finset.univ.image fun i : Fin d ↦ (Pi.single i (-1 : ℤ) : Fin d → ℤ)))

/-- Normalized $d$-dimensional Laplacian stencil ($d \ge 1$) with $c_0 = -1/2$ and
$c_{\pm e_i} = \frac{1}{4d}$ (`subsec:app-symmetric`). -/
noncomputable def laplacianND (d : ℕ) : ShiftStencil d :=
  ShiftStencil.ofFinset (laplacianNDOffsets d) fun t ↦
    (if t = 0 then (-(1 / 2 : ℝ) : ℂ) else 0) +
      ∑ i : Fin d,
        ((if t = Pi.single i (1 : ℤ) then ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) else 0) +
         (if t = Pi.single i (-1 : ℤ) then ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) else 0))

private lemma single_one_ne_zero {d : ℕ} (i : Fin d) :
    (Pi.single i (1 : ℤ) : Fin d → ℤ) ≠ 0 := by
  intro h; have hi := congrFun h i; simp at hi

private lemma single_neg_one_ne_zero {d : ℕ} (i : Fin d) :
    (Pi.single i (-1 : ℤ) : Fin d → ℤ) ≠ 0 := by
  intro h; have hi := congrFun h i; simp at hi

private lemma single_one_ne_single_neg_one {d : ℕ} (i j : Fin d) :
    (Pi.single i (1 : ℤ) : Fin d → ℤ) ≠ Pi.single j (-1 : ℤ) := by
  intro h
  have hi := congrFun h i
  by_cases hij : i = j
  · subst hij; simp at hi
  · simp [hij] at hi

private lemma single_const_injective {d : ℕ} {α : Type*} [Zero α] {c : α} (hc : c ≠ 0) :
    Function.Injective (fun i : Fin d ↦ (Pi.single i c : Fin d → α)) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  simp [hij, hc] at hi

private lemma sum_laplacianNDOffsets {d : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin d → ℤ) → M) :
    ∑ t ∈ (laplacianND d).offsets, f t =
      f 0 + (∑ i : Fin d, f (Pi.single i (1 : ℤ))) +
        (∑ i : Fin d, f (Pi.single i (-1 : ℤ))) := by
  change ∑ t ∈ laplacianNDOffsets d, f t = _
  rw [laplacianNDOffsets, Finset.sum_insert, Finset.sum_union,
    Finset.sum_image (fun _ _ _ _ h ↦ single_const_injective (by norm_num : (1 : ℤ) ≠ 0) h),
    Finset.sum_image (fun _ _ _ _ h ↦ single_const_injective (by norm_num : (-1 : ℤ) ≠ 0) h),
    add_assoc]
  · refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
    rcases Finset.mem_image.mp ht1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨j, _, h⟩
    exact single_one_ne_single_neg_one i j h.symm
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨fun ⟨i, hi⟩ ↦ single_one_ne_zero i hi, fun ⟨i, hi⟩ ↦ single_neg_one_ne_zero i hi⟩

private lemma laplacianND_coeff_zero (d : ℕ) :
    (laplacianND d).coeff 0 = (-(1 / 2 : ℝ) : ℂ) := by
  have hmem : (0 : Fin d → ℤ) ∈ laplacianNDOffsets d := Finset.mem_insert_self 0 _
  rw [laplacianND, ShiftStencil.ofFinset_coeff_of_mem _ _ hmem]
  have h1 : ∀ i : Fin d, (0 : Fin d → ℤ) ≠ Pi.single i (1 : ℤ) :=
    fun i ↦ Ne.symm (single_one_ne_zero i)
  have h2 : ∀ i : Fin d, (0 : Fin d → ℤ) ≠ Pi.single i (-1 : ℤ) :=
    fun i ↦ Ne.symm (single_neg_one_ne_zero i)
  simp [h1, h2]

private lemma laplacianND_coeff_single_one {d : ℕ} (i : Fin d) :
    (laplacianND d).coeff (Pi.single i (1 : ℤ)) = ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) := by
  have hmem : (Pi.single i (1 : ℤ) : Fin d → ℤ) ∈ laplacianNDOffsets d :=
    Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [laplacianND, ShiftStencil.ofFinset_coeff_of_mem _ _ hmem]
  simp only [single_one_ne_zero i, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [single_one_ne_single_neg_one i i]
  · intro j _ hji
    have h1 : (Pi.single i (1 : ℤ) : Fin d → ℤ) ≠ Pi.single j (1 : ℤ) :=
      fun h ↦ hji (single_const_injective (by norm_num : (1 : ℤ) ≠ 0) h).symm
    simp [h1, single_one_ne_single_neg_one i j]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma laplacianND_coeff_single_neg_one {d : ℕ} (i : Fin d) :
    (laplacianND d).coeff (Pi.single i (-1 : ℤ)) = ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) := by
  have hmem : (Pi.single i (-1 : ℤ) : Fin d → ℤ) ∈ laplacianNDOffsets d :=
    Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [laplacianND, ShiftStencil.ofFinset_coeff_of_mem _ _ hmem]
  simp only [single_neg_one_ne_zero i, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single i]
  · simp [Ne.symm (single_one_ne_single_neg_one i i)]
  · intro j _ hji
    have h1 : (Pi.single i (-1 : ℤ) : Fin d → ℤ) ≠ Pi.single j (-1 : ℤ) :=
      fun h ↦ hji (single_const_injective (by norm_num : (-1 : ℤ) ≠ 0) h).symm
    simp [h1, Ne.symm (single_one_ne_single_neg_one j i)]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- The $d$-dimensional normalized Laplacian stencil is reflection-symmetric. -/
theorem isSymmetricStencil_laplacianND (d : ℕ) :
    IsSymmetricStencil (laplacianND d) := by
  intro t
  by_cases ht : t ∈ laplacianNDOffsets d
  · simp only [laplacianNDOffsets, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at ht
    rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp
    · have hneg : -(Pi.single i (1 : ℤ) : Fin d → ℤ) = Pi.single i (-1 : ℤ) := by
        ext j; by_cases hij : j = i <;> simp [hij]
      rw [hneg, laplacianND_coeff_single_neg_one, laplacianND_coeff_single_one]
    · have hneg : -(Pi.single i (-1 : ℤ) : Fin d → ℤ) = Pi.single i (1 : ℤ) := by
        ext j; by_cases hij : j = i <;> simp [hij]
      rw [hneg, laplacianND_coeff_single_one, laplacianND_coeff_single_neg_one]
  · have hneg_not : -t ∉ laplacianNDOffsets d := by
      intro hmem; apply ht
      simp only [laplacianNDOffsets, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hmem ⊢
      rcases hmem with h0 | ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl (neg_eq_zero.mp h0)
      · refine Or.inr (Or.inr ⟨i, ?_⟩)
        ext j; have hj := congrFun hi j; by_cases hij : j = i <;> simp [hij] at hj ⊢ <;> omega
      · refine Or.inr (Or.inl ⟨i, ?_⟩)
        ext j; have hj := congrFun hi j; by_cases hij : j = i <;> simp [hij] at hj ⊢ <;> omega
    rw [(laplacianND d).coeff_of_notMem (-t) hneg_not, (laplacianND d).coeff_of_notMem t ht]

/-- For $d \ge 1$, the $d$-dimensional normalized Laplacian stencil has subnormalization
$\lambda = 1$. -/
theorem subnormalization_laplacianND {d : ℕ} (hd : 1 ≤ d) :
    subnormalization (laplacianND d) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [subnormalization_def, sum_laplacianNDOffsets]
  simp only [laplacianND_coeff_zero, laplacianND_coeff_single_one,
    laplacianND_coeff_single_neg_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by positivity)]
  field_simp [hd_ne]; ring

/-- Zeroth discrete moment of `laplacianND d` ($d \ge 1$): $\mu_0 = 0$. -/
theorem discreteMoment_laplacianND_zero {d : ℕ} (hd : 1 ≤ d) :
    discreteMoment (laplacianND d) 0 = 0 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [discreteMoment_def, sum_laplacianNDOffsets]
  simp only [laplacianND_coeff_zero, laplacianND_coeff_single_one,
    laplacianND_coeff_single_neg_one, MultiIndex.monomial_zero_right, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp [hd0]; ring

/-- Second-order coordinate moment $\mu_{2 e_i} = \frac{1}{2d}$ of `laplacianND d` ($d \ge 1$). -/
theorem discreteMoment_laplacianND_two_single {d : ℕ} (i : Fin d) :
    discreteMoment (laplacianND d) (Pi.single i 2) = ((1 / (2 * (d : ℝ)) : ℝ) : ℂ) := by
  rw [discreteMoment_def, sum_laplacianNDOffsets]
  simp only [laplacianND_coeff_zero, laplacianND_coeff_single_one,
    laplacianND_coeff_single_neg_one, MultiIndex.monomial_single, Pi.zero_apply, Int.cast_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  have hsum_sign : ∀ s : ℤ, s ^ 2 = 1 →
      (∑ j : Fin d, ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) *
          ((Pi.single j s : Fin d → ℤ) i : ℂ) ^ 2) = ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) := by
    intro s hs
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, ← Int.cast_pow, hs, Int.cast_one, mul_one]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [hsum_sign 1 rfl, hsum_sign (-1) rfl]; push_cast; ring

/-- Every mixed second-order moment $\mu_\alpha$ ($|\alpha| = 2$, $\alpha \neq 2 e_i$) of
`laplacianND d` vanishes. -/
theorem discreteMoment_laplacianND_of_ne_two_single {d : ℕ} {α : MultiIndex d}
    (hα : MultiIndex.degree α = 2) (hne : ∀ i : Fin d, α ≠ Pi.single i 2) :
    discreteMoment (laplacianND d) α = 0 := by
  have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  have hex_other : ∀ i : Fin d, ∃ j : Fin d, j ≠ i ∧ α j ≠ 0 := by
    intro i; by_contra! hall; apply hne i; ext k
    by_cases hki : k = i
    · subst hki
      have hdeg : α k = 2 := by
        rw [← hα, MultiIndex.degree_def, Finset.sum_eq_single k]
        · intro j _ hjk; exact hall j hjk
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      simp [hdeg]
    · simp [hki, hall k hki]
  have hmon_zero : ∀ {v : Fin d → ℤ}, (∃ j : Fin d, v j = 0 ∧ α j ≠ 0) →
      MultiIndex.monomial (fun k ↦ (v k : ℂ)) α = 0 := by
    rintro v ⟨j, hvj, hαj⟩; rw [MultiIndex.monomial_def]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hvj, zero_pow hαj])
  rw [discreteMoment_def, sum_laplacianNDOffsets]
  have h0 : MultiIndex.monomial (fun k ↦ ((0 : Fin d → ℤ) k : ℂ)) α = 0 :=
    hmon_zero (let ⟨k, hk⟩ := Function.ne_iff.mp hα0; ⟨k, rfl, hk⟩)
  have hsign : ∀ (s : ℤ) (i : Fin d),
      MultiIndex.monomial (fun k ↦ ((Pi.single i s : Fin d → ℤ) k : ℂ)) α = 0 := fun s i ↦
    hmon_zero (let ⟨j, hji, hj⟩ := hex_other i; ⟨j, Pi.single_eq_of_ne hji _, hj⟩)
  simp only [h0, hsign 1, hsign (-1), mul_zero, Finset.sum_const_zero, add_zero]

/-- For $d \ge 1$, the $d$-dimensional normalized Laplacian stencil has moment order $m = 2$. -/
theorem hasMomentOrder_laplacianND {d : ℕ} (hd : 1 ≤ d) :
    HasMomentOrder (laplacianND d) 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨fun α hα ↦ ?_, Pi.single i₀ 2, by simp, ?_⟩
  · rcases (by omega : MultiIndex.degree α = 0 ∨ MultiIndex.degree α = 1) with h0 | h1
    · rw [MultiIndex.eq_zero_of_degree_eq_zero h0]; exact discreteMoment_laplacianND_zero hd
    · exact discreteMoment_eq_zero_of_isSymmetric_odd (isSymmetricStencil_laplacianND d)
        (by rw [h1]; exact odd_one)
  · rw [discreteMoment_laplacianND_two_single i₀]
    exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Isotropic second-order moment polynomial of `laplacianND d` ($d \ge 1$):
$P_2(\xi) = \frac{1}{4d} \sum_{i=0}^{d-1} \xi_i^2 = \frac{\|\xi\|_2^2}{4d}$, with ellipticity
constant $\kappa_2 = \frac{1}{4d}$ (`subsec:app-symmetric`). -/
theorem momentPoly_laplacianND {d : ℕ} (ξ : Fin d → ℝ) :
    momentPoly (laplacianND d) 2 ξ =
      ((1 / (4 * (d : ℝ)) * ∑ i : Fin d, ξ i ^ 2 : ℝ) : ℂ) := by
  rw [momentPoly_def]
  let S2 : Finset (MultiIndex d) :=
    Finset.univ.image fun i : Fin d ↦ (Pi.single i 2 : MultiIndex d)
  have hsub : S2 ⊆ Finset.piAntidiag Finset.univ 2 := by
    intro α hα; rcases Finset.mem_image.mp hα with ⟨i, _, rfl⟩
    rw [Finset.mem_piAntidiag]; exact ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ single_const_injective (by norm_num : (2 : ℕ) ≠ 0) h)]
    have hterm : ∀ i : Fin d,
        (discreteMoment (laplacianND d) (Pi.single i 2) /
            (MultiIndex.factorial (Pi.single i 2 : MultiIndex d) : ℂ)) *
          MultiIndex.monomial (fun j ↦ (ξ j : ℂ)) (Pi.single i 2) =
          ((1 / (4 * (d : ℝ)) * ξ i ^ 2 : ℝ) : ℂ) := by
      intro i; rw [discreteMoment_laplacianND_two_single i, MultiIndex.factorial_single,
        MultiIndex.monomial_single]; push_cast; ring
    simp_rw [hterm, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
  · intro α hα hnot; rw [Finset.mem_piAntidiag] at hα
    have hne : ∀ i : Fin d, α ≠ Pi.single i 2 := fun i hi ↦
      hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
    simp [discreteMoment_laplacianND_of_ne_two_single hα.1 hne]

/-- Ellipticity constant $\kappa_2 = \frac{1}{4d}$ of `laplacianND d` ($d \ge 1$,
`subsec:app-symmetric`). -/
theorem ellipticityConst_laplacianND {d : ℕ} (hd : 1 ≤ d) :
    ellipticityConst (laplacianND d) 2 = 1 / (4 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsphere_val : ∀ ξ : Metric.sphere (WithLp.toLp 2 (0 : Fin d → ℝ)) 1,
      ‖momentPoly (laplacianND d) 2 ξ.1.ofLp‖ = 1 / (4 * (d : ℝ)) := by
    intro ξ
    have hnorm : ‖ξ.1‖ = 1 := by simpa [Metric.mem_sphere] using ξ.2
    have hsq : ∑ i : Fin d, ξ.1.ofLp i ^ 2 = 1 := by
      have hsq' := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq'
      simpa [Real.norm_eq_abs, sq_abs] using hsq'
    rw [momentPoly_laplacianND, hsq, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hne : Nonempty (Metric.sphere (WithLp.toLp 2 (0 : Fin d → ℝ)) 1) := by
    let e₀ : WithLp 2 (Fin d → ℝ) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ 1)
    refine ⟨⟨e₀, ?_⟩⟩
    rw [Metric.mem_sphere, show (WithLp.toLp 2 (0 : Fin d → ℝ)) = 0 from rfl,
      dist_zero_right, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin d, ‖e₀.ofLp i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [e₀]
      · intro j _ hj; simp [e₀, Pi.single_eq_of_ne hj]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsum, Real.sqrt_one]
  have hrange :
      Set.range (fun ξ : Metric.sphere (WithLp.toLp 2 (0 : Fin d → ℝ)) 1 ↦
        ‖momentPoly (laplacianND d) 2 ξ.1.ofLp‖) = {1 / (4 * (d : ℝ))} := by
    ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨ξ, hξ⟩ ↦ hξ ▸ hsphere_val ξ, fun hx ↦ ⟨hne.some, hx ▸ hsphere_val _⟩⟩
  rw [ellipticityConst_def, hrange, csInf_singleton]

/-- Fourier symbol of `laplacianND d` ($d \ge 1$):
$\widehat{H}(\theta) = \frac{1}{2d} \sum_{i=0}^{d-1} (\cos\theta_i - 1)$
(`subsec:app-symmetric`). -/
theorem fourierSymbol_laplacianND {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ) :
    fourierSymbol (laplacianND d) θ =
      ((1 / (2 * (d : ℝ)) * ∑ i : Fin d, (Real.cos (θ i) - 1) : ℝ) : ℂ) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fourierSymbol_def, sum_laplacianNDOffsets]
  simp only [laplacianND_coeff_zero, laplacianND_coeff_single_one,
    laplacianND_coeff_single_neg_one, Pi.zero_apply, Int.cast_zero, mul_zero,
    Finset.sum_const_zero, Complex.exp_zero, mul_one]
  have hdot : ∀ (i : Fin d) (s : ℤ),
      (∑ j : Fin d, (θ j : ℂ) * ((Pi.single i s : Fin d → ℤ) j : ℂ)) =
        (θ i : ℂ) * (s : ℂ) := by
    intro i s; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  simp_rw [hdot, Int.cast_neg, mul_neg, neg_mul, neg_neg]
  simp only [Int.cast_one, mul_one]
  rw [add_assoc, ← Finset.sum_add_distrib]
  have hcombine :
      (∑ i : Fin d,
        (((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (θ i : ℂ))) +
          ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ i : ℂ)))) =
        ∑ i : Fin d, ((1 / (2 * (d : ℝ)) * Real.cos (θ i) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, ← neg_mul]
    linear_combination ((1 / (4 * (d : ℂ))) * exp_I_add_exp_neg_I' (θ i))
  rw [hcombine]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sub]
  have hhalf : -(1 / 2 : ℂ) = ∑ _x : Fin d, -(1 / (2 * (d : ℂ))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hd0]
  rw [hhalf, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Zero set of `laplacianND d` ($d \ge 1$) in $[-\pi, \pi]^d$ is $\{0\}$. -/
theorem fourierSymbol_laplacianND_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) {θ : Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol (laplacianND d) θ = 0 ↔ θ = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [fourierSymbol_laplacianND hd, Complex.ofReal_eq_zero, mul_eq_zero,
    or_iff_right (by positivity : (1 / (2 * (d : ℝ))) ≠ 0)]
  have hneg_sum :
      (∑ i : Fin d, (Real.cos (θ i) - 1)) = 0 ↔ ∑ i : Fin d, (1 - Real.cos (θ i)) = 0 := by
    have hneg : (∑ i : Fin d, (1 - Real.cos (θ i))) = -∑ i : Fin d, (Real.cos (θ i) - 1) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg, neg_eq_zero]
  rw [hneg_sum, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sub_nonneg.mpr (Real.cos_le_one (θ i)))]
  constructor
  · intro hall; ext i
    have hi : Real.cos (θ i) = 1 := by linarith [hall i (Finset.mem_univ i)]
    have hcos_half := cos_eq_one_sub_two_sin_sq_half' (θ i)
    have hsin0 : Real.sin (θ i / 2) = 0 := by nlinarith [sq_nonneg (Real.sin (θ i / 2))]
    have hzero := (Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith [(hθ i).1, Real.pi_pos]) (by linarith [(hθ i).2, Real.pi_pos])).mp hsin0
    simp only [Pi.zero_apply]; linarith
  · rintro rfl i _; simp only [Pi.zero_apply, Real.cos_zero, sub_self]

/-- Symbol zero set of `laplacianND d` ($d \ge 1$) on $[-\pi, \pi]^d$ is $\{0\}$. -/
theorem symbolZeroSet_laplacianND {d : ℕ} (hd : 1 ≤ d) :
    symbolZeroSet (laplacianND d) = {0} := by
  ext θ
  simp only [symbolZeroSet_def, piBox_def, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hθ, hz⟩
    exact (fourierSymbol_laplacianND_eq_zero_iff hd hθ).mp hz
  · rintro rfl
    exact ⟨fun _ ↦ ⟨neg_nonpos.mpr Real.pi_nonneg, Real.pi_nonneg⟩,
      (fourierSymbol_laplacianND_eq_zero_iff hd
        fun _ ↦ ⟨neg_nonpos.mpr Real.pi_nonneg, Real.pi_nonneg⟩).mpr rfl⟩

/-- Optimal subnormalization of `laplacianND d` ($d \ge 1$):
$\|\widehat{H}\|_\infty = \lambda = 1$ via common phase $\varphi = \pi$ at
$\theta^\star = (\pi, \dots, \pi)$. -/
theorem symbolSupNorm_laplacianND {d : ℕ} (hd : 1 ≤ d) :
    symbolSupNorm (laplacianND d) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm : ‖((1 / (4 * (d : ℝ)) : ℝ) : ℂ)‖ = 1 / (4 * (d : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum : ∀ (i : Fin d) (s : ℤ),
      (∑ j : Fin d, (Real.pi : ℂ) * ((Pi.single i s : Fin d → ℤ) j : ℂ)) =
        (Real.pi : ℂ) * (s : ℂ) := by
    intro i s; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  rw [← subnormalization_laplacianND hd]
  refine symbolSupNorm_eq_subnormalization_of_commonPhase (laplacianND d)
    ⟨fun _ ↦ Real.pi, Real.pi, fun _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩, fun t ht ↦ ?_⟩
  change t ∈ laplacianNDOffsets d at ht
  simp only [laplacianNDOffsets, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at ht
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [laplacianND_coeff_zero]; norm_num [exp_I_pi']
  · rw [laplacianND_coeff_single_one i, hnorm, hsum]; simp [exp_neg_I_mul_pi', exp_I_pi']
  · rw [laplacianND_coeff_single_neg_one i, hnorm, hsum]
    have harg : -Complex.I * ((Real.pi : ℂ) * (-1 : ℤ)) = Real.pi * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I, exp_I_pi']

/-- Safe-band success-probability guarantee for `laplacianND d` ($d \ge 1$) in the small-$\delta$
regime (`subsec:app-symmetric`, carrying the $1 / d^2$ dimension factor):
$$p_{\mathrm{succ}}(\ket{v}) \ge \frac{\delta^4}{64\,d^2}\,\eta_\delta(\ket{v}).$$ -/
theorem postSelectProb_laplacianND_ge_safeBand_smallDelta (d N : ℕ) [NeZero N] (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ellipticityConst (laplacianND d) 2 * δ ^ 2 ≤
      2 * outerSymbolMin (laplacianND d) 2)
    (v : SystemSpace d N) :
    (δ ^ 4 / (64 * (d : ℝ) ^ 2)) * safeBandSpectralMass d N (laplacianND d) δ v ≤
      postSelectProb (ancillaQubits (laplacianND d)) d N
        (shiftLCUUnitary d N (laplacianND d)
          (by rw [subnormalization_laplacianND hd]; exact zero_lt_one)) v := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ : 0 < ellipticityConst (laplacianND d) 2 := by
    rw [ellipticityConst_laplacianND hd]; positivity
  have hbound := postSelectProb_shiftLCU_ge_safeBand_smallDelta d N 2 (laplacianND d)
    (by rw [subnormalization_laplacianND hd]; exact zero_lt_one)
    (hasMomentOrder_laplacianND hd) (by decide) hκ (symbolZeroSet_laplacianND hd)
    hδ hsmall v
  have hpre :
      (ellipticityConst (laplacianND d) 2 ^ 2 * δ ^ (2 * 2)) /
          (4 * subnormalization (laplacianND d) ^ 2) =
        δ ^ 4 / (64 * (d : ℝ) ^ 2) := by
    rw [ellipticityConst_laplacianND hd, subnormalization_laplacianND hd]; ring
  rwa [hpre] at hbound

end MultiDimLaplacian

section Biharmonic1D

private lemma exp_two_pi_I' : Complex.exp (2 * Real.pi * Complex.I) = 1 := by
  convert Complex.exp_int_mul_two_pi_mul_I 1 using 2; simp

private lemma exp_I_pi_mul_two' :
    Complex.exp (Complex.I * ((Real.pi : ℂ) * 2)) = 1 := by
  rw [show Complex.I * ((Real.pi : ℂ) * 2) = 2 * Real.pi * Complex.I by ring, exp_two_pi_I']

private lemma exp_neg_I_pi_mul_two'' :
    Complex.exp (-(Complex.I * ((Real.pi : ℂ) * 2))) = 1 := by
  rw [show -(Complex.I * ((Real.pi : ℂ) * 2)) = -(2 * Real.pi * Complex.I) by ring,
    Complex.exp_neg, exp_two_pi_I', inv_one]

private lemma exp_I_mul_pi' :
    Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

private lemma piAntidiag_fin1' (m : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin 1)) m = {![m]} := by
  ext α
  simp only [Finset.mem_piAntidiag, Fin.sum_univ_one, Finset.mem_univ, implies_true, and_true,
    Finset.mem_singleton]
  exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ by subst h; rfl⟩

/-- Offset set $\{-2, -1, 0, 1, 2\} \subset \mathbb{Z}^1$ of the five-point 1D stencils. -/
def laplacian1DFourthOrderOffsets : Finset (Fin 1 → ℤ) :=
  {![(-2 : ℤ)], ![(-1 : ℤ)], ![0], ![1], ![2]}

/-- Definitional unfolding lemma for `laplacian1DFourthOrderOffsets`. -/
theorem laplacian1DFourthOrderOffsets_def :
    laplacian1DFourthOrderOffsets = {![(-2 : ℤ)], ![(-1 : ℤ)], ![0], ![1], ![2]} := by rfl

private lemma sum_offsets_five' {M : Type*} [AddCommMonoid M] (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DFourthOrderOffsets) (f : (Fin 1 → ℤ) → M) :
    ∑ t ∈ S.offsets, f t =
      f ![(-2 : ℤ)] + f ![(-1 : ℤ)] + f ![0] + f ![1] + f ![2] := by
  rw [hS, laplacian1DFourthOrderOffsets, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private lemma notMem_fivePoint' {y : ℤ} (h1 : y ≠ -2) (h2 : y ≠ -1) (h3 : y ≠ 0)
    (h4 : y ≠ 1) (h5 : y ≠ 2) :
    (![y] : Fin 1 → ℤ) ∉ laplacian1DFourthOrderOffsets := by
  simp [laplacian1DFourthOrderOffsets, funext_iff, h1, h2, h3, h4, h5]

private lemma isSymmetricStencil_fivePoint' (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DFourthOrderOffsets)
    (hm2 : S.coeff ![(-2 : ℤ)] = S.coeff ![2])
    (hm1 : S.coeff ![(-1 : ℤ)] = S.coeff ![1]) :
    IsSymmetricStencil S := by
  intro t
  have ht : t = ![t 0] := by ext i; fin_cases i; rfl
  have hneg : -(![t 0] : Fin 1 → ℤ) = ![-(t 0)] := by ext i; fin_cases i; rfl
  rw [ht, hneg]
  rcases eq_or_ne (t 0) (-2) with hxm2 | hxm2; · rw [hxm2]; exact hm2.symm
  rcases eq_or_ne (t 0) (-1) with hxm1 | hxm1; · rw [hxm1]; exact hm1.symm
  rcases eq_or_ne (t 0) 0 with hx0 | hx0; · simp [hx0]
  rcases eq_or_ne (t 0) 1 with hx1 | hx1; · rw [hx1]; exact hm1
  rcases eq_or_ne (t 0) 2 with hx2 | hx2; · rw [hx2]; exact hm2
  have h1 := notMem_fivePoint' hxm2 hxm1 hx0 hx1 hx2
  have h2 : (![-(t 0)] : Fin 1 → ℤ) ∉ laplacian1DFourthOrderOffsets :=
    notMem_fivePoint' (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← hS] at h1 h2
  rw [S.coeff_of_notMem _ h2, S.coeff_of_notMem _ h1]

private lemma discreteMoment_fivePoint' (S : ShiftStencil 1)
    (hS : S.offsets = laplacian1DFourthOrderOffsets) (k : ℕ) :
    discreteMoment S ![k] =
      S.coeff ![(-2 : ℤ)] * (-2 : ℂ) ^ k + S.coeff ![(-1 : ℤ)] * (-1 : ℂ) ^ k +
        S.coeff ![0] * (0 : ℂ) ^ k + S.coeff ![1] * (1 : ℂ) ^ k +
        S.coeff ![2] * (2 : ℂ) ^ k := by
  rw [discreteMoment_def, sum_offsets_five' S hS]; simp [MultiIndex.monomial_def]

/-- Normalized 1D biharmonic stencil ($m = 4$) on $\{-2, -1, 0, 1, 2\}$ with coefficients
$c_{\pm 2} = 1/16$, $c_{\pm 1} = -4/16$, and $c_0 = 6/16$ (`eq:biharm-stencil`). -/
noncomputable def biharmonic1D : ShiftStencil 1 :=
  ShiftStencil.ofFinset laplacian1DFourthOrderOffsets fun t ↦
    if t 0 = 0 then (6 / 16 : ℂ)
    else if |t 0| = 1 then (-4 / 16 : ℂ)
    else (1 / 16 : ℂ)

private lemma biharmonic1D_coeffs :
    biharmonic1D.coeff ![(-2 : ℤ)] = 1 / 16 ∧
    biharmonic1D.coeff ![(-1 : ℤ)] = -4 / 16 ∧
    biharmonic1D.coeff ![0] = 6 / 16 ∧
    biharmonic1D.coeff ![1] = -4 / 16 ∧
    biharmonic1D.coeff ![2] = 1 / 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [biharmonic1D, ShiftStencil.ofFinset_coeff_of_mem _ _ (by decide)]; simp)

/-- The 1D biharmonic stencil is reflection-symmetric. -/
theorem isSymmetricStencil_biharmonic1D :
    IsSymmetricStencil biharmonic1D := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, _, hp1, hp2⟩
  exact isSymmetricStencil_fivePoint' biharmonic1D rfl (hm2.trans hp2.symm) (hm1.trans hp1.symm)

/-- The 1D biharmonic stencil has subnormalization $\lambda = 1$. -/
theorem subnormalization_biharmonic1D :
    subnormalization biharmonic1D = 1 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [subnormalization_def, sum_offsets_five' _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Zeroth discrete moment of `biharmonic1D`: $\mu_0 = 0$. -/
theorem discreteMoment_biharmonic1D_zero :
    discreteMoment biharmonic1D 0 = 0 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_def, sum_offsets_five' _ rfl, hm2, hm1, h0, hp1, hp2]
  simp only [MultiIndex.monomial_zero_right, mul_one]; norm_num

/-- First discrete moment of `biharmonic1D`: $\mu_1 = 0$. -/
theorem discreteMoment_biharmonic1D_one :
    discreteMoment biharmonic1D ![1] = 0 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint' _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Second discrete moment of `biharmonic1D`: $\mu_2 = 0$. -/
theorem discreteMoment_biharmonic1D_two :
    discreteMoment biharmonic1D ![2] = 0 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint' _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Third discrete moment of `biharmonic1D`: $\mu_3 = 0$. -/
theorem discreteMoment_biharmonic1D_three :
    discreteMoment biharmonic1D ![3] = 0 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint' _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- Fourth discrete moment of `biharmonic1D`: $\mu_4 = 3/2$ (`subsec:app-symmetric`). -/
theorem discreteMoment_biharmonic1D_four :
    discreteMoment biharmonic1D ![4] = 3 / 2 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [discreteMoment_fivePoint' _ rfl, hm2, hm1, h0, hp1, hp2]; norm_num

/-- The 1D biharmonic stencil has moment order $m = 4$. -/
theorem hasMomentOrder_biharmonic1D :
    HasMomentOrder biharmonic1D 4 := by
  refine ⟨fun α hα ↦ ?_, ![4], by simp [MultiIndex.degree_def], ?_⟩
  · have hdeg : α 0 < 4 := by simpa [MultiIndex.degree_def] using hα
    rcases (by omega : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2 ∨ α 0 = 3) with h0 | h1 | h2 | h3
    · rw [show α = 0 by ext i; fin_cases i; exact h0]; exact discreteMoment_biharmonic1D_zero
    · rw [show α = ![1] by ext i; fin_cases i; exact h1]; exact discreteMoment_biharmonic1D_one
    · rw [show α = ![2] by ext i; fin_cases i; exact h2]; exact discreteMoment_biharmonic1D_two
    · rw [show α = ![3] by ext i; fin_cases i; exact h3]; exact discreteMoment_biharmonic1D_three
  · rw [discreteMoment_biharmonic1D_four]; norm_num

/-- Homogeneous moment polynomial of `biharmonic1D`: $P_4(\xi) = \frac{1}{16}\xi_0^4$
($\kappa_4 = 1/16$, `subsec:app-symmetric`). -/
theorem momentPoly_biharmonic1D (ξ : Fin 1 → ℝ) :
    momentPoly biharmonic1D 4 ξ = ((1 / 16 * ξ 0 ^ 4 : ℝ) : ℂ) := by
  rw [momentPoly_def, piAntidiag_fin1', Finset.sum_singleton, discreteMoment_biharmonic1D_four]
  have hfac : MultiIndex.factorial (![4] : MultiIndex 1) = 24 := by
    rw [MultiIndex.factorial_def, Fin.prod_univ_one]; decide
  rw [hfac, MultiIndex.monomial_def, Fin.prod_univ_one]; push_cast; ring

/-- Ellipticity constant $\kappa_4 = 1/16$ of `biharmonic1D` (`subsec:app-symmetric`). -/
theorem ellipticityConst_biharmonic1D :
    ellipticityConst biharmonic1D 4 = 1 / 16 := by
  have hsphere : ∀ ξ : Metric.sphere (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1,
      ‖momentPoly biharmonic1D 4 ξ.1.ofLp‖ = 1 / 16 := by
    intro ξ
    have hnorm : ‖ξ.1‖ = 1 := by simpa [Metric.mem_sphere] using ξ.2
    have hsq : ξ.1.ofLp 0 ^ 2 = 1 := by
      have hsq' := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq'
      simpa [Real.norm_eq_abs, sq_abs] using hsq'
    have hpow4 : ξ.1.ofLp 0 ^ 4 = 1 := by calc
      ξ.1.ofLp 0 ^ 4 = (ξ.1.ofLp 0 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hsq]; norm_num
    rw [momentPoly_biharmonic1D, hpow4, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    norm_num
  have hne : Nonempty (Metric.sphere (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1) := by
    refine ⟨⟨WithLp.toLp 2 ![1], ?_⟩⟩
    rw [Metric.mem_sphere, show (WithLp.toLp 2 (0 : Fin 1 → ℝ)) = 0 from rfl,
      dist_zero_right, PiLp.norm_eq_of_L2]
    simp
  have hrange :
      Set.range (fun ξ : Metric.sphere (WithLp.toLp 2 (0 : Fin 1 → ℝ)) 1 ↦
        ‖momentPoly biharmonic1D 4 ξ.1.ofLp‖) = {1 / 16} := by
    ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨ξ, hξ⟩ ↦ hξ ▸ hsphere ξ, fun hx ↦ ⟨hne.some, hx ▸ hsphere _⟩⟩
  rw [ellipticityConst_def, hrange, csInf_singleton]

/-- Fourier symbol of `biharmonic1D`:
$\widehat{H}(\theta) = \frac{1}{4}(\cos\theta_0 - 1)^2$ (`eq:biharm-symbol`). -/
theorem fourierSymbol_biharmonic1D (θ : Fin 1 → ℝ) :
    fourierSymbol biharmonic1D θ = ((1 / 4 * (Real.cos (θ 0) - 1) ^ 2 : ℝ) : ℂ) := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [fourierSymbol_def, sum_offsets_five' _ rfl, hm2, hm1, h0, hp1, hp2]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Int.cast_neg, Int.cast_ofNat, Int.cast_one,
    Int.cast_zero, mul_neg, mul_one, mul_zero, Complex.exp_zero]
  simp only [neg_mul, neg_neg]
  simp only [← neg_mul]
  have he2 : (θ 0 : ℂ) * 2 = ((2 * θ 0 : ℝ) : ℂ) := by push_cast; ring
  rw [he2]
  have htrig :
      (1 / 8 : ℂ) * (Real.cos (2 * θ 0) : ℂ) - (1 / 2 : ℂ) * (Real.cos (θ 0) : ℂ) + 3 / 8 =
        ((1 / 4 * (Real.cos (θ 0) - 1) ^ 2 : ℝ) : ℂ) := by
    rw [Real.cos_two_mul (θ 0)]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  linear_combination (1 / 16 : ℂ) * exp_I_add_exp_neg_I' (2 * θ 0) -
    (4 / 16 : ℂ) * exp_I_add_exp_neg_I' (θ 0) + htrig

/-- Zero set of `biharmonic1D` in $[-\pi, \pi]$ is $\{0\}$. -/
theorem fourierSymbol_biharmonic1D_eq_zero_iff {θ : Fin 1 → ℝ}
    (hθ : θ 0 ∈ Set.Icc (-Real.pi) Real.pi) :
    fourierSymbol biharmonic1D θ = 0 ↔ θ 0 = 0 := by
  rw [fourierSymbol_biharmonic1D, Complex.ofReal_eq_zero]
  have hsq : 1 / 4 * (Real.cos (θ 0) - 1) ^ 2 = 0 ↔ Real.sin (θ 0 / 2) = 0 := by
    rw [cos_eq_one_sub_two_sin_sq_half' (θ 0)]
    refine ⟨fun h ↦ sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (Real.sin (θ 0 / 2))]),
      fun h ↦ by simp [h]⟩
  rw [hsq, Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos])
    (by linarith [hθ.2, Real.pi_pos])]
  exact ⟨fun h ↦ by linarith, fun h ↦ by simp [h]⟩

/-- Symbol zero set of `biharmonic1D` on $[-\pi, \pi]$ is $\{0\}$. -/
theorem symbolZeroSet_biharmonic1D :
    symbolZeroSet biharmonic1D = {0} := by
  ext θ
  simp only [symbolZeroSet_def, piBox_def, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hθ, hz⟩
    have h0 := (fourierSymbol_biharmonic1D_eq_zero_iff (hθ 0)).mp hz
    ext i; fin_cases i; exact h0
  · rintro rfl
    have hmem : ∀ i : Fin 1, (0 : Fin 1 → ℝ) i ∈ Set.Icc (-Real.pi) Real.pi :=
      fun _ ↦ ⟨neg_nonpos.mpr Real.pi_nonneg, Real.pi_nonneg⟩
    exact ⟨hmem, (fourierSymbol_biharmonic1D_eq_zero_iff (hmem 0)).mpr rfl⟩

/-- Optimal subnormalization of `biharmonic1D`:
$\|\widehat{H}\|_\infty = \lambda = 1$ via common phase $\varphi = 0$ at $\theta^\star = (\pi)$
(`eq:biharm-optimal`). -/
theorem symbolSupNorm_biharmonic1D :
    symbolSupNorm biharmonic1D = 1 := by
  rcases biharmonic1D_coeffs with ⟨hm2, hm1, h0, hp1, hp2⟩
  rw [← subnormalization_biharmonic1D]
  refine symbolSupNorm_eq_subnormalization_of_commonPhase biharmonic1D
    ⟨fun _ ↦ Real.pi, 0, fun _ ↦ ⟨by linarith [Real.pi_pos], le_rfl⟩, fun t ht ↦ ?_⟩
  change t ∈ laplacian1DFourthOrderOffsets at ht
  rw [laplacian1DFourthOrderOffsets, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · rw [hm2]; norm_num [exp_I_pi_mul_two']
  · rw [hm1]; norm_num [exp_I_mul_pi']
  · rw [h0]; simp
  · rw [hp1]; norm_num [exp_neg_I_mul_pi']
  · rw [hp2]; norm_num [exp_neg_I_pi_mul_two'']

/-- Closed-form single-mode post-selection probability for `biharmonic1D` (`eq:biharm-psucc`):
$p_{\mathrm{succ}}(\ket{\chi_{\theta_k}}) = \frac{1}{16}(\cos\theta_k - 1)^4$. -/
theorem postSelectProb_biharmonic1D_fourierBasisVec (N : ℕ) [NeZero N]
    (k : Fin 1 → ZMod N) :
    postSelectProb (ancillaQubits biharmonic1D) 1 N
      (shiftLCUUnitary 1 N biharmonic1D
        (by rw [subnormalization_biharmonic1D]; exact zero_lt_one))
      (fourierBasisVec 1 N k) =
      (1 / 16) * (Real.cos (brillouinFreq N k 0) - 1) ^ 4 := by
  rw [postSelectProb_shiftLCU_eq_norm_sq, subnormalization_biharmonic1D, one_pow, div_one,
    stencilCLM_fourierBasisVec, norm_smul, norm_fourierBasisVec, mul_one,
    fourierSymbol_biharmonic1D, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

/-- Safe-band success-probability guarantee for `biharmonic1D` in the small-$\delta$ regime
(`subsec:app-symmetric`, $m = 4$, $\kappa_4 = 1/16$):
$$p_{\mathrm{succ}}(\ket{v}) \ge \frac{\delta^8}{1024}\,\eta_\delta(\ket{v}).$$ -/
theorem postSelectProb_biharmonic1D_ge_safeBand_smallDelta (N : ℕ) [NeZero N]
    {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ellipticityConst biharmonic1D 4 * δ ^ 4 ≤
      2 * outerSymbolMin biharmonic1D 4)
    (v : SystemSpace 1 N) :
    (δ ^ 8 / 1024) * safeBandSpectralMass 1 N biharmonic1D δ v ≤
      postSelectProb (ancillaQubits biharmonic1D) 1 N
        (shiftLCUUnitary 1 N biharmonic1D
          (by rw [subnormalization_biharmonic1D]; exact zero_lt_one)) v := by
  have hκ : 0 < ellipticityConst biharmonic1D 4 := by
    rw [ellipticityConst_biharmonic1D]; norm_num
  have hbound := postSelectProb_shiftLCU_ge_safeBand_smallDelta 1 N 4 biharmonic1D
    (by rw [subnormalization_biharmonic1D]; exact zero_lt_one)
    hasMomentOrder_biharmonic1D (by decide) hκ symbolZeroSet_biharmonic1D hδ hsmall v
  have hpre :
      (ellipticityConst biharmonic1D 4 ^ 2 * δ ^ (2 * 4)) /
          (4 * subnormalization biharmonic1D ^ 2) = δ ^ 8 / 1024 := by
    rw [ellipticityConst_biharmonic1D, subnormalization_biharmonic1D]; ring
  rwa [hpre] at hbound

/-- **Eq. (`eq:biharm-psucc`)**: as $h = 1/(N+1) \to 0$ ($N \to \infty$), the single-mode
biharmonic success probability satisfies
$$h^{-8}\,p_{\mathrm{succ}}(\ket{\chi_{k, h}}) \xrightarrow[h \to 0]{} \frac{(2\pi k)^8}{256}.$$ -/
theorem tendsto_inv_gridStep_pow_eight_mul_postSelectProb_biharmonic1D (k : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (gridStep (N + 1))⁻¹ ^ 8 *
          postSelectProb (ancillaQubits biharmonic1D) 1 (N + 1)
            (shiftLCUUnitary 1 (N + 1) biharmonic1D
              (by rw [subnormalization_biharmonic1D]; exact zero_lt_one))
            (fourierBasisVec 1 (N + 1) (fun _ ↦ (k : ZMod (N + 1)))))
      Filter.atTop (nhds ((2 * Real.pi * (k : ℝ)) ^ 8 / 256)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
    dsimp only
    rw [postSelectProb_biharmonic1D_fourierBasisVec]
    simp [brillouinFreq_def]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let θ : ℕ → ℝ := fun N ↦ 2 * Real.pi * (k : ℝ) * gridStep (N + 1)
    have hθ_ne : ∀ N : ℕ, θ N ≠ 0 := fun N ↦ by
      dsimp [θ]; exact mul_ne_zero (by positivity) (gridStep_pos (N + 1)).ne'
    have hθ_tendsto : Filter.Tendsto θ Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hθ_ne⟩
      have hgrid : Filter.Tendsto (fun N : ℕ ↦ gridStep (N + 1)) Filter.atTop (nhds 0) := by
        have hcomp := tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
        refine hcomp.congr' (Filter.Eventually.of_forall fun N ↦ ?_)
        simp [gridStep_def]
      simpa [θ] using (tendsto_const_nhds (x := 2 * Real.pi * (k : ℝ))).mul hgrid
    have hsin_div : Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [Real.sin_zero, Real.cos_zero, zero_add, sub_zero, smul_eq_mul, div_eq_inv_mul]
        using hderiv
    have hhalf : Filter.Tendsto (fun x : ℝ ↦ x / 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ ?_⟩
      · simpa using
          ((continuousAt_id (x := (0 : ℝ))).div_const 2).tendsto.mono_left nhdsWithin_le_nhds
      · rw [Set.mem_compl_singleton_iff] at hx ⊢
        exact div_ne_zero hx (by norm_num)
    have hlim0 :
        Filter.Tendsto (fun x : ℝ ↦ ((1 / 16 : ℝ) * (Real.cos x - 1) ^ 4) / x ^ 8)
          (nhdsWithin 0 {0}ᶜ) (nhds (1 / 256)) := by
      have hpow := (hsin_div.comp hhalf).pow 8
      have hconst := (tendsto_const_nhds (x := (1 / 256 : ℝ))).mul hpow
      rw [one_pow, mul_one] at hconst
      refine hconst.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      simp only [Function.comp_apply]
      rw [cos_eq_one_sub_two_sin_sq_half' x,
        show Real.sin (x / 2) / (x / 2) = 2 * Real.sin (x / 2) / x by ring, div_pow, mul_pow]
      field_simp [hx0]; ring
    have hcomp := (tendsto_const_nhds (x := (2 * Real.pi * (k : ℝ)) ^ 8)).mul
      (hlim0.comp hθ_tendsto)
    have hlim : (2 * Real.pi * (k : ℝ)) ^ 8 * (1 / 256 : ℝ) =
        (2 * Real.pi * (k : ℝ)) ^ 8 / 256 := by ring
    rw [hlim] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with N hN
    rw [postSelectProb_biharmonic1D_fourierBasisVec, brillouinFreq_def,
      ZMod.val_natCast_of_lt (Nat.lt_succ_of_le hN)]
    have hbril : 2 * Real.pi * (k : ℝ) / ((N + 1 : ℕ) : ℝ) = θ N := by
      dsimp [θ]; rw [gridStep_def]; ring
    rw [hbril]
    have hgs : gridStep (N + 1) ≠ 0 := (gridStep_pos (N + 1)).ne'
    have hne0 : θ N ≠ 0 := hθ_ne N
    have hθ_eq : θ N = 2 * Real.pi * (k : ℝ) * gridStep (N + 1) := rfl
    simp only [Function.comp_apply]
    field_simp [hne0, hgs]
    rw [hθ_eq]; ring

end Biharmonic1D

section StencilReflection

/-- Spatial reflection $\tilde{S}$ of a shift stencil $S$, with offset set $-T$ and coefficients
$\tilde{c}_t := c_{-t}$ (**Remark 7.1**). -/
def reflectStencil {d : ℕ} (S : ShiftStencil d) : ShiftStencil d where
  offsets := S.offsets.image Neg.neg
  coeff t := S.coeff (-t)
  coeff_of_notMem t ht := by
    apply S.coeff_of_notMem; intro hmem
    exact ht (Finset.mem_image.mpr ⟨-t, hmem, neg_neg t⟩)

private lemma sum_reflectStencil_offsets {d : ℕ} {M : Type*} [AddCommMonoid M]
    (S : ShiftStencil d) (f : (Fin d → ℤ) → M) :
    ∑ t ∈ (reflectStencil S).offsets, f t = ∑ t ∈ S.offsets, f (-t) :=
  Finset.sum_nbij' (fun t ↦ -t) (fun t ↦ -t)
    (fun t ht ↦ by rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩; rwa [neg_neg])
    (fun t ht ↦ Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    (fun t _ ↦ neg_neg t) (fun t _ ↦ neg_neg t) (fun t _ ↦ congrArg f (neg_neg t).symm)

/-- **Remark 7.1**: spatial reflection transforms discrete moments by
$\mu_\alpha(\tilde{S}) = (-1)^{|\alpha|} \mu_\alpha(S)$. -/
theorem discreteMoment_reflectStencil {d : ℕ} (S : ShiftStencil d) (α : MultiIndex d) :
    discreteMoment (reflectStencil S) α =
      (-1 : ℂ) ^ MultiIndex.degree α * discreteMoment S α := by
  rw [discreteMoment_def, discreteMoment_def, sum_reflectStencil_offsets, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hc : (reflectStencil S).coeff (-t) = S.coeff t := by simp [reflectStencil]
  have hfun : (fun i : Fin d ↦ ((t i : ℂ))) = (-1 : ℂ) • (fun i : Fin d ↦ ((-t) i : ℂ)) := by
    ext i; simp
  rw [hc, hfun, MultiIndex.monomial_smul]
  have hsq : (-1 : ℂ) ^ MultiIndex.degree α * (-1 : ℂ) ^ MultiIndex.degree α = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination -(S.coeff t * MultiIndex.monomial (fun i : Fin d ↦ ((-t) i : ℂ)) α) * hsq

/-- **Remark 7.1**: spatial reflection preserves the $\ell^1$ subnormalization
$\lambda(\tilde{S}) = \lambda(S)$. -/
theorem subnormalization_reflectStencil {d : ℕ} (S : ShiftStencil d) :
    subnormalization (reflectStencil S) = subnormalization S := by
  rw [subnormalization_def, subnormalization_def, sum_reflectStencil_offsets]
  simp only [reflectStencil, neg_neg]

/-- **Remark 7.1**: spatial reflection negates the frequency argument of the Fourier symbol:
$\widehat{H}_{\tilde{S}}(\theta) = \widehat{H}_S(-\theta)$. -/
theorem fourierSymbol_reflectStencil {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) :
    fourierSymbol (reflectStencil S) θ = fourierSymbol S (-θ) := by
  rw [fourierSymbol_def, fourierSymbol_def, sum_reflectStencil_offsets]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [reflectStencil, neg_neg]; congr 3; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp

/-- **Remark 7.1**: $|\widehat{H}_{\tilde{S}}(\theta)| = |\widehat{H}_S(-\theta)|$. -/
theorem norm_fourierSymbol_reflectStencil {d : ℕ} (S : ShiftStencil d) (θ : Fin d → ℝ) :
    ‖fourierSymbol (reflectStencil S) θ‖ = ‖fourierSymbol S (-θ)‖ :=
  congrArg norm (fourierSymbol_reflectStencil S θ)

/-- **Remark 7.1** (real stencils): for any stencil with real coefficients, spatial reflection
leaves the symbol magnitude $|\widehat{H}(\theta)|$ invariant. -/
theorem norm_fourierSymbol_reflectStencil_of_real {d : ℕ} (S : ShiftStencil d)
    (hreal : ∀ t ∈ S.offsets, (S.coeff t).im = 0) (θ : Fin d → ℝ) :
    ‖fourierSymbol (reflectStencil S) θ‖ = ‖fourierSymbol S θ‖ := by
  rw [fourierSymbol_reflectStencil]
  have hconj : fourierSymbol S (-θ) = starRingEnd ℂ (fourierSymbol S θ) := by
    rw [fourierSymbol_def, fourierSymbol_def, map_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [map_mul, Complex.conj_eq_iff_im.mpr (hreal t ht), ← Complex.exp_conj]; congr 2
    simp only [map_mul, map_neg, Complex.conj_I, map_sum, Complex.conj_ofReal,
      map_intCast, Pi.neg_apply, Complex.ofReal_neg]
    have hsum : (∑ x : Fin d, -(θ x : ℂ) * (t x : ℂ)) =
        -∑ x : Fin d, (θ x : ℂ) * (t x : ℂ) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  rw [hconj]; change ‖star (fourierSymbol S θ)‖ = ‖fourierSymbol S θ‖; rw [norm_star]

end StencilReflection

end Papers.arxiv_2607_11596
