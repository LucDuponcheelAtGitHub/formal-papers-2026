module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Ryan O'Loughlin,
   "Sharp spectral constants for scaled $q$-numerical ranges", arXiv:2608.09866 (v1),
   https://arxiv.org/abs/2608.09866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CrouzeixPalencia.SpectralSet
public import PaperLib.Analysis.CrouzeixTheorem.CrouzeixConjecture
public import Papers.arxiv_2608_09866.AbstractTransfer

/-!
# Sharp Spectral Constants for Scaled $q$-Numerical Ranges

This module formalizes Section 4 and the main result of
`arXiv:2608.09866v1` (*Sharp spectral constants for scaled $q$-numerical ranges*, by Mohamed Amine
Aouichaoui and Ryan O'Loughlin):

1. **General numerical-range transfer (`scaledQNumericalRange_isCSpectralSet_of_numericalRange`)**:
   if $n$ has cardinality at least $2$ and $W(B)$ is a $C$-spectral set for every
   $B \in M_n(\mathbb{C})$ ($C \ge 1$), then for every $A \in M_n(\mathbb{C})$ and every
   $q \in \mathbb{C}$ with $0 < |q| \le 1$, the scaled $q$-numerical range $\Omega_q(A)$ is a
   $\max\left\{1, \frac{C |q|}{1 + \sqrt{1 - |q|^2}}\right\}$-spectral set for $A$.
2. **Unconditional Crouzeix--Palencia transfer
   (`scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`)**: instantiating with the
   Crouzeix--Palencia constant $1 + \sqrt{2}$ yields an unconditional spectral-set bound under
   standard Lean axioms.
3. **Universal sharpness lower bound
   (`le_universalScaledQSpectralConst_of_isUniversalScaledQSpectralConst` and
   `le_universalScaledQSpectralConst`)**: evaluating the $2 \times 2$ nilpotent shift
   $N = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$ on $p(z) = z$ gives
   $\mathfrak{C}_q \ge \max\left\{1, \frac{2|q|}{1 + \sqrt{1 - |q|^2}}\right\}$ in every universe.
4. **Main theorem (`thm_q_transfer` and `thm_q_transfer_piecewise`)**: under Crouzeix's
   $2$-spectral-set conjecture `Matrix.CrouzeixConjecture`, for every $0 < |q| \le 1$,
   $$\mathfrak{C}_q = \max\left\{1, \frac{2|q|}{1 + \sqrt{1 - |q|^2}}\right\}
     = \begin{cases} 1, & 0 < |q| \le \frac{4}{5}, \\
       \frac{2|q|}{1 + \sqrt{1 - |q|^2}}, & \frac{4}{5} \le |q| \le 1. \end{cases}$$

## Main declarations

- `scaledQNumericalRange_isCSpectralSet_of_numericalRange`,
  `scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`.
- `le_universalScaledQSpectralConst_of_isUniversalScaledQSpectralConst`,
  `le_universalScaledQSpectralConst`.
- `thm_q_transfer`, `thm_q_transfer_piecewise`.

## Source correspondence

- `sharp_similarity_transfer_scaled_q_numerical_ranges.tex` (`arXiv:2608.09866v1`):
  - Section 1, Eq. (1.3) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:128-132`) and
    Section 4, Theorem 4.1 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:717-726`):
    `scaledQNumericalRange_isCSpectralSet_of_numericalRange`,
    `scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`,
    `le_universalScaledQSpectralConst_of_isUniversalScaledQSpectralConst`,
    `le_universalScaledQSpectralConst`, `thm_q_transfer`, `thm_q_transfer_piecewise`.

## Formalization Notes

- Theorem 4.1 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:717-726`) invokes a 2026
  preprint (`Jin`, Preprints 202607.1919 v4; see also `arXiv:2608.03841v1`) for Crouzeix's
  $2$-spectral-set conjecture on classical numerical ranges $W(B)$. Here `thm_q_transfer` and
  `thm_q_transfer_piecewise` take `(hCr : Matrix.CrouzeixConjecture.{u})` as an explicit
  propositional hypothesis, while `scaledQNumericalRange_isCSpectralSet_of_numericalRange`,
  `scaledQNumericalRange_isCSpectralSet_crouzeixPalencia`, and `le_universalScaledQSpectralConst`
  are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace Polynomial

namespace Papers.arxiv_2608_09866

/-! ### 1. General Numerical-Range Transfer and Unconditional Crouzeix--Palencia Bound -/

section NumericalRangeTransfer

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isCSpectralSet_mono {K : Set ℂ} {C₁ C₂ : ℝ} {A : Matrix n n ℂ}
    (h1 : A.IsCSpectralSet K C₁) (h12 : C₁ ≤ C₂) : A.IsCSpectralSet K C₂ := by
  rw [Matrix.isCSpectralSet_iff] at h1 ⊢
  refine ⟨h1.1, h1.2.1, h1.2.2.1.trans h12, fun f hf ↦ ?_⟩
  exact (h1.2.2.2 f hf).trans
    (mul_le_mul_of_nonneg_right h12 (Complex.uniformNormOn_nonneg f K))

private lemma isCSpectralSet_singleton_smul_one [Nonempty n] (c : ℂ) :
    (c • (1 : Matrix n n ℂ)).IsCSpectralSet {c} 1 := by
  rw [Matrix.isCSpectralSet_iff_polynomial_of_convex (convex_singleton c)]
  refine ⟨isCompact_singleton, ?_, le_rfl, fun p ↦ ?_⟩
  · intro μ hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hμ
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    have hsub : μ • (1 : Matrix n n ℂ) - c • 1 = (μ - c) • 1 := by
      rw [sub_smul]
    have hdet : ((μ - c) • (1 : Matrix n n ℂ)).det = (μ - c) ^ Fintype.card n := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
    apply hμ
    rw [hsub, hdet]
    exact Ne.isUnit (pow_ne_zero _ (sub_ne_zero.mpr hne))
  · have haeval :
        Polynomial.aeval (c • (1 : Matrix n n ℂ)) p = p.eval c • (1 : Matrix n n ℂ) := by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq, add_smul]
      | monomial k a =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_pow, one_pow,
          mul_smul_comm, smul_mul_assoc, Matrix.mul_one, smul_smul, mul_comm,
          Polynomial.eval_monomial]
    rw [haeval, norm_smul, l2_opNorm_one, mul_one, one_mul]
    exact Complex.norm_le_uniformNormOn_of_isCompact isCompact_singleton
      (continuousOn_singleton (fun z ↦ p.eval z) c) (Set.mem_singleton c)

/-- **Transfer from the classical numerical range to scaled $q$-numerical ranges**: if
`2 ≤ Fintype.card n` and `W(B)` is a `C`-spectral set (`1 ≤ C`) for every `B : Matrix n n ℂ`,
then for every `A : Matrix n n ℂ` and every `q : ℂ` with `0 < ‖q‖ ≤ 1`, `A.scaledQNumericalRange q`
is a `max 1 (C * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2)))`-spectral set for `A`. -/
theorem scaledQNumericalRange_isCSpectralSet_of_numericalRange (hn : 2 ≤ Fintype.card n)
    {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ B : Matrix n n ℂ, B.IsCSpectralSet B.numericalRange C)
    (A : Matrix n n ℂ) {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ ≤ 1) :
    A.IsCSpectralSet (A.scaledQNumericalRange q)
      (max 1 (C * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2)))) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have hC_div : C * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2)) = C / chi ‖q‖ := by
    rw [div_eq_mul_inv (C * ‖q‖), mul_assoc, ← div_eq_mul_inv, ← inv_chi ‖q‖, div_eq_mul_inv]
  rcases eq_or_lt_of_le hq1 with hq_eq1 | hq_lt1
  · have hrange : A.scaledQNumericalRange q = A.numericalRange := by
      rw [prop_nesting_part1 hq0 hq1 A, hq_eq1, Complex.ofReal_one,
        Matrix.scaledQNumericalRange_one_eq_numericalRange]
    have hconst : max 1 (C * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2))) = C := by
      rw [hq_eq1]
      have hval : C * 1 / (1 + Real.sqrt (1 - 1 ^ 2)) = C := by norm_num
      rw [hval, max_eq_right hC1]
    rw [hrange, hconst]
    exact hC A
  · by_cases hscalar : ∃ c : ℂ, A = c • (1 : Matrix n n ℂ)
    · obtain ⟨c, rfl⟩ := hscalar
      have hrange : (c • (1 : Matrix n n ℂ)).scaledQNumericalRange q = {c} := by
        rw [prop_nesting_part1 hq0 hq1]
        exact Matrix.scaledQNumericalRange_smul_one hn
          (Complex.ofReal_ne_zero.mpr hq0.ne')
          (by simpa [Real.norm_of_nonneg hq0.le] using hq1) c
      rw [hrange]
      exact isCSpectralSet_mono (isCSpectralSet_singleton_smul_one c) (le_max_left 1 _)
    · let D : Set ℂ := interior (A.scaledQNumericalRange (‖q‖ : ℂ))
      have hD_open : IsOpen D := isOpen_interior
      have hD_conv : Convex ℝ D := (Matrix.convex_scaledQNumericalRange (‖q‖ : ℂ) A).interior
      have hD_bdd : Bornology.IsBounded D :=
        (Matrix.isCompact_scaledQNumericalRange (‖q‖ : ℂ) A).isBounded.subset interior_subset
      have hAD : spectrum ℂ A ⊆ D := (prop_nesting_part3 hn hq0 hq_lt1 A).mpr hscalar
      have hchi_gt1 : 1 < chi ‖q‖ := one_lt_chi hq0 hq_lt1
      have hK_sub : ∀ S : Matrix n n ℂ,
          IsUnit S.det → condNumber S < chi ‖q‖ →
            CompactSubsetOpen (S⁻¹ * A * S).numericalRange D :=
        fun S hS hkap ↦ cor_similarity_interior_part2 hn hq0 hq_lt1 hscalar hS hkap
      have htrans := thm_abstract_transfer hC hD_open hD_conv hD_bdd hAD hchi_gt1 hK_sub
      have hcl_eq : closure D = A.scaledQNumericalRange q := by
        rw [prop_nesting_part1 hq0 hq1 A]
        exact Matrix.closure_interior_scaledQNumericalRange_eq hn
          (by simpa [Real.norm_of_nonneg hq0.le] using hq0)
          (by simpa [Real.norm_of_nonneg hq0.le] using hq_lt1) hscalar
      have hopt := Matrix.isCSpectralSet_optimalSpectralConst_closure hD_open hD_bdd hAD
      rw [hcl_eq] at hopt htrans
      rw [hC_div]
      exact isCSpectralSet_mono hopt htrans

private lemma isCSpectralSet_numericalRange_crouzeixPalencia [Nontrivial n] (B : Matrix n n ℂ) :
    B.IsCSpectralSet B.numericalRange Matrix.crouzeixPalenciaConst := by
  rw [B.isCSpectralSet_iff_polynomial_of_convex B.convex_numericalRange,
    Matrix.crouzeixPalenciaConst_def]
  refine ⟨B.isCompact_numericalRange, B.spectrum_subset_numericalRange,
    by linarith [Real.sqrt_nonneg 2], fun p ↦ ?_⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM, Matrix.toEuclideanCLM_aeval,
    ← Matrix.toEuclideanCLM_numericalRange]
  exact (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B).norm_aeval_le_crouzeixPalencia p

/-- **Unconditional Crouzeix--Palencia bound for scaled $q$-numerical ranges**: for any
`2 ≤ Fintype.card n`, `A : Matrix n n ℂ`, and `0 < ‖q‖ ≤ 1`, `A.scaledQNumericalRange q` is a
`max 1 ((1 + Real.sqrt 2) * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2)))`-spectral set for `A`, proved
unconditionally under standard Lean axioms. -/
theorem scaledQNumericalRange_isCSpectralSet_crouzeixPalencia (hn : 2 ≤ Fintype.card n)
    (A : Matrix n n ℂ) {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ ≤ 1) :
    A.IsCSpectralSet (A.scaledQNumericalRange q)
      (max 1 ((1 + Real.sqrt 2) * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2)))) := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h1 : 1 ≤ Matrix.crouzeixPalenciaConst := by
    rw [Matrix.crouzeixPalenciaConst_def]
    linarith [Real.sqrt_nonneg 2]
  have h := scaledQNumericalRange_isCSpectralSet_of_numericalRange hn h1
    isCSpectralSet_numericalRange_crouzeixPalencia A hq0 hq1
  rwa [Matrix.crouzeixPalenciaConst_def] at h

end NumericalRangeTransfer

/-! ### 2. Sharpness Lower Bound via $2 \times 2$ Nilpotent Witness -/

section SharpnessLowerBound

private lemma sum_ulift_fin_two.{u} {M : Type*} [AddCommMonoid M] (f : ULift.{u} (Fin 2) → M) :
    ∑ x : ULift.{u} (Fin 2), f x = f (ULift.up 0) + f (ULift.up 1) := by
  rw [← Equiv.sum_comp Equiv.ulift.symm, Fin.sum_univ_two]
  rfl

private lemma ulift_fin_two_nilpotent_norm_ge.{u} :
    let N₀ : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ :=
      Matrix.single (ULift.up 0) (ULift.up 1) (2 : ℂ)
    (2 : ℝ) ≤ ‖N₀‖ := by
  intro N₀
  let v : EuclideanSpace ℂ (ULift.{u} (Fin 2)) := EuclideanSpace.single (ULift.up 1) (1 : ℂ)
  have hv1 : ‖v‖ = 1 := by simp [v]
  let T := Matrix.toEuclideanCLM (n := ULift.{u} (Fin 2)) (𝕜 := ℂ) N₀
  have hTv0 : (T v).ofLp (ULift.up 0) = 2 := by
    change (N₀ *ᵥ v.ofLp) (ULift.up 0) = 2
    rw [Matrix.mulVec_eq_sum, sum_ulift_fin_two]
    simp [N₀, v, Matrix.single]
  have h2_le : (2 : ℝ) ≤ ‖T v‖ := by
    calc (2 : ℝ) = ‖(T v).ofLp (ULift.up 0)‖ := by rw [hTv0, Complex.norm_ofNat]
      _ ≤ ‖T v‖ := PiLp.norm_apply_le (T v) (ULift.up 0)
  have hle := T.le_opNorm v
  rw [Matrix.l2_opNorm_toEuclideanCLM, hv1, mul_one] at hle
  linarith

private lemma ulift_fin_two_nilpotent_scaledQNumericalRange_subset.{u} {q : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ ≤ 1) :
    let N₀ : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ :=
      Matrix.single (ULift.up 0) (ULift.up 1) (2 : ℂ)
    N₀.scaledQNumericalRange q ⊆
      Metric.closedBall (0 : ℂ) ((1 + Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) := by
  intro N₀ z hz
  set r : ℝ := ‖q‖
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [prop_nesting_part1 hq0 hq1 N₀, Matrix.mem_scaledQNumericalRange_iff_mul_mem hr_ne] at hz
  obtain ⟨x, y, hx, hy, hyx, hyNx⟩ := Matrix.mem_qNumericalRange_iff.mp hz
  let i0 : ULift.{u} (Fin 2) := ULift.up 0
  let i1 : ULift.{u} (Fin 2) := ULift.up 1
  have hN_form : ⟪y, N₀.toEuclideanLin x⟫_ℂ = 2 * star (y.ofLp i0) * x.ofLp i1 := by
    rw [PiLp.inner_apply, sum_ulift_fin_two]
    simp only [Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, N₀, i0, i1,
      Matrix.mulVec_eq_sum, sum_ulift_fin_two, Matrix.single]
    simp
    ring
  rw [Metric.mem_closedBall, dist_zero_right]
  have hmul_norm : r * ‖z‖ = 2 * (‖y.ofLp i0‖ * ‖x.ofLp i1‖) := by
    calc r * ‖z‖ = ‖(r : ℂ) * z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      _ = ‖⟪y, N₀.toEuclideanLin x⟫_ℂ‖ := by rw [hyNx]
      _ = ‖2 * star (y.ofLp i0) * x.ofLp i1‖ := by rw [hN_form]
      _ = 2 * (‖y.ofLp i0‖ * ‖x.ofLp i1‖) := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_star]
          ring
  let a : ℝ := ‖y.ofLp i0‖
  let a' : ℝ := ‖y.ofLp i1‖
  let b' : ℝ := ‖x.ofLp i0‖
  let b : ℝ := ‖x.ofLp i1‖
  have hx_sq : b' ^ 2 + b ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, sum_ulift_fin_two] at h
    exact h.symm
  have hy_sq : a ^ 2 + a' ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq y
    rw [hy, one_pow, sum_ulift_fin_two] at h
    exact h.symm
  have hr_le : r ≤ a * b' + a' * b := by
    have hinner : ⟪y, x⟫_ℂ = star (y.ofLp i0) * x.ofLp i0 + star (y.ofLp i1) * x.ofLp i1 := by
      rw [PiLp.inner_apply, sum_ulift_fin_two]
      simp only [RCLike.inner_apply, ← RCLike.star_def, i0, i1]
      ring
    rw [show r = ‖⟪y, x⟫_ℂ‖ by rw [hyx, Complex.norm_real, Real.norm_of_nonneg hq0.le], hinner]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_star]
    rfl
  set s : ℝ := Real.sqrt (1 - r ^ 2)
  have hnn : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hlag : (a * b - a' * b') ^ 2 = (a ^ 2 + a' ^ 2) * (b' ^ 2 + b ^ 2) -
      (a * b' + a' * b) ^ 2 := by ring
  rw [hx_sq, hy_sq, mul_one] at hlag
  have hdiff_sq : (a * b - a' * b') ^ 2 ≤ s ^ 2 := by
    rw [Real.sq_sqrt hnn]
    nlinarith [sq_nonneg (a * b' + a' * b - r)]
  have hdiff_le : a * b - a' * b' ≤ s := by nlinarith
  have hsum_le : a * b + a' * b' ≤ 1 := by nlinarith [sq_nonneg (a - b), sq_nonneg (a' - b')]
  have hab_le : 2 * (a * b) ≤ 1 + s := by linarith
  rw [le_div_iff₀ hq0, mul_comm]
  linarith

/-- Any admissible universal scaled $q$-spectral constant `C`
(`IsUniversalScaledQSpectralConst.{u} q C`) satisfies
$\max\left\{1, \frac{2|q|}{1 + \sqrt{1 - |q|^2}}\right\} \le C$. -/
theorem le_universalScaledQSpectralConst_of_isUniversalScaledQSpectralConst.{u} {q : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ ≤ 1) {C : ℝ}
    (hC : IsUniversalScaledQSpectralConst.{u} q C) :
    max 1 (2 * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2))) ≤ C := by
  obtain ⟨hC1, hC_all⟩ := isUniversalScaledQSpectralConst_iff.mp hC
  refine max_le hC1 ?_
  let n₀ := ULift.{u} (Fin 2)
  have hn₀ : 2 ≤ Fintype.card n₀ := by simp [n₀]
  let N₀ : Matrix n₀ n₀ ℂ := Matrix.single (ULift.up 0) (ULift.up 1) (2 : ℂ)
  have hspec := (Matrix.isCSpectralSet_iff_polynomial_of_convex
    (N₀.convex_scaledQNumericalRange q) C N₀).mp (hC_all n₀ hn₀ N₀)
  have hpoly := hspec.2.2.2 (Polynomial.X : ℂ[X])
  rw [Polynomial.aeval_X] at hpoly
  have h2_le : (2 : ℝ) ≤ ‖N₀‖ := ulift_fin_two_nilpotent_norm_ge.{u}
  have hsub := ulift_fin_two_nilpotent_scaledQNumericalRange_subset.{u} hq0 hq1
  set R : ℝ := (1 + Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖
  have hR_nonneg : 0 ≤ R :=
    div_nonneg (by linarith [Real.sqrt_nonneg (1 - ‖q‖ ^ 2)]) hq0.le
  have hunif_le : Complex.uniformNormOn
      (fun z ↦ (Polynomial.X : ℂ[X]).eval z) (N₀.scaledQNumericalRange q) ≤ R := by
    refine Complex.uniformNormOn_le_of_forall_le hR_nonneg fun z hz ↦ ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hz
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have h2_le_CR : (2 : ℝ) ≤ C * R :=
    h2_le.trans (hpoly.trans (mul_le_mul_of_nonneg_left hunif_le hC_pos.le))
  have hs_pos : 0 < 1 + Real.sqrt (1 - ‖q‖ ^ 2) := by
    linarith [Real.sqrt_nonneg (1 - ‖q‖ ^ 2)]
  rw [div_le_iff₀ hs_pos]
  dsimp only [R] at h2_le_CR
  have hmul := (mul_le_mul_iff_of_pos_right hq0).mpr h2_le_CR
  have hsimp : C * ((1 + Real.sqrt (1 - ‖q‖ ^ 2)) / ‖q‖) * ‖q‖ =
      C * (1 + Real.sqrt (1 - ‖q‖ ^ 2)) := by
    field_simp [hq0.ne']
  linarith

/-- **Universal sharpness lower bound**: for every `0 < ‖q‖ ≤ 1`,
$$\max\left\{1, \frac{2|q|}{1 + \sqrt{1 - |q|^2}}\right\} \le \mathfrak{C}_q.$$ -/
theorem le_universalScaledQSpectralConst.{u} {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ ≤ 1) :
    max 1 (2 * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2))) ≤
      universalScaledQSpectralConst.{u} q := by
  rw [universalScaledQSpectralConst_def]
  have hne : {C : ℝ | IsUniversalScaledQSpectralConst.{u} q C}.Nonempty :=
    ⟨max 1 ((1 + Real.sqrt 2) * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2))),
      isUniversalScaledQSpectralConst_iff.mpr ⟨le_max_left 1 _, fun n _ _ hn A ↦
        scaledQNumericalRange_isCSpectralSet_crouzeixPalencia hn A hq0 hq1⟩⟩
  exact le_csInf hne fun C hC ↦
    le_universalScaledQSpectralConst_of_isUniversalScaledQSpectralConst hq0 hq1 hC

end SharpnessLowerBound

/-! ### 3. Main Theorem: Exact Value of $\mathfrak{C}_q$ -/

section MainTheorem

/-- **Main Theorem** (Theorem 4.1,
`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:717-726`): assuming Crouzeix's
$2$-spectral-set conjecture `Matrix.CrouzeixConjecture`, for every $q \in \mathbb{C}$ with
$0 < |q| \le 1$, the least universal scaled $q$-spectral constant $\mathfrak{C}_q$ equals
$$\mathfrak{C}_q = \max\left\{1, \frac{2|q|}{1 + \sqrt{1 - |q|^2}}\right\}.$$ -/
theorem thm_q_transfer.{u} (hCr : Matrix.CrouzeixConjecture.{u}) {q : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ ≤ 1) :
    universalScaledQSpectralConst.{u} q =
      max 1 (2 * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2))) := by
  refine le_antisymm ?_ (le_universalScaledQSpectralConst.{u} hq0 hq1)
  rw [universalScaledQSpectralConst_def]
  have hmem : max 1 (2 * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2))) ∈
      {C : ℝ | IsUniversalScaledQSpectralConst.{u} q C} :=
    isUniversalScaledQSpectralConst_iff.mpr ⟨le_max_left 1 _, fun n _ _ hn A ↦
      scaledQNumericalRange_isCSpectralSet_of_numericalRange hn (by norm_num)
        (fun B ↦ hCr.isCSpectralSet_numericalRange B) A hq0 hq1⟩
  exact csInf_le ⟨1, fun _ hC ↦ (isUniversalScaledQSpectralConst_iff.mp hC).1⟩ hmem

/-- **Piecewise closed form of $\mathfrak{C}_q$**: under `Matrix.CrouzeixConjecture`,
$\mathfrak{C}_q = 1$ for $0 < |q| \le \frac{4}{5}$, and
$\mathfrak{C}_q = \frac{2|q|}{1 + \sqrt{1 - |q|^2}}$ for $\frac{4}{5} \le |q| \le 1$. -/
theorem thm_q_transfer_piecewise.{u} (hCr : Matrix.CrouzeixConjecture.{u}) {q : ℂ}
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ ≤ 1) :
    universalScaledQSpectralConst.{u} q =
      if ‖q‖ ≤ 4 / 5 then 1 else 2 * ‖q‖ / (1 + Real.sqrt (1 - ‖q‖ ^ 2)) := by
  rw [thm_q_transfer hCr hq0 hq1]
  set r : ℝ := ‖q‖
  have hs_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hs_pos : 0 < 1 + Real.sqrt (1 - r ^ 2) := by linarith [Real.sqrt_nonneg (1 - r ^ 2)]
  split_ifs with hr
  · refine max_eq_left ?_
    rw [div_le_one hs_pos]
    have h45 : 2 * r - 1 ≤ Real.sqrt (1 - r ^ 2) := by
      rcases le_or_gt (2 * r - 1) 0 with hle | hgt
      · exact hle.trans (Real.sqrt_nonneg _)
      · refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) ?_
        rw [Real.sq_sqrt hs_nn]
        nlinarith
    linarith
  · push Not at hr
    refine max_eq_right ?_
    rw [one_le_div hs_pos]
    have h45 : Real.sqrt (1 - r ^ 2) ≤ 2 * r - 1 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
      rw [Real.sq_sqrt hs_nn]
      nlinarith
    linarith

end MainTheorem

end Papers.arxiv_2608_09866

end
