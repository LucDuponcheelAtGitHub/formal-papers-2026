module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2608_04451.Defs

/-!
# Real Fourier Basis, Centering, and Energy Fractions (`arXiv:2608.04451`)

This module develops the recentering operator, the centered unit impulse vector
$q = e_0 - p^{-1}\mathbf{1}$, orthogonality of the real Fourier basis $\{\cos(2\pi\zeta\cdot/p),
\sin(2\pi\zeta\cdot/p)\}$ for $0 < \zeta$ and $2\zeta < p$, the bridge between the real
orthogonal projections $\Pi_\zeta$ and the unitary discrete Fourier transform `ZMod.unitaryDFT`,
exact Fourier energy fractions $F_\zeta = 2 / (p - 1)$ on multiples of $q$, and purity-refutation
helpers for projective limits.

## Main declarations

* `qVec`: centered unit impulse $q = e_0 - p^{-1}\mathbf{1}$ and its norm, inner-product, and
  two-level characterization lemmas.
* `meanWeight_onesVec`, `sum_centerVec`, `centerVec_idem`, `centerVec_eq_zero_iff`: basic linear
  and projection properties of `centerVec`.
* `sum_stdAddCharHom_eq_zero`, `inner_cosVec_sinVec`, `norm_sq_cosVec`, `norm_sq_sinVec`,
  `fourierProj_eq_of_lt`, `norm_sq_fourierProj_eq`, `norm_sq_fourierProj_le`: orthogonality and
  explicit formula for $\Pi_\zeta$.
* `realToComplexVec`, `norm_sq_unitaryDFT_eq_norm_sq_fourierProj`, `unitaryDFT_qVec_zero`,
  `unitaryDFT_qVec_ne_zero`: bridge to `ZMod.unitaryDFT` and flat spectrum of $q$.
* `fourierEnergyFrac_smul`, `fourierEnergyFrac_eq_two_div_sub_one`, `two_div_sub_one_lt_one`,
  `not_exists_isFreqPure_of_fourierEnergyFrac_lt`, `not_exists_isFreqPure_of_tendsto_unit`:
  flat energy fraction $2 / (p - 1)$ and purity-refutation helpers.

## Source correspondence

* `intro.tex` (`\label{intro::renormalization}`, `\label{intro::real Fourier class}`,
  `\label{intro::nonzero real fourier class}`, `\label{intro::combined fraction}`,
  `\label{intro:: purity}`)
* `proof.tex` (`\label{short counterexample}`, subsection "Fourier spectrum of the frozen state")
* `appendix.tex` (`\label{app:qpoint}`, `\label{app:qfraction}`, `\label{app:dead-fraction}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function
open scoped BigOperators InnerProductSpace Topology ZMod

public section

section BasisDefs

/-- Centered unit impulse vector $q = e_0 - p^{-1}\mathbf{1} \in \mathbb{R}^{C_p}$. -/
noncomputable def qVec (p : ℕ) : VecSpace p :=
  eVec p 0 - (p : ℝ)⁻¹ • onesVec p

/-- Complex embedding of a real vector in $\mathbb{R}^{C_p}$ into `EuclideanSpace ℂ (ZMod p)`. -/
noncomputable def realToComplexVec {p : ℕ} (x : VecSpace p) : EuclideanSpace ℂ (ZMod p) :=
  WithLp.toLp 2 fun a : ZMod p ↦ (x a : ℂ)

end BasisDefs

section GeneralLemmas

variable {p : ℕ}

/-- Definitional formula for `qVec`. -/
theorem qVec_def : qVec p = eVec p 0 - (p : ℝ)⁻¹ • onesVec p := by rfl

/-- Coordinatewise evaluation of `qVec`. -/
@[simp, grind =]
theorem qVec_apply (a : ZMod p) : qVec p a = (if a = 0 then 1 else 0) - (p : ℝ)⁻¹ := by
  simp [qVec_def, eVec_apply, onesVec_apply]

/-- Value of `qVec p` at nonzero coordinates `a ≠ 0`. -/
theorem qVec_of_ne_zero {a : ZMod p} (ha : a ≠ 0) : qVec p a = -(p : ℝ)⁻¹ := by
  rw [qVec_apply]
  simp [ha]

/-- Definitional formula for `realToComplexVec`. -/
theorem realToComplexVec_def (x : VecSpace p) :
    realToComplexVec x = WithLp.toLp 2 fun a : ZMod p ↦ (x a : ℂ) := by rfl

/-- Coordinatewise evaluation of `realToComplexVec`. -/
@[simp, grind =]
theorem realToComplexVec_apply (x : VecSpace p) (a : ZMod p) :
    realToComplexVec x a = (x a : ℂ) := by rfl

/-- Equivalence between `if a = 0 then α else β` and `α • eVec p 0 + β • (onesVec p - eVec p 0)`.
-/
theorem twoLevel_eq_ite (α β : ℝ) :
    (WithLp.toLp 2 fun a : ZMod p ↦ if a = 0 then α else β) =
      α • eVec p 0 + β • (onesVec p - eVec p 0) := by
  ext a
  by_cases ha : a = 0 <;> simp [ha, eVec_apply, onesVec_apply]

/-- Strict gap $2 / (p - 1) < 1$ whenever $5 \le p$. -/
theorem two_div_sub_one_lt_one (hp : 5 ≤ p) : 2 / ((p : ℝ) - 1) < 1 := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  rw [div_lt_one (by linarith)]
  linarith

/-- Any positive natural number strictly less than `p` is nonzero in `ZMod p`. -/
theorem natCast_zmod_ne_zero_of_lt {m : ℕ} (hm0 : 0 < m) (hmp : m < p) : (m : ZMod p) ≠ 0 := by
  intro h
  have hval : ((m : ZMod p)).val = (0 : ZMod p).val := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hmp, ZMod.val_zero] at hval
  exact hm0.ne' hval

/-- For `0 < ζ` and `2 * ζ < p`, the doubled frequency `2 * ζ` is nonzero in `ZMod p`. -/
theorem two_mul_natCast_zmod_ne_zero {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ((2 * ζ : ℕ) : ZMod p) ≠ 0 :=
  natCast_zmod_ne_zero_of_lt (by omega) hζp

end GeneralLemmas

section CenteringLemmas

variable {p : ℕ} [NeZero p]

private lemma cast_nat_ne_zero : (p : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (NeZero.ne p)

/-- The mean weight of the all-ones vector $\mathbf{1}$ is `1`. -/
@[simp]
theorem meanWeight_onesVec : meanWeight p (onesVec p) = 1 := by
  rw [meanWeight_def]
  simp [onesVec_apply, ZMod.card, inv_mul_cancel₀ cast_nat_ne_zero]

/-- The mean weight of a standard basis vector $e_a$ is $p^{-1}$. -/
@[simp]
theorem meanWeight_eVec (a : ZMod p) : meanWeight p (eVec p a) = (p : ℝ)⁻¹ := by
  rw [meanWeight_def]
  simp [eVec_apply]

/-- The mean weight of the zero vector is `0`. -/
@[simp]
theorem meanWeight_zero : meanWeight p 0 = 0 := by
  rw [meanWeight_def]
  simp

/-- Additivity of `meanWeight p`. -/
theorem meanWeight_add (x y : VecSpace p) :
    meanWeight p (x + y) = meanWeight p x + meanWeight p y := by
  simp only [meanWeight_def, PiLp.add_apply, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `meanWeight p`. -/
theorem meanWeight_sub (x y : VecSpace p) :
    meanWeight p (x - y) = meanWeight p x - meanWeight p y := by
  simp only [meanWeight_def, PiLp.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Negation equivariance of `meanWeight p`. -/
theorem meanWeight_neg (x : VecSpace p) : meanWeight p (-x) = -meanWeight p x := by
  simp only [meanWeight_def, PiLp.neg_apply, Finset.sum_neg_distrib, mul_neg]

/-- Scalar homogeneity of `meanWeight p`. -/
theorem meanWeight_smul (r : ℝ) (x : VecSpace p) :
    meanWeight p (r • x) = r * meanWeight p x := by
  simp only [meanWeight_def, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The coordinates of any centered vector sum to zero. -/
theorem sum_centerVec (x : VecSpace p) : ∑ a : ZMod p, centerVec p x a = 0 := by
  simp only [centerVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, meanWeight_def]
  rw [← mul_assoc, mul_inv_cancel₀ cast_nat_ne_zero, one_mul, sub_self]

/-- Any centered vector is orthogonal to the all-ones vector $\mathbf{1}$ (left). -/
theorem inner_centerVec_onesVec (x : VecSpace p) : ⟪centerVec p x, onesVec p⟫_ℝ = 0 := by
  rw [inner_onesVec_right, sum_centerVec]

/-- Any centered vector is orthogonal to the all-ones vector $\mathbf{1}$ (right). -/
theorem inner_onesVec_centerVec (x : VecSpace p) : ⟪onesVec p, centerVec p x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_centerVec_onesVec]

/-- The mean weight of any centered vector is zero. -/
@[simp]
theorem meanWeight_centerVec (x : VecSpace p) : meanWeight p (centerVec p x) = 0 := by
  rw [meanWeight_def, sum_centerVec, mul_zero]

/-- Centering is idempotent: $(x_0)_0 = x_0$. -/
@[simp]
theorem centerVec_idem (x : VecSpace p) : centerVec p (centerVec p x) = centerVec p x := by
  rw [centerVec_def, meanWeight_centerVec, zero_smul, sub_zero]

/-- Centering the zero vector yields zero. -/
@[simp]
theorem centerVec_zero : centerVec p 0 = 0 := by
  rw [centerVec_def, meanWeight_zero, zero_smul, sub_zero]

/-- Centering the all-ones vector yields zero. -/
@[simp]
theorem centerVec_onesVec : centerVec p (onesVec p) = 0 := by
  rw [centerVec_def, meanWeight_onesVec, one_smul, sub_self]

/-- Additivity of `centerVec p`. -/
theorem centerVec_add (x y : VecSpace p) :
    centerVec p (x + y) = centerVec p x + centerVec p y := by
  rw [centerVec_def, centerVec_def, centerVec_def, meanWeight_add, add_smul]
  abel

/-- Subtractivity of `centerVec p`. -/
theorem centerVec_sub (x y : VecSpace p) :
    centerVec p (x - y) = centerVec p x - centerVec p y := by
  rw [centerVec_def, centerVec_def, centerVec_def, meanWeight_sub, sub_smul]
  abel

/-- Negation equivariance of `centerVec p`. -/
theorem centerVec_neg (x : VecSpace p) : centerVec p (-x) = -centerVec p x := by
  rw [centerVec_def, centerVec_def, meanWeight_neg, neg_smul]
  abel

/-- Scalar homogeneity of `centerVec p`. -/
theorem centerVec_smul (r : ℝ) (x : VecSpace p) :
    centerVec p (r • x) = r • centerVec p x := by
  rw [centerVec_def, centerVec_def, meanWeight_smul, smul_sub, smul_smul]

/-- A vector has zero centered part if and only if it is a scalar multiple of $\mathbf{1}$. -/
theorem centerVec_eq_zero_iff (x : VecSpace p) :
    centerVec p x = 0 ↔ ∃ c : ℝ, x = c • onesVec p := by
  constructor
  · intro hx
    refine ⟨meanWeight p x, ?_⟩
    rwa [centerVec_def, sub_eq_zero] at hx
  · rintro ⟨c, rfl⟩
    rw [centerVec_smul, centerVec_onesVec, smul_zero]

/-- The squared norm of `centerVec p x` vanishes iff `x` is a multiple of $\mathbf{1}$. -/
theorem norm_sq_centerVec_eq_zero_iff (x : VecSpace p) :
    ‖centerVec p x‖ ^ 2 = 0 ↔ ∃ c : ℝ, x = c • onesVec p := by
  rw [sq_eq_zero_iff, norm_eq_zero, centerVec_eq_zero_iff]

/-- Orthogonal Pythagoras decomposition $x = x_0 + \mu(x)\mathbf{1}$. -/
theorem norm_sq_eq_norm_sq_centerVec_add (x : VecSpace p) :
    ‖x‖ ^ 2 = ‖centerVec p x‖ ^ 2 + (p : ℝ) * meanWeight p x ^ 2 := by
  have hdecomp : x = centerVec p x + meanWeight p x • onesVec p := by
    rw [centerVec_def, sub_add_cancel]
  have hortho : ⟪centerVec p x, meanWeight p x • onesVec p⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_centerVec_onesVec, mul_zero]
  conv_lhs => rw [hdecomp]
  rw [← real_inner_self_eq_norm_sq, real_inner_add_add_self, hortho, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, norm_sq_onesVec]
  ring

/-- Centering does not increase the squared Euclidean norm. -/
theorem norm_sq_centerVec_le (x : VecSpace p) : ‖centerVec p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := norm_sq_eq_norm_sq_centerVec_add x
  have hnonneg : 0 ≤ (p : ℝ) * meanWeight p x ^ 2 := by positivity
  linarith

end CenteringLemmas

section QVecLemmas

variable {p : ℕ} [NeZero p]

/-- Value of `qVec p` at `0 : ZMod p`. -/
theorem qVec_zero : qVec p 0 = ((p : ℝ) - 1) / p := by
  rw [qVec_apply]
  simp [sub_div]

/-- `qVec p` equals the centered standard basis vector `centerVec p (eVec p 0)`. -/
theorem centerVec_eVec_zero : centerVec p (eVec p 0) = qVec p := by
  rw [centerVec_def, meanWeight_eVec, qVec_def]

/-- The mean weight of `qVec p` is `0`. -/
@[simp]
theorem meanWeight_qVec : meanWeight p (qVec p) = 0 := by
  rw [← centerVec_eVec_zero, meanWeight_centerVec]

/-- `qVec p` is fixed by `centerVec p`. -/
@[simp]
theorem centerVec_qVec : centerVec p (qVec p) = qVec p := by
  rw [← centerVec_eVec_zero, centerVec_idem]

/-- The coordinates of `qVec p` sum to zero. -/
theorem sum_qVec : ∑ a : ZMod p, qVec p a = 0 := by
  rw [← centerVec_eVec_zero, sum_centerVec]

/-- `qVec p` is orthogonal to `onesVec p`. -/
theorem inner_qVec_onesVec : ⟪qVec p, onesVec p⟫_ℝ = 0 := by
  rw [← centerVec_eVec_zero, inner_centerVec_onesVec]

/-- Inner product with `qVec p` on the left extracts `x 0 - meanWeight p x`. -/
theorem inner_qVec_left (x : VecSpace p) : ⟪qVec p, x⟫_ℝ = x 0 - meanWeight p x := by
  rw [qVec_def, inner_sub_left, inner_smul_left, inner_eVec_left, inner_onesVec_left,
    meanWeight_def]
  simp

/-- Inner product with `qVec p` on the right extracts `x 0 - meanWeight p x`. -/
theorem inner_qVec_right (x : VecSpace p) : ⟪x, qVec p⟫_ℝ = x 0 - meanWeight p x := by
  rw [real_inner_comm, inner_qVec_left]

/-- Squared Euclidean norm $\|q\|^2 = (p - 1) / p$. -/
theorem norm_sq_qVec : ‖qVec p‖ ^ 2 = ((p : ℝ) - 1) / p := by
  rw [← real_inner_self_eq_norm_sq, inner_qVec_left, meanWeight_qVec, sub_zero, qVec_zero]

/-- Strict positivity of `‖qVec p‖` for `2 ≤ p`. -/
theorem norm_qVec_pos (hp : 2 ≤ p) : 0 < ‖qVec p‖ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hsq : 0 < ‖qVec p‖ ^ 2 := by
    rw [norm_sq_qVec]
    exact div_pos (by linarith) (by linarith)
  exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by
    rw [← h, zero_pow two_ne_zero] at hsq
    exact lt_irrefl 0 hsq)

/-- Nonvanishing of `qVec p` for `2 ≤ p`. -/
theorem qVec_ne_zero (hp : 2 ≤ p) : qVec p ≠ 0 :=
  norm_pos_iff.mp (norm_qVec_pos hp)

/-- Any two-level vector $\alpha e_0 + \beta (\mathbf{1} - e_0)$ centers to
$(\alpha - \beta) q$. -/
theorem centerVec_twoLevel (α β : ℝ) :
    centerVec p (α • eVec p 0 + β • (onesVec p - eVec p 0)) = (α - β) • qVec p := by
  have hrew : α • eVec p 0 + β • (onesVec p - eVec p 0) =
      (α - β) • eVec p 0 + β • onesVec p := by
    rw [smul_sub, sub_smul]
    abel
  rw [hrew, centerVec_add, centerVec_smul, centerVec_smul, centerVec_onesVec, smul_zero,
    add_zero, centerVec_eVec_zero]

/-- Centering of a piecewise two-level vector `fun a ↦ if a = 0 then α else β` equals
`(α - β) • qVec p`. -/
theorem centerVec_ite_zero (α β : ℝ) :
    centerVec p (WithLp.toLp 2 fun a : ZMod p ↦ if a = 0 then α else β) =
      (α - β) • qVec p := by
  rw [twoLevel_eq_ite, centerVec_twoLevel]

end QVecLemmas

section FourierOrthogonality

variable {p : ℕ} [NeZero p]

private lemma sum_exp_nat_mul_eq_zero {m : ℕ} (hm : (m : ZMod p) ≠ 0) :
    ∑ a : ZMod p,
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℝ) * (a.val : ℝ)) / p) = 0 := by
  have hchar : ZMod.stdAddCharHom (L := p) (m : ZMod p) ≠ 0 := by
    intro h0
    apply hm
    apply ZMod.stdAddCharHom_injective (L := p)
    rw [h0, ZMod.stdAddCharHom_zero]
  have hsum : ∑ a : ZMod p, ZMod.stdAddCharHom (L := p) (m : ZMod p) a = 0 := by
    rw [AddChar.sum_eq_ite]
    simp [hchar]
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcast : a * (m : ZMod p) = (((m : ℤ) * (a.val : ℤ) : ℤ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_comm]
  rw [ZMod.stdAddCharHom_apply, hcast, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- Vanishing of the character sum $\sum_{a \in C_p} \exp(2\pi i k a / p) = 0$ for nonzero
$k \in C_p$. -/
theorem sum_stdAddCharHom_eq_zero {k : ZMod p} (hk : k ≠ 0) :
    ∑ a : ZMod p,
      Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (a.val : ℝ)) / p) = 0 := by
  apply sum_exp_nat_mul_eq_zero
  simpa [ZMod.natCast_zmod_val] using hk

private lemma sum_cos_nat_mul_eq_zero {m : ℕ} (hm : (m : ZMod p) ≠ 0) :
    ∑ a : ZMod p, Real.cos (2 * Real.pi * (m : ℝ) * (a.val : ℝ) / p) = 0 := by
  have h := congrArg Complex.re (sum_exp_nat_mul_eq_zero hm)
  rw [Complex.re_sum, Complex.zero_re] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmul : (2 : ℂ) * Real.pi * Complex.I * ((m : ℝ) * (a.val : ℝ)) / p =
      ((2 * Real.pi * (m : ℝ) * (a.val : ℝ) / p : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hmul, Complex.exp_ofReal_mul_I_re]

private lemma sum_sin_nat_mul_eq_zero {m : ℕ} (hm : (m : ZMod p) ≠ 0) :
    ∑ a : ZMod p, Real.sin (2 * Real.pi * (m : ℝ) * (a.val : ℝ) / p) = 0 := by
  have h := congrArg Complex.im (sum_exp_nat_mul_eq_zero hm)
  rw [Complex.im_sum, Complex.zero_im] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmul : (2 : ℂ) * Real.pi * Complex.I * ((m : ℝ) * (a.val : ℝ)) / p =
      ((2 * Real.pi * (m : ℝ) * (a.val : ℝ) / p : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hmul, Complex.exp_ofReal_mul_I_im]

/-- Sum of `cosVec p ζ` vanishes for $0 < \zeta$ and $2\zeta < p$. -/
theorem sum_cosVec_eq_zero {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ∑ a : ZMod p, cosVec p ζ a = 0 := by
  simp only [cosVec_apply]
  exact sum_cos_nat_mul_eq_zero (natCast_zmod_ne_zero_of_lt hζ0 (by omega))

/-- Sum of `sinVec p ζ` vanishes for $0 < \zeta$ and $2\zeta < p$. -/
theorem sum_sinVec_eq_zero {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ∑ a : ZMod p, sinVec p ζ a = 0 := by
  simp only [sinVec_apply]
  exact sum_sin_nat_mul_eq_zero (natCast_zmod_ne_zero_of_lt hζ0 (by omega))

/-- `cosVec p ζ` is orthogonal to `onesVec p` for $0 < \zeta$ and $2\zeta < p$. -/
theorem inner_cosVec_onesVec {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ⟪cosVec p ζ, onesVec p⟫_ℝ = 0 := by
  rw [inner_onesVec_right, sum_cosVec_eq_zero hζ0 hζp]

/-- `sinVec p ζ` is orthogonal to `onesVec p` for $0 < \zeta$ and $2\zeta < p$. -/
theorem inner_sinVec_onesVec {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ⟪sinVec p ζ, onesVec p⟫_ℝ = 0 := by
  rw [inner_onesVec_right, sum_sinVec_eq_zero hζ0 hζp]

/-- Orthogonality $\langle \cos(2\pi\zeta\cdot/p), \sin(2\pi\zeta\cdot/p) \rangle = 0$ for
$0 < \zeta$ and $2\zeta < p$. -/
theorem inner_cosVec_sinVec {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ⟪cosVec p ζ, sinVec p ζ⟫_ℝ = 0 := by
  have hsum : ∑ a : ZMod p,
      Real.sin (2 * Real.pi * ((2 * ζ : ℕ) : ℝ) * (a.val : ℝ) / p) = 0 :=
    sum_sin_nat_mul_eq_zero (two_mul_natCast_zmod_ne_zero hζ0 hζp)
  have hinner :
      2 * ⟪cosVec p ζ, sinVec p ζ⟫_ℝ =
        ∑ a : ZMod p, Real.sin (2 * Real.pi * ((2 * ζ : ℕ) : ℝ) * (a.val : ℝ) / p) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, cosVec_apply, sinVec_apply]
    have harg : 2 * Real.pi * ((2 * ζ : ℕ) : ℝ) * (a.val : ℝ) / p =
        2 * (2 * Real.pi * (ζ : ℝ) * (a.val : ℝ) / p) := by
      push_cast
      ring
    rw [harg, Real.sin_two_mul]
    ring
  linarith

/-- Squared norm $\|\cos(2\pi\zeta\cdot/p)\|^2 = p / 2$ for $0 < \zeta$ and $2\zeta < p$. -/
theorem norm_sq_cosVec {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ‖cosVec p ζ‖ ^ 2 = (p : ℝ) / 2 := by
  have hsum : ∑ a : ZMod p,
      Real.cos (2 * Real.pi * ((2 * ζ : ℕ) : ℝ) * (a.val : ℝ) / p) = 0 :=
    sum_cos_nat_mul_eq_zero (two_mul_natCast_zmod_ne_zero hζ0 hζp)
  have hdiff : ‖cosVec p ζ‖ ^ 2 - ‖sinVec p ζ‖ ^ 2 = 0 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, cosVec_apply, sinVec_apply]
    have harg : 2 * Real.pi * ((2 * ζ : ℕ) : ℝ) * (a.val : ℝ) / p =
        2 * (2 * Real.pi * (ζ : ℝ) * (a.val : ℝ) / p) := by
      push_cast
      ring
    rw [harg, Real.cos_two_mul']
  have hadd : ‖cosVec p ζ‖ ^ 2 + ‖sinVec p ζ‖ ^ 2 = p := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    simp [cosVec_apply, sinVec_apply, Real.cos_sq_add_sin_sq, ZMod.card]
  linarith

/-- Squared norm $\|\sin(2\pi\zeta\cdot/p)\|^2 = p / 2$ for $0 < \zeta$ and $2\zeta < p$. -/
theorem norm_sq_sinVec {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ‖sinVec p ζ‖ ^ 2 = (p : ℝ) / 2 := by
  have hadd : ‖cosVec p ζ‖ ^ 2 + ‖sinVec p ζ‖ ^ 2 = p := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    simp [cosVec_apply, sinVec_apply, Real.cos_sq_add_sin_sq, ZMod.card]
  rw [norm_sq_cosVec hζ0 hζp] at hadd
  linarith

/-- Explicit orthogonal projection formula onto the real Fourier plane $E_\zeta$ for
$0 < \zeta$ and $2\zeta < p$. -/
theorem fourierProj_eq_of_lt {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) (x : VecSpace p) :
    fourierProj p ζ x =
      (2 / (p : ℝ)) • (⟪cosVec p ζ, x⟫_ℝ • cosVec p ζ + ⟪sinVec p ζ, x⟫_ℝ • sinVec p ζ) := by
  rw [fourierProj_def]
  set v : VecSpace p :=
    (2 / (p : ℝ)) • (⟪cosVec p ζ, x⟫_ℝ • cosVec p ζ + ⟪sinVec p ζ, x⟫_ℝ • sinVec p ζ)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [fourierPlane_def]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_))
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro w hw
    rw [fourierPlane_def, Submodule.mem_span_pair] at hw
    rcases hw with ⟨r, s, rfl⟩
    have hvcos : ⟪x - v, cosVec p ζ⟫_ℝ = 0 := by
      have h1 : ⟪v, cosVec p ζ⟫_ℝ = ⟪x, cosVec p ζ⟫_ℝ := by
        have hp0 : (p : ℝ) ≠ 0 := cast_nat_ne_zero
        have hcs : ⟪sinVec p ζ, cosVec p ζ⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact inner_cosVec_sinVec hζ0 hζp
        simp only [v, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
          norm_sq_cosVec hζ0 hζp]
        rw [hcs, mul_zero, add_zero, real_inner_comm x (cosVec p ζ)]
        field_simp
      rw [inner_sub_left, h1, sub_self]
    have hvsin : ⟪x - v, sinVec p ζ⟫_ℝ = 0 := by
      have h1 : ⟪v, sinVec p ζ⟫_ℝ = ⟪x, sinVec p ζ⟫_ℝ := by
        have hp0 : (p : ℝ) ≠ 0 := cast_nat_ne_zero
        simp only [v, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq,
          norm_sq_sinVec hζ0 hζp]
        rw [inner_cosVec_sinVec hζ0 hζp, mul_zero, zero_add, real_inner_comm x (sinVec p ζ)]
        field_simp
      rw [inner_sub_left, h1, sub_self]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hvcos, hvsin, mul_zero, mul_zero,
      add_zero]

/-- Explicit squared norm of the projection onto $E_\zeta$ for $0 < \zeta$ and $2\zeta < p$. -/
theorem norm_sq_fourierProj_eq {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) (x : VecSpace p) :
    ‖fourierProj p ζ x‖ ^ 2 = (2 / (p : ℝ)) * (⟪cosVec p ζ, x⟫_ℝ ^ 2 + ⟪sinVec p ζ, x⟫_ℝ ^ 2) := by
  rw [fourierProj_eq_of_lt hζ0 hζp x, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hortho : ⟪⟪cosVec p ζ, x⟫_ℝ • cosVec p ζ, ⟪sinVec p ζ, x⟫_ℝ • sinVec p ζ⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_cosVec_sinVec hζ0 hζp, mul_zero, mul_zero]
  have hsum :
      ‖⟪cosVec p ζ, x⟫_ℝ • cosVec p ζ + ⟪sinVec p ζ, x⟫_ℝ • sinVec p ζ‖ ^ 2 =
        ‖⟪cosVec p ζ, x⟫_ℝ • cosVec p ζ‖ ^ 2 + ‖⟪sinVec p ζ, x⟫_ℝ • sinVec p ζ‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho
  rw [hsum, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, norm_sq_cosVec hζ0 hζp, norm_sq_sinVec hζ0 hζp]
  field_simp [cast_nat_ne_zero]

/-- Additivity of `fourierProj p ζ`. -/
theorem fourierProj_add (ζ : ℕ) (x y : VecSpace p) :
    fourierProj p ζ (x + y) = fourierProj p ζ x + fourierProj p ζ y := by
  simp only [fourierProj_def, map_add]

/-- Subtractivity of `fourierProj p ζ`. -/
theorem fourierProj_sub (ζ : ℕ) (x y : VecSpace p) :
    fourierProj p ζ (x - y) = fourierProj p ζ x - fourierProj p ζ y := by
  simp only [fourierProj_def, map_sub]

/-- Scalar homogeneity of `fourierProj p ζ`. -/
theorem fourierProj_smul (ζ : ℕ) (r : ℝ) (x : VecSpace p) :
    fourierProj p ζ (r • x) = r • fourierProj p ζ x := by
  simp only [fourierProj_def, map_smul]

/-- For $0 < \zeta$ and $2\zeta < p$, $\Pi_\zeta(x_0) = \Pi_\zeta(x)$. -/
theorem fourierProj_centerVec_eq {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) (x : VecSpace p) :
    fourierProj p ζ (centerVec p x) = fourierProj p ζ x := by
  have hcos : ⟪cosVec p ζ, centerVec p x⟫_ℝ = ⟪cosVec p ζ, x⟫_ℝ := by
    rw [centerVec_def, inner_sub_right, inner_smul_right, inner_cosVec_onesVec hζ0 hζp, mul_zero,
      sub_zero]
  have hsin : ⟪sinVec p ζ, centerVec p x⟫_ℝ = ⟪sinVec p ζ, x⟫_ℝ := by
    rw [centerVec_def, inner_sub_right, inner_smul_right, inner_sinVec_onesVec hζ0 hζp, mul_zero,
      sub_zero]
  rw [fourierProj_eq_of_lt hζ0 hζp, fourierProj_eq_of_lt hζ0 hζp, hcos, hsin]

/-- Orthogonal projection `fourierProj p ζ` does not increase the squared norm. -/
theorem norm_sq_fourierProj_le (ζ : ℕ) (x : VecSpace p) :
    ‖fourierProj p ζ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [fourierProj_def]
  exact pow_le_pow_left₀ (norm_nonneg _) ((fourierPlane p ζ).norm_starProjection_apply_le x) 2

end FourierOrthogonality

section UnitaryDFTBridge

variable {p : ℕ} [NeZero p]

/-- Exact energy relation $2 \|\hat{x}(\zeta)\|^2 = \|\Pi_\zeta x\|^2$ linking the unitary DFT
`ZMod.unitaryDFT` to the real Fourier projection `fourierProj`. -/
theorem norm_sq_unitaryDFT_eq_norm_sq_fourierProj {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p)
    (x : VecSpace p) :
    2 * ‖ZMod.unitaryDFT p (realToComplexVec x) (ζ : ZMod p)‖ ^ 2 = ‖fourierProj p ζ x‖ ^ 2 := by
  have hdft :
      ZMod.dft (WithLp.ofLp (realToComplexVec x)) (ζ : ZMod p) =
        ((⟪cosVec p ζ, x⟫_ℝ : ℝ) : ℂ) - Complex.I * ((⟪sinVec p ζ, x⟫_ℝ : ℝ) : ℂ) := by
    rw [ZMod.dft_apply]
    have hsum :
        ∑ a : ZMod p,
            ZMod.stdAddChar (-(a * (ζ : ZMod p))) • realToComplexVec x a =
          ∑ a : ZMod p,
            (((cosVec p ζ a * x a : ℝ) : ℂ) - Complex.I * ((sinVec p ζ a * x a : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hcast : -(a * (ζ : ZMod p)) = ((-((ζ : ℤ) * (a.val : ℤ)) : ℤ) : ZMod p) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      rw [smul_eq_mul, realToComplexVec_apply, hcast, ZMod.stdAddChar_coe]
      have harg : (2 : ℂ) * Real.pi * Complex.I * ((-((ζ : ℤ) * (a.val : ℤ)) : ℤ) : ℂ) / p =
          ((-(2 * Real.pi * (ζ : ℝ) * (a.val : ℝ) / p) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      simp only [cosVec_apply, sinVec_apply]
      push_cast
      ring
    have hcos :
        ((⟪cosVec p ζ, x⟫_ℝ : ℝ) : ℂ) = ∑ a : ZMod p, ((cosVec p ζ a * x a : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
        Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hsin :
        ((⟪sinVec p ζ, x⟫_ℝ : ℝ) : ℂ) = ∑ a : ZMod p, ((sinVec p ζ a * x a : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
        Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    change ∑ a : ZMod p, ZMod.stdAddChar (-(a * (ζ : ZMod p))) • realToComplexVec x a = _
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, hcos, hsin]
  rw [ZMod.unitaryDFT_apply, hdft, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg p), inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg p), ← Complex.normSq_eq_norm_sq]
  have hnormSq :
      Complex.normSq (((⟪cosVec p ζ, x⟫_ℝ : ℝ) : ℂ) - Complex.I * ((⟪sinVec p ζ, x⟫_ℝ : ℝ) : ℂ)) =
        ⟪cosVec p ζ, x⟫_ℝ ^ 2 + ⟪sinVec p ζ, x⟫_ℝ ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, one_mul,
      zero_sub]
    ring
  rw [hnormSq, norm_sq_fourierProj_eq hζ0 hζp x]
  ring

/-- The unitary DFT of `qVec p` vanishes at the zero frequency `0 : ZMod p`. -/
theorem unitaryDFT_qVec_zero :
    ZMod.unitaryDFT p (realToComplexVec (qVec p)) 0 = 0 := by
  rw [ZMod.unitaryDFT_apply]
  have h0 : ZMod.dft (WithLp.ofLp (realToComplexVec (qVec p))) 0 = 0 := by
    rw [ZMod.dft_apply_zero]
    have hsum : ∑ j : ZMod p, WithLp.ofLp (realToComplexVec (qVec p)) j =
        ((∑ j : ZMod p, qVec p j : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rfl
    rw [hsum, sum_qVec, Complex.ofReal_zero]
  rw [h0, mul_zero]

/-- At every nonzero frequency `k : ZMod p`, the unitary DFT of `qVec p` equals $p^{-1/2}$. -/
theorem unitaryDFT_qVec_ne_zero {k : ZMod p} (hk : k ≠ 0) :
    ZMod.unitaryDFT p (realToComplexVec (qVec p)) k = (Real.sqrt p : ℂ)⁻¹ := by
  rw [ZMod.unitaryDFT_apply]
  have h1 : ZMod.dft (WithLp.ofLp (realToComplexVec (qVec p))) k = 1 := by
    rw [ZMod.dft_apply]
    have hsplit :
        ∑ j : ZMod p, ZMod.stdAddChar (-(j * k)) • WithLp.ofLp (realToComplexVec (qVec p)) j =
          (∑ j : ZMod p, ZMod.stdAddChar (-(j * k)) * (if j = 0 then (1 : ℂ) else 0)) -
            ((p : ℝ)⁻¹ : ℂ) * ∑ j : ZMod p, ZMod.stdAddChar (-(j * k)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ZMod.stdAddChar (-(j * k)) * (qVec p j : ℂ) = _
      rw [qVec_apply]
      split_ifs <;> simp <;> ring
    have hfirst :
        ∑ j : ZMod p, ZMod.stdAddChar (-(j * k)) * (if j = 0 then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ (0 : ZMod p)) h
    have hsecond : ∑ j : ZMod p, ZMod.stdAddChar (-(j * k)) = 0 := by
      have hneg : (-k : ZMod p) ≠ 0 := neg_ne_zero.mpr hk
      have hchar : ZMod.stdAddCharHom (L := p) (-k) ≠ 0 := by
        intro h0
        apply hneg
        apply ZMod.stdAddCharHom_injective (L := p)
        rw [h0, ZMod.stdAddCharHom_zero]
      have hsum : ∑ j : ZMod p, ZMod.stdAddCharHom (L := p) (-k) j = 0 := by
        rw [AddChar.sum_eq_ite]
        simp [hchar]
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ZMod.stdAddCharHom_apply, mul_neg]
    rw [hsplit, hfirst, hsecond, mul_zero, sub_zero]
  rw [h1, mul_one]

end UnitaryDFTBridge

section EnergyFractions

variable {p : ℕ} [NeZero p]

/-- Inner product $\langle \cos(2\pi\zeta\cdot/p), q \rangle = 1$ for $0 < \zeta$ and
$2\zeta < p$. -/
theorem inner_cosVec_qVec {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ⟪cosVec p ζ, qVec p⟫_ℝ = 1 := by
  rw [inner_qVec_right, cosVec_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
    Real.cos_zero, meanWeight_def, sum_cosVec_eq_zero hζ0 hζp, mul_zero, sub_zero]

/-- Inner product $\langle \sin(2\pi\zeta\cdot/p), q \rangle = 0$ for $0 < \zeta$ and
$2\zeta < p$. -/
theorem inner_sinVec_qVec {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ⟪sinVec p ζ, qVec p⟫_ℝ = 0 := by
  rw [inner_qVec_right, sinVec_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
    Real.sin_zero, meanWeight_def, sum_sinVec_eq_zero hζ0 hζp, mul_zero, sub_zero]

/-- Explicit Fourier projection of `qVec p` onto $E_\zeta$ for $0 < \zeta$ and $2\zeta < p$. -/
theorem fourierProj_qVec {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    fourierProj p ζ (qVec p) = (2 / (p : ℝ)) • cosVec p ζ := by
  rw [fourierProj_eq_of_lt hζ0 hζp, inner_cosVec_qVec hζ0 hζp, inner_sinVec_qVec hζ0 hζp,
    one_smul, zero_smul, add_zero]

/-- Squared norm of the Fourier projection of $q$ onto $E_\zeta$ equals $2 / p$. -/
theorem norm_sq_fourierProj_qVec {ζ : ℕ} (hζ0 : 0 < ζ) (hζp : 2 * ζ < p) :
    ‖fourierProj p ζ (qVec p)‖ ^ 2 = 2 / (p : ℝ) := by
  rw [norm_sq_fourierProj_eq hζ0 hζp, inner_cosVec_qVec hζ0 hζp, inner_sinVec_qVec hζ0 hζp]
  ring

/-- Centered norm squared of `0 : ParamSpace p` vanishes. -/
@[simp]
theorem centeredNormSq_zero : centeredNormSq p 0 = 0 := by
  simp [centeredNormSq_def]

/-- Scaling law for `centeredNormSq`. -/
theorem centeredNormSq_smul (c : ℝ) (θ : ParamSpace p) :
    centeredNormSq p (c • θ) = c ^ 2 * centeredNormSq p θ := by
  simp only [centeredNormSq_def, map_smul, centerVec_smul, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

/-- `centeredNormSq p θ = 0` iff all three blocks have zero centered part. -/
theorem centeredNormSq_eq_zero_iff (θ : ParamSpace p) :
    centeredNormSq p θ = 0 ↔
      centerVec p (uPart p θ) = 0 ∧ centerVec p (vPart p θ) = 0 ∧
        centerVec p (wPart p θ) = 0 := by
  rw [centeredNormSq_def]
  have hu : 0 ≤ ‖centerVec p (uPart p θ)‖ ^ 2 := sq_nonneg _
  have hv : 0 ≤ ‖centerVec p (vPart p θ)‖ ^ 2 := sq_nonneg _
  have hw : 0 ≤ ‖centerVec p (wPart p θ)‖ ^ 2 := sq_nonneg _
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rw [← norm_eq_zero, ← sq_eq_zero_iff] <;> linarith
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]

/-- Any parameter with positive centered norm is nonzero. -/
theorem ne_zero_of_centeredNormSq_pos {θ : ParamSpace p} (hpos : 0 < centeredNormSq p θ) :
    θ ≠ 0 := by
  intro h0
  rw [h0, centeredNormSq_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Nonnegativity of `fourierEnergyFrac`. -/
theorem fourierEnergyFrac_nonneg (ζ : ℕ) (θ : ParamSpace p) :
    0 ≤ fourierEnergyFrac p ζ θ := by
  rw [fourierEnergyFrac_def]
  exact div_nonneg (by positivity) (centeredNormSq_nonneg θ)

/-- Upper bound `fourierEnergyFrac p ζ θ ≤ 1`. -/
theorem fourierEnergyFrac_le_one (ζ : ℕ) (θ : ParamSpace p) :
    fourierEnergyFrac p ζ θ ≤ 1 := by
  rw [fourierEnergyFrac_def]
  rcases eq_or_lt_of_le (centeredNormSq_nonneg θ) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos, centeredNormSq_def]
    exact add_le_add (add_le_add (norm_sq_fourierProj_le ζ _) (norm_sq_fourierProj_le ζ _))
      (norm_sq_fourierProj_le ζ _)

/-- Nonzero scalar scaling leaves `fourierEnergyFrac` invariant. -/
theorem fourierEnergyFrac_smul {c : ℝ} (hc : c ≠ 0) (ζ : ℕ) (θ : ParamSpace p) :
    fourierEnergyFrac p ζ (c • θ) = fourierEnergyFrac p ζ θ := by
  rw [fourierEnergyFrac_def, fourierEnergyFrac_def, centeredNormSq_smul]
  simp only [map_smul, centerVec_smul, fourierProj_smul, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  have hnum :
      c ^ 2 * ‖fourierProj p ζ (centerVec p (uPart p θ))‖ ^ 2 +
          c ^ 2 * ‖fourierProj p ζ (centerVec p (vPart p θ))‖ ^ 2 +
          c ^ 2 * ‖fourierProj p ζ (centerVec p (wPart p θ))‖ ^ 2 =
        c ^ 2 *
          (‖fourierProj p ζ (centerVec p (uPart p θ))‖ ^ 2 +
            ‖fourierProj p ζ (centerVec p (vPart p θ))‖ ^ 2 +
            ‖fourierProj p ζ (centerVec p (wPart p θ))‖ ^ 2) := by
    ring
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Explicit `centeredNormSq` when all three centered blocks are scalar multiples of `qVec p`. -/
theorem centeredNormSq_eq_of_qVec_smul {θ : ParamSpace p} {α β γ : ℝ}
    (hu : centerVec p (uPart p θ) = α • qVec p)
    (hv : centerVec p (vPart p θ) = β • qVec p)
    (hw : centerVec p (wPart p θ) = γ • qVec p) :
    centeredNormSq p θ = (α ^ 2 + β ^ 2 + γ ^ 2) * (((p : ℝ) - 1) / p) := by
  rw [centeredNormSq_def, hu, hv, hw, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, norm_sq_qVec]
  ring

/-- Positivity of `centeredNormSq` when `(u₀, v₀, w₀) = (α • q, β • q, γ • q)` has a nonzero
coefficient and `2 ≤ p`. -/
theorem centeredNormSq_pos_of_qVec_smul {θ : ParamSpace p} {α β γ : ℝ} (hp : 2 ≤ p)
    (hu : centerVec p (uPart p θ) = α • qVec p)
    (hv : centerVec p (vPart p θ) = β • qVec p)
    (hw : centerVec p (wPart p θ) = γ • qVec p)
    (hcoeff : α ^ 2 + β ^ 2 + γ ^ 2 ≠ 0) :
    0 < centeredNormSq p θ := by
  rw [centeredNormSq_eq_of_qVec_smul hu hv hw]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 < ((p : ℝ) - 1) / p := div_pos (by linarith) (by linarith)
  have hc : 0 < α ^ 2 + β ^ 2 + γ ^ 2 :=
    lt_of_le_of_ne (by positivity) hcoeff.symm
  exact mul_pos hc hq

/-- Whenever `(u₀, v₀, w₀) = (α • q, β • q, γ • q)` with `α² + β² + γ² ≠ 0`, `2 ≤ p`,
`0 < ζ`, and `2 * ζ < p`, the combined Fourier energy fraction equals `2 / (p - 1)`. -/
theorem fourierEnergyFrac_eq_two_div_sub_one_of_lt {ζ : ℕ} {θ : ParamSpace p} {α β γ : ℝ}
    (hp : 2 ≤ p) (hζ0 : 0 < ζ) (hζp : 2 * ζ < p)
    (hu : centerVec p (uPart p θ) = α • qVec p)
    (hv : centerVec p (vPart p θ) = β • qVec p)
    (hw : centerVec p (wPart p θ) = γ • qVec p)
    (hcoeff : α ^ 2 + β ^ 2 + γ ^ 2 ≠ 0) :
    fourierEnergyFrac p ζ θ = 2 / ((p : ℝ) - 1) := by
  rw [fourierEnergyFrac_def, centeredNormSq_eq_of_qVec_smul hu hv hw, hu, hv, hw, fourierProj_smul,
    fourierProj_smul, fourierProj_smul, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow,
    mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs,
    norm_sq_fourierProj_qVec hζ0 hζp]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [cast_nat_ne_zero, hcoeff, hpm1]

/-- Whenever `(u₀, v₀, w₀) = (α • q, β • q, γ • q)` with `α² + β² + γ² ≠ 0`, `5 ≤ p`, and
`1 ≤ ζ ≤ (p - 1) / 2`, the combined Fourier energy fraction equals `2 / (p - 1)`. -/
theorem fourierEnergyFrac_eq_two_div_sub_one {ζ : ℕ} {θ : ParamSpace p} {α β γ : ℝ}
    (hp : 5 ≤ p) (hζ1 : 1 ≤ ζ) (hζp : ζ ≤ (p - 1) / 2)
    (hu : centerVec p (uPart p θ) = α • qVec p)
    (hv : centerVec p (vPart p θ) = β • qVec p)
    (hw : centerVec p (wPart p θ) = γ • qVec p)
    (hcoeff : α ^ 2 + β ^ 2 + γ ^ 2 ≠ 0) :
    fourierEnergyFrac p ζ θ = 2 / ((p : ℝ) - 1) :=
  fourierEnergyFrac_eq_two_div_sub_one_of_lt (by omega) (by omega) (by omega) hu hv hw hcoeff

/-- If every nonzero frequency class captures strictly less than `1` of the centered energy,
then `θ` is not pure in any class `1 ≤ ζ ≤ (p - 1) / 2`. -/
theorem not_exists_isFreqPure_of_fourierEnergyFrac_lt {θ : ParamSpace p}
    (hbound : ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ θ < 1) :
    ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θ := by
  rintro ⟨ζ, hζ1, hζp, hpure⟩
  have hlt := hbound ζ hζ1 hζp
  set δ : ℝ := (1 - fourierEnergyFrac p ζ θ) / 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) two_pos
  have hle : 1 - δ ≤ fourierEnergyFrac p ζ θ := (isFreqPure_iff.mp (hpure δ hδ)).2
  dsimp [δ] at hle
  linarith

/-- If every nonzero frequency class captures strictly less than `1 - δ₀` (`0 < δ₀`),
then `θ` is not pure in any class `1 ≤ ζ ≤ (p - 1) / 2`. -/
theorem not_exists_isFreqPure_of_fourierEnergyFrac_lt_sub {δ₀ : ℝ} {θ : ParamSpace p}
    (hδ₀ : 0 < δ₀)
    (hbound : ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ θ < 1 - δ₀) :
    ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θ := by
  refine not_exists_isFreqPure_of_fourierEnergyFrac_lt fun ζ hζ1 hζp ↦ ?_
  linarith [hbound ζ hζ1 hζp]

/-- If every nonzero frequency class captures at most `1 - δ₀` (`0 < δ₀`),
then `θ` is not pure in any class `1 ≤ ζ ≤ (p - 1) / 2`. -/
theorem not_exists_isFreqPure_of_fourierEnergyFrac_le_sub {δ₀ : ℝ} {θ : ParamSpace p}
    (hδ₀ : 0 < δ₀)
    (hbound : ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ θ ≤ 1 - δ₀) :
    ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θ := by
  refine not_exists_isFreqPure_of_fourierEnergyFrac_lt fun ζ hζ1 hζp ↦ ?_
  linarith [hbound ζ hζ1 hζp]

/-- A parameter triple whose centered blocks are multiples of `qVec p` with `5 ≤ p` and
`α² + β² + γ² ≠ 0` is not pure in any frequency class. -/
theorem not_exists_isFreqPure_of_qVec_smul {θ : ParamSpace p} {α β γ : ℝ} (hp : 5 ≤ p)
    (hu : centerVec p (uPart p θ) = α • qVec p)
    (hv : centerVec p (vPart p θ) = β • qVec p)
    (hw : centerVec p (wPart p θ) = γ • qVec p)
    (hcoeff : α ^ 2 + β ^ 2 + γ ^ 2 ≠ 0) :
    ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θ :=
  not_exists_isFreqPure_of_fourierEnergyFrac_lt fun _ hζ1 hζp ↦
    (fourierEnergyFrac_eq_two_div_sub_one hp hζ1 hζp hu hv hw hcoeff).symm ▸
      two_div_sub_one_lt_one hp

/-- Open-neighborhood stability of positive centered norm and uniform sub-unity energy
fractions across all nonzero frequency classes `1 ≤ ζ ≤ (p - 1) / 2`. -/
theorem eventually_centeredNormSq_pos_and_fourierEnergyFrac_lt {θ₀ : ParamSpace p} {M : ℝ}
    (hpos : 0 < centeredNormSq p θ₀)
    (hbound : ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ θ₀ < M) :
    ∀ᶠ θ in 𝓝 θ₀, 0 < centeredNormSq p θ ∧
      ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 → fourierEnergyFrac p ζ θ < M := by
  have h1 : ∀ᶠ θ in 𝓝 θ₀, 0 < centeredNormSq p θ :=
    continuousAt_const.eventually_lt continuous_centeredNormSq.continuousAt hpos
  have h2 : ∀ ζ ∈ Finset.Icc 1 ((p - 1) / 2),
      ∀ᶠ θ in 𝓝 θ₀, fourierEnergyFrac p ζ θ < M := fun ζ hζ ↦ by
    rw [Finset.mem_Icc] at hζ
    exact (continuousAt_fourierEnergyFrac ζ hpos).eventually_lt continuousAt_const
      (hbound ζ hζ.1 hζ.2)
  rw [← Filter.eventually_all_finset] at h2
  filter_upwards [h1, h2] with θ hθ1 hθ2
  exact ⟨hθ1, fun ζ hζ1 hζp ↦ hθ2 ζ (Finset.mem_Icc.mpr ⟨hζ1, hζp⟩)⟩

/-- Along a normalized convergent trajectory `‖x t‖⁻¹ • x t → θhat` with `0 < centeredNormSq p
θhat`, the unnormalized Fourier energy fractions converge to `fourierEnergyFrac p ζ θhat`. -/
theorem tendsto_fourierEnergyFrac_of_tendsto_unit {x : ℝ → ParamSpace p} {θhat : ParamSpace p}
    (htend : Tendsto (fun t : ℝ ↦ ‖x t‖⁻¹ • x t) atTop (𝓝 θhat))
    (hpos : 0 < centeredNormSq p θhat) (ζ : ℕ) :
    Tendsto (fun t : ℝ ↦ fourierEnergyFrac p ζ (x t)) atTop
      (𝓝 (fourierEnergyFrac p ζ θhat)) := by
  have hne0 : θhat ≠ 0 := ne_zero_of_centeredNormSq_pos hpos
  have hev_unit_ne0 : ∀ᶠ t in atTop, ‖x t‖⁻¹ • x t ≠ 0 :=
    htend.eventually_ne hne0
  have hev_norm_ne0 : ∀ᶠ t in atTop, ‖x t‖ ≠ 0 := by
    filter_upwards [hev_unit_ne0] with t ht hnorm
    apply ht
    rw [hnorm, inv_zero, zero_smul]
  have hlim : Tendsto (fun t : ℝ ↦ fourierEnergyFrac p ζ (‖x t‖⁻¹ • x t)) atTop
      (𝓝 (fourierEnergyFrac p ζ θhat)) :=
    (continuousAt_fourierEnergyFrac ζ hpos).tendsto.comp htend
  refine hlim.congr' ?_
  filter_upwards [hev_norm_ne0] with t ht
  exact fourierEnergyFrac_smul (inv_ne_zero ht) ζ (x t)

/-- Identification of the limiting Fourier energy fraction on a projective limit `θhat` with
`0 < centeredNormSq p θhat`. -/
theorem fourierEnergyFrac_eq_of_tendsto_unit {x : ℝ → ParamSpace p} {θhat : ParamSpace p}
    {ζ : ℕ} {L : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ ‖x t‖⁻¹ • x t) atTop (𝓝 θhat))
    (hpos : 0 < centeredNormSq p θhat)
    (hlim : Tendsto (fun t : ℝ ↦ fourierEnergyFrac p ζ (x t)) atTop (𝓝 L)) :
    fourierEnergyFrac p ζ θhat = L :=
  tendsto_nhds_unique (tendsto_fourierEnergyFrac_of_tendsto_unit htend hpos ζ) hlim

/-- Purity refutation for a projective limit `‖x t‖⁻¹ • x t → θhat` with `0 < centeredNormSq p
θhat` whenever each nonzero class has asymptotic energy fraction `< 1`. -/
theorem not_exists_isFreqPure_of_tendsto_unit {x : ℝ → ParamSpace p} {θhat : ParamSpace p}
    (htend : Tendsto (fun t : ℝ ↦ ‖x t‖⁻¹ • x t) atTop (𝓝 θhat))
    (hpos : 0 < centeredNormSq p θhat)
    (hlim : ∀ ζ : ℕ, 1 ≤ ζ → ζ ≤ (p - 1) / 2 →
      ∃ L : ℝ, L < 1 ∧ Tendsto (fun t : ℝ ↦ fourierEnergyFrac p ζ (x t)) atTop (𝓝 L)) :
    ¬ ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat := by
  refine not_exists_isFreqPure_of_fourierEnergyFrac_lt fun ζ hζ1 hζp ↦ ?_
  rcases hlim ζ hζ1 hζp with ⟨L, hL, hLlim⟩
  rw [fourierEnergyFrac_eq_of_tendsto_unit htend hpos hLlim]
  exact hL

/-- Normalized directional convergence `‖x t‖⁻¹ • x t → ‖θlim‖⁻¹ • θlim` deduced from positive
rescaled convergence `(s t)⁻¹ • x t → θlim` with `θlim ≠ 0`. -/
theorem tendsto_norm_inv_smul_of_tendsto_pos_scale {x : ℝ → ParamSpace p} {s : ℝ → ℝ}
    {θlim : ParamSpace p} (hs : ∀ᶠ t in atTop, 0 < s t)
    (htend : Tendsto (fun t : ℝ ↦ (s t)⁻¹ • x t) atTop (𝓝 θlim)) (hθ : θlim ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖x t‖⁻¹ • x t) atTop (𝓝 (‖θlim‖⁻¹ • θlim)) := by
  have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖(s t)⁻¹ • x t‖) atTop (𝓝 ‖θlim‖) :=
    htend.norm
  have hnorm_pos : ‖θlim‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  have hinv_smul : Tendsto (fun t : ℝ ↦ ‖(s t)⁻¹ • x t‖⁻¹ • ((s t)⁻¹ • x t)) atTop
      (𝓝 (‖θlim‖⁻¹ • θlim)) :=
    (hnorm_lim.inv₀ hnorm_pos).smul htend
  refine hinv_smul.congr' ?_
  filter_upwards [hs] with t hst
  have hst_inv : 0 < (s t)⁻¹ := inv_pos.mpr hst
  rw [norm_smul, Real.norm_of_nonneg hst_inv.le, mul_inv, inv_inv, smul_smul, mul_right_comm,
    mul_inv_cancel₀ hst.ne', one_mul]

end EnergyFractions

end

end Papers.arxiv_2608_04451
