module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Ruchi, Lalit Kumar Vashisht, "Nagy
   and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames", arXiv:2609.22528v1,
   https://arxiv.org/abs/2609.22528v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22528.NagyStability

/-!
# Concrete $\ell^2(\mathbb{N})$ Nagy-Type HS-Frame Examples and Separation Results

Formalizes all concrete $\ell^2(\mathbb{N})$ examples and separation remarks in Section 3
of Jyoti, Ruchi, and Lalit Kumar Vashisht, *Nagy and Pollard-Hilding-Type Stability of
Hilbert-Schmidt Frames* (`arXiv:2609.22528v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Canonical Parseval HS-frame and perturbed family on $\ell^2(\mathbb{N})$:
  `exBasisHSFrame`, `exBasisHSFrame_def`, `exBasisHSFrame_apply`,
  `isParsevalHSFrame_exBasisHSFrame`, `isHSFrameWithBounds_exBasisHSFrame`,
  `exPerturbedHSFamily`, `exPerturbedHSFamily_def`, `exPerturbedHSFamily_apply`,
  `adjoint_exBasisHSFrame_apply`, `adjoint_exPerturbedHSFamily_apply`,
  `adjoint_exBasisHSFrame_self`, `adjoint_exPerturbedHSFamily_self`.
- Finite-sum norm identities on $\ell^2(\mathbb{N})$:
  `norm_sum_exBasisHSFrame_self`, `norm_sum_exPerturbedHSFamily_self`,
  `norm_sum_exBasis_sub_exPerturbed_self`, `norm_sum_exPerturbedHSFamily_rpow`,
  `norm_sum_exBasis_sub_exPerturbed_rpow`.
- Nagy-type frame-operator stability illustration and separation:
  `exPerturbedHSFamily_nagy_perturbation`, `exPerturbedHSFamily_nagy_max_lt_one`,
  `exPerturbedHSFamily_satisfies_nagy`, `isHSFrame_exPerturbedHSFamily`,
  `exPerturbedHSFamily_not_satisfies_nagy_preframe`.
- Pre-frame Nagy-type perturbation under operator composition:
  `isHSFrameWithBounds_exBasis_comp_of_norm_sub_lt_one`.

## Source correspondence

From `LalitKV.tex` (`arXiv:2609.22528v1`), Section 3:

- Example 3.3 (lines 293–346): `exBasisHSFrame`,
  `isParsevalHSFrame_exBasisHSFrame`, `exPerturbedHSFamily`, `adjoint_exBasisHSFrame_apply`,
  `adjoint_exPerturbedHSFamily_apply`, `adjoint_exBasisHSFrame_self`,
  `adjoint_exPerturbedHSFamily_self`, `exPerturbedHSFamily_satisfies_nagy`,
  `isHSFrame_exPerturbedHSFamily`.
- Remark 3.5 (lines 431–442): `exPerturbedHSFamily_not_satisfies_nagy_preframe`.
- Example 3.6 (lines 446–457): `isHSFrameWithBounds_exBasis_comp_of_norm_sub_lt_one`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace TauCeti
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2609_22528

/-! ### Private $\ell^2(\mathbb{N})$ orthonormal-basis helpers -/

section BasisHelpers

private noncomputable def basisVec (𝕜 : Type*) [RCLike 𝕜] (i : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.single 2 i (1 : 𝕜)

private theorem norm_basisVec {𝕜 : Type*} [RCLike 𝕜] (i : ℕ) :
    ‖basisVec 𝕜 i‖ = 1 := by
  rw [basisVec, lp.norm_single (by norm_num), norm_one]

private theorem inner_basisVec_left {𝕜 : Type*} [RCLike 𝕜]
    (i : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ⟪basisVec 𝕜 i, x⟫_𝕜 = x i := by
  rw [basisVec, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

private theorem inner_basisVec_self {𝕜 : Type*} [RCLike 𝕜] (i : ℕ) :
    ⟪basisVec 𝕜 i, basisVec 𝕜 i⟫_𝕜 = 1 := by
  rw [inner_basisVec_left, basisVec, lp.single_apply, Pi.single_eq_same]

private theorem inner_basisVec_of_ne {𝕜 : Type*} [RCLike 𝕜] {i j : ℕ} (hij : i ≠ j) :
    ⟪basisVec 𝕜 i, basisVec 𝕜 j⟫_𝕜 = 0 := by
  rw [inner_basisVec_left, basisVec, lp.single_apply, Pi.single_eq_of_ne hij]

private theorem norm_sum_smul_basisVec_sq {𝕜 : Type*} [RCLike 𝕜]
    (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖∑ i ∈ J, ⟪basisVec 𝕜 i, x⟫_𝕜 • basisVec 𝕜 i‖ ^ 2 =
      ∑ i ∈ J, ‖x i‖ ^ 2 := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth : ⟪⟪basisVec 𝕜 a, x⟫_𝕜 • basisVec 𝕜 a,
        ∑ i ∈ s, ⟪basisVec 𝕜 i, x⟫_𝕜 • basisVec 𝕜 i⟫_𝕜 = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      simp [inner_smul_left, inner_smul_right, inner_basisVec_of_ne hne]
    rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero, ih,
      norm_smul, norm_basisVec, mul_one, inner_basisVec_left]

private theorem norm_sum_smul_basisVec_eq_sqrt {𝕜 : Type*} [RCLike 𝕜]
    (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖∑ i ∈ J, ⟪basisVec 𝕜 i, x⟫_𝕜 • basisVec 𝕜 i‖ =
      Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sum_smul_basisVec_sq]

end BasisHelpers

/-! ### Canonical Parseval HS-frame and perturbed family -/

section CanonicalExampleFamilies

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The canonical rank-one Hilbert–Schmidt operator family on $\ell^2(\mathbb{N})$ given by
`G_i(x) = ⟪e_i, x⟫_𝕜 • (e_i ⊗ e_i)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exBasisHSFrame (i : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜]
      TauCeti.HilbertSchmidtOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  (innerSL 𝕜 (lp.single 2 i (1 : 𝕜))).smulRight
    (rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)))

/-- Definitional formula for `exBasisHSFrame`. -/
theorem exBasisHSFrame_def (i : ℕ) :
    exBasisHSFrame (𝕜 := 𝕜) i =
      (innerSL 𝕜 (lp.single 2 i (1 : 𝕜))).smulRight
        (rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜))) := rfl

/-- Pointwise evaluation `exBasisHSFrame i x = ⟪e_i, x⟫_𝕜 • (e_i ⊗ e_i)`. -/
@[simp, grind =] theorem exBasisHSFrame_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    exBasisHSFrame (𝕜 := 𝕜) i x =
      ⟪lp.single 2 i (1 : 𝕜), x⟫_𝕜 •
        rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)) := rfl

/-- The canonical rank-one family `{exBasisHSFrame i}_{i ∈ ℕ}` is a Parseval HS-frame for
$\ell^2(\mathbb{N})$. -/
theorem isParsevalHSFrame_exBasisHSFrame :
    IsParsevalHSFrame (exBasisHSFrame (𝕜 := 𝕜)) := by
  rw [isParsevalHSFrame_iff, isHSFrameWithBounds_iff]
  refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
  have hnorm : ∀ i : ℕ, ‖exBasisHSFrame (𝕜 := 𝕜) i x‖ ^ 2 = ‖x i‖ ^ 2 := by
    intro i
    rw [exBasisHSFrame_apply, norm_smul, norm_rankOneHS]
    change (‖⟪basisVec 𝕜 i, x⟫_𝕜‖ * (‖basisVec 𝕜 i‖ * ‖basisVec 𝕜 i‖)) ^ 2 = ‖x i‖ ^ 2
    rw [norm_basisVec, inner_basisVec_left]
    ring
  simp_rw [hnorm]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun i : ℕ ↦ ‖x i‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
  have htsum : (∑' i : ℕ, ‖x i‖ ^ 2) = ‖x‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
    rw [h2] at h
    simpa [Real.rpow_two] using h.symm
  exact ⟨hsum, by linarith, by linarith⟩

/-- The canonical rank-one family `{exBasisHSFrame i}_{i ∈ ℕ}` is an HS-frame with bounds
`A = B = 1`. -/
theorem isHSFrameWithBounds_exBasisHSFrame :
    IsHSFrameWithBounds (exBasisHSFrame (𝕜 := 𝕜)) 1 1 :=
  isParsevalHSFrame_iff.mp isParsevalHSFrame_exBasisHSFrame

/-- The perturbed operator family
`H_i(x) = √2 ⟪e_i, x⟫_𝕜 (e_i ⊗ e_i) + ⟪e_i, x⟫_𝕜 (e_{i+1} ⊗ e_i)` on $\ell^2(\mathbb{N})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exPerturbedHSFamily (i : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜]
      TauCeti.HilbertSchmidtOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  (innerSL 𝕜 (lp.single 2 i (1 : 𝕜))).smulRight
    ((Real.sqrt 2 : 𝕜) • rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)) +
      rankOneHS (lp.single 2 (i + 1) (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)))

/-- Definitional formula for `exPerturbedHSFamily`. -/
theorem exPerturbedHSFamily_def (i : ℕ) :
    exPerturbedHSFamily (𝕜 := 𝕜) i =
      (innerSL 𝕜 (lp.single 2 i (1 : 𝕜))).smulRight
        ((Real.sqrt 2 : 𝕜) • rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)) +
          rankOneHS (lp.single 2 (i + 1) (1 : 𝕜)) (lp.single 2 i (1 : 𝕜))) := rfl

/-- Pointwise evaluation of `exPerturbedHSFamily`. -/
@[simp, grind =] theorem exPerturbedHSFamily_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    exPerturbedHSFamily (𝕜 := 𝕜) i x =
      ((Real.sqrt 2 : 𝕜) * ⟪lp.single 2 i (1 : 𝕜), x⟫_𝕜) •
        rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)) +
      ⟪lp.single 2 i (1 : 𝕜), x⟫_𝕜 •
        rankOneHS (lp.single 2 (i + 1) (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)) := by
  simp [exPerturbedHSFamily_def, smul_add, smul_smul, mul_comm]

/-- Adjoint action `(exBasisHSFrame i).adjoint A = ⟪e_i ⊗ e_i, A⟫_𝕜 • e_i`. -/
theorem adjoint_exBasisHSFrame_apply (i : ℕ)
    (A : TauCeti.HilbertSchmidtOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2)) :
    (exBasisHSFrame (𝕜 := 𝕜) i).adjoint A =
      ⟪rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)), A⟫_𝕜 •
        lp.single 2 i (1 : 𝕜) := by
  refine ext_inner_right 𝕜 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, exBasisHSFrame_apply, inner_smul_right,
    inner_smul_left, inner_conj_symm, mul_comm]

/-- Adjoint action
`(exPerturbedHSFamily i).adjoint A = ⟪√2 (e_i ⊗ e_i) + e_{i+1} ⊗ e_i, A⟫_𝕜 • e_i`. -/
theorem adjoint_exPerturbedHSFamily_apply (i : ℕ)
    (A : TauCeti.HilbertSchmidtOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2)) :
    (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint A =
      ⟪(Real.sqrt 2 : 𝕜) • rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)) +
        rankOneHS (lp.single 2 (i + 1) (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)), A⟫_𝕜 •
        lp.single 2 i (1 : 𝕜) := by
  refine ext_inner_right 𝕜 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, exPerturbedHSFamily_apply,
    inner_add_right, inner_smul_right, inner_smul_right, inner_smul_left,
    inner_add_left, inner_smul_left, map_add, map_mul]
  have hc1 : starRingEnd 𝕜
      ⟪rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)), A⟫_𝕜 =
      ⟪A, rankOneHS (lp.single 2 i (1 : 𝕜)) (lp.single 2 i (1 : 𝕜))⟫_𝕜 :=
    inner_conj_symm _ _
  have hc2 : starRingEnd 𝕜
      ⟪rankOneHS (lp.single 2 (i + 1) (1 : 𝕜)) (lp.single 2 i (1 : 𝕜)), A⟫_𝕜 =
      ⟪A, rankOneHS (lp.single 2 (i + 1) (1 : 𝕜)) (lp.single 2 i (1 : 𝕜))⟫_𝕜 :=
    inner_conj_symm _ _
  rw [hc1, hc2]
  simp only [RCLike.conj_ofReal]
  ring

/-- Frame summand `(exBasisHSFrame i).adjoint (exBasisHSFrame i x) = ⟪e_i, x⟫_𝕜 • e_i`. -/
theorem adjoint_exBasisHSFrame_self (i : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x) =
      ⟪lp.single 2 i (1 : 𝕜), x⟫_𝕜 • lp.single 2 i (1 : 𝕜) := by
  rw [adjoint_exBasisHSFrame_apply, exBasisHSFrame_apply, inner_smul_right, inner_rankOneHS]
  change (⟪basisVec 𝕜 i, x⟫_𝕜 * (⟪basisVec 𝕜 i, basisVec 𝕜 i⟫_𝕜 *
    ⟪basisVec 𝕜 i, basisVec 𝕜 i⟫_𝕜)) • basisVec 𝕜 i =
    ⟪basisVec 𝕜 i, x⟫_𝕜 • basisVec 𝕜 i
  rw [inner_basisVec_self, mul_one, mul_one]

/-- Frame summand
`(exPerturbedHSFamily i).adjoint (exPerturbedHSFamily i x) = 3 ⟪e_i, x⟫_𝕜 • e_i`. -/
theorem adjoint_exPerturbedHSFamily_self (i : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x) =
      (3 : 𝕜) • (⟪lp.single 2 i (1 : 𝕜), x⟫_𝕜 • lp.single 2 i (1 : 𝕜)) := by
  have hne1 : i ≠ i + 1 := Nat.ne_of_lt (Nat.lt_succ_self i)
  have hne2 : i + 1 ≠ i := hne1.symm
  have hsqrt : (Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) = (2 : 𝕜) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    exact_mod_cast h2
  rw [adjoint_exPerturbedHSFamily_apply, exPerturbedHSFamily_apply,
    inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, RCLike.conj_ofReal,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_rankOneHS, inner_rankOneHS, inner_rankOneHS, inner_rankOneHS]
  change ((Real.sqrt 2 : 𝕜) *
      (((Real.sqrt 2 : 𝕜) * ⟪basisVec 𝕜 i, x⟫_𝕜) *
        (⟪basisVec 𝕜 i, basisVec 𝕜 i⟫_𝕜 * ⟪basisVec 𝕜 i, basisVec 𝕜 i⟫_𝕜)) +
      (Real.sqrt 2 : 𝕜) *
      (⟪basisVec 𝕜 i, x⟫_𝕜 *
        (⟪basisVec 𝕜 i, basisVec 𝕜 i⟫_𝕜 * ⟪basisVec 𝕜 i, basisVec 𝕜 (i + 1)⟫_𝕜)) +
    (((Real.sqrt 2 : 𝕜) * ⟪basisVec 𝕜 i, x⟫_𝕜) *
        (⟪basisVec 𝕜 i, basisVec 𝕜 i⟫_𝕜 * ⟪basisVec 𝕜 (i + 1), basisVec 𝕜 i⟫_𝕜) +
      ⟪basisVec 𝕜 i, x⟫_𝕜 *
        (⟪basisVec 𝕜 i, basisVec 𝕜 i⟫_𝕜 * ⟪basisVec 𝕜 (i + 1), basisVec 𝕜 (i + 1)⟫_𝕜))) •
    basisVec 𝕜 i = (3 : 𝕜) • (⟪basisVec 𝕜 i, x⟫_𝕜 • basisVec 𝕜 i)
  simp only [inner_basisVec_self, inner_basisVec_of_ne hne1, inner_basisVec_of_ne hne2]
  have hcoeff :
      (Real.sqrt 2 : 𝕜) * (((Real.sqrt 2 : 𝕜) * ⟪basisVec 𝕜 i, x⟫_𝕜) * (1 * 1)) +
        (Real.sqrt 2 : 𝕜) * (⟪basisVec 𝕜 i, x⟫_𝕜 * (1 * 0)) +
      (((Real.sqrt 2 : 𝕜) * ⟪basisVec 𝕜 i, x⟫_𝕜) * (1 * 0) +
        ⟪basisVec 𝕜 i, x⟫_𝕜 * (1 * 1)) =
      (3 : 𝕜) * ⟪basisVec 𝕜 i, x⟫_𝕜 := by
    calc (Real.sqrt 2 : 𝕜) * (((Real.sqrt 2 : 𝕜) * ⟪basisVec 𝕜 i, x⟫_𝕜) * (1 * 1)) +
          (Real.sqrt 2 : 𝕜) * (⟪basisVec 𝕜 i, x⟫_𝕜 * (1 * 0)) +
        (((Real.sqrt 2 : 𝕜) * ⟪basisVec 𝕜 i, x⟫_𝕜) * (1 * 0) +
          ⟪basisVec 𝕜 i, x⟫_𝕜 * (1 * 1))
      _ = ((Real.sqrt 2 : 𝕜) * (Real.sqrt 2 : 𝕜) + 1) * ⟪basisVec 𝕜 i, x⟫_𝕜 := by ring
      _ = ((2 : 𝕜) + 1) * ⟪basisVec 𝕜 i, x⟫_𝕜 := by rw [hsqrt]
      _ = (3 : 𝕜) * ⟪basisVec 𝕜 i, x⟫_𝕜 := by norm_num
  rw [hcoeff, smul_smul]

end CanonicalExampleFamilies

/-! ### Finite-sum norm identities for `exBasisHSFrame` and `exPerturbedHSFamily` -/

section ExampleNormIdentities

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Finite-sum frame norm `‖∑ i ∈ J, G_i^* G_i x‖ = √(∑ i ∈ J, ‖x i‖ ^ 2)` for
`exBasisHSFrame`. -/
theorem norm_sum_exBasisHSFrame_self
    (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x)‖ =
      Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2) := by
  simp_rw [adjoint_exBasisHSFrame_self]
  exact norm_sum_smul_basisVec_eq_sqrt J x

/-- Finite-sum frame norm `‖∑ i ∈ J, H_i^* H_i x‖ = 3 * √(∑ i ∈ J, ‖x i‖ ^ 2)` for
`exPerturbedHSFamily`. -/
theorem norm_sum_exPerturbedHSFamily_self
    (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖∑ i ∈ J, (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x)‖ =
      3 * Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2) := by
  simp_rw [adjoint_exPerturbedHSFamily_self, ← Finset.smul_sum]
  rw [norm_smul, RCLike.norm_ofNat]
  exact congrArg (3 * ·) (norm_sum_smul_basisVec_eq_sqrt J x)

/-- Finite-sum difference norm `‖∑ i ∈ J, (G_i^* G_i x - H_i^* H_i x)‖ = 2 * √(∑ i ∈ J, ‖x i‖ ^ 2)`
for `exBasisHSFrame` and `exPerturbedHSFamily`. -/
theorem norm_sum_exBasis_sub_exPerturbed_self
    (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x) -
      (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x))‖ =
      2 * Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2) := by
  have hterm : ∀ i : ℕ,
      (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x) -
        (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x) =
      (-2 : 𝕜) • (⟪basisVec 𝕜 i, x⟫_𝕜 • basisVec 𝕜 i) := by
    intro i
    rw [adjoint_exBasisHSFrame_self, adjoint_exPerturbedHSFamily_self]
    change ⟪basisVec 𝕜 i, x⟫_𝕜 • basisVec 𝕜 i -
      (3 : 𝕜) • (⟪basisVec 𝕜 i, x⟫_𝕜 • basisVec 𝕜 i) =
      (-2 : 𝕜) • (⟪basisVec 𝕜 i, x⟫_𝕜 • basisVec 𝕜 i)
    module
  simp_rw [hterm, ← Finset.smul_sum]
  rw [norm_smul, norm_neg, RCLike.norm_ofNat]
  exact congrArg (2 * ·) (norm_sum_smul_basisVec_eq_sqrt J x)

/-- Power-norm identity `‖∑ i ∈ J, H_i^* H_i x‖ ^ r = 3 ^ r * (√(∑ i ∈ J, ‖x i‖ ^ 2)) ^ r` for
`exPerturbedHSFamily`. -/
theorem norm_sum_exPerturbedHSFamily_rpow
    (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (r : ℝ) :
    ‖∑ i ∈ J, (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint
        (exPerturbedHSFamily (𝕜 := 𝕜) i x)‖ ^ r =
      (3 : ℝ) ^ r * (Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2)) ^ r := by
  rw [norm_sum_exPerturbedHSFamily_self, Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]

/-- Power-norm identity
`‖∑ i ∈ J, (G_i^* G_i x - H_i^* H_i x)‖ ^ r = 2 ^ r * (√(∑ i ∈ J, ‖x i‖ ^ 2)) ^ r`
for `exBasisHSFrame` and `exPerturbedHSFamily`. -/
theorem norm_sum_exBasis_sub_exPerturbed_rpow
    (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) (r : ℝ) :
    ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x) -
        (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x))‖ ^ r =
      (2 : ℝ) ^ r * (Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2)) ^ r := by
  rw [norm_sum_exBasis_sub_exPerturbed_self, Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]

end ExampleNormIdentities

/-! ### Nagy-type frame-operator stability and separation -/

section NagyExampleAndSeparation

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `exPerturbedHSFamily` satisfies the quadratic Nagy frame-operator perturbation condition
relative to `exBasisHSFrame` with `λ = 1 / 2`, `μ = 1 / 2`, and `ν = 1 / 3`. -/
theorem exPerturbedHSFamily_nagy_perturbation
    (J : Finset ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x) -
      (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x))‖ ^ 2 ≤
      (1 / 2 : ℝ) *
        ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x)‖ ^ 2 +
      (1 / 2 : ℝ) *
        ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (exBasisHSFrame (𝕜 := 𝕜) i x)‖ *
        ‖∑ i ∈ J,
          (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x)‖ +
      (1 / 3 : ℝ) *
        ‖∑ i ∈ J,
          (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (exPerturbedHSFamily (𝕜 := 𝕜) i x)‖ ^ 2 := by
  rw [norm_sum_exBasis_sub_exPerturbed_self, norm_sum_exBasisHSFrame_self,
    norm_sum_exPerturbedHSFamily_self]
  set s : ℝ := Real.sqrt (∑ i ∈ J, ‖x i‖ ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  nlinarith [sq_nonneg s]

/-- For `λ = 1 / 2`, `μ = 1 / 2`, `ν = 1 / 3`, the Nagy threshold
`max (λ + μ * ε) (ν + μ / (4 * ε)) < 1` holds whenever `3 / 16 < ε < 1`. -/
theorem exPerturbedHSFamily_nagy_max_lt_one {eps : ℝ}
    (heps1 : (3 / 16 : ℝ) < eps) (heps2 : eps < 1) :
    max ((1 / 2 : ℝ) + (1 / 2 : ℝ) * eps) ((1 / 3 : ℝ) + (1 / 2 : ℝ) / (4 * eps)) < 1 := by
  refine max_lt (by linarith) ?_
  have heps_pos : 0 < 4 * eps := by linarith
  rw [← sub_pos]
  have hid : 1 - ((1 / 3 : ℝ) + (1 / 2 : ℝ) / (4 * eps)) =
      (16 * eps - 3) / (24 * eps) := by
    field_simp [heps_pos.ne']
    ring
  rw [hid]
  exact div_pos (by linarith) (by linarith)

/-- For every `3 / 16 < ε < 1`, `exPerturbedHSFamily` is an HS-frame with explicit Nagy frame
bounds derived from `λ = 1 / 2`, `μ = 1 / 2`, and `ν = 1 / 3`. -/
theorem exPerturbedHSFamily_satisfies_nagy {eps : ℝ}
    (heps1 : (3 / 16 : ℝ) < eps) (heps2 : eps < 1) :
    IsHSFrameWithBounds (exPerturbedHSFamily (𝕜 := 𝕜))
      ((1 - Real.sqrt ((1 / 2 : ℝ) + (1 / 2 : ℝ) * eps)) /
        (1 + Real.sqrt ((1 / 3 : ℝ) + (1 / 2 : ℝ) / (4 * eps))))
      ((1 + Real.sqrt ((1 / 2 : ℝ) + (1 / 2 : ℝ) * eps)) /
        (1 - Real.sqrt ((1 / 3 : ℝ) + (1 / 2 : ℝ) / (4 * eps)))) := by
  have hres := isHSFrameWithBounds_exBasisHSFrame (𝕜 := 𝕜).of_nagy_frame_perturbation
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by linarith : (0 : ℝ) < eps)
    (exPerturbedHSFamily_nagy_max_lt_one heps1 heps2)
    exPerturbedHSFamily_nagy_perturbation
  simpa only [one_mul] using hres

/-- `{exPerturbedHSFamily i}_{i ∈ ℕ}` is an HS-frame for $\ell^2(\mathbb{N})$. -/
theorem isHSFrame_exPerturbedHSFamily :
    IsHSFrame (exPerturbedHSFamily (𝕜 := 𝕜)) :=
  (exPerturbedHSFamily_satisfies_nagy (𝕜 := 𝕜) (eps := 1 / 2)
    (by norm_num) (by norm_num)).isHSFrame

/-- Although `exPerturbedHSFamily` is an HS-frame satisfying the frame-operator Nagy criterion, it
does not satisfy the pre-frame-operator Nagy perturbation condition relative to `exBasisHSFrame`
for any parameters `λ, μ, ν : ℝ` with `μ ≥ 0`, `ε > 0`, and
`max (λ + μ * ε) (ν + μ / (4 * ε)) < 1`. -/
theorem exPerturbedHSFamily_not_satisfies_nagy_preframe
    {lam mu nu eps : ℝ} (hmu : 0 ≤ mu) (heps : 0 < eps)
    (hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1) :
    ¬ ∀ (J : Finset ℕ)
        (C : ℕ → TauCeti.HilbertSchmidtOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2)),
      ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i) -
        (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (C i))‖ ^ 2 ≤
        lam * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖ ^ 2 +
          mu * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖ *
            ‖∑ i ∈ J, (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (C i)‖ +
          nu * ‖∑ i ∈ J, (exPerturbedHSFamily (𝕜 := 𝕜) i).adjoint (C i)‖ ^ 2 := by
  intro hpert
  let A₁ : TauCeti.HilbertSchmidtOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    rankOneHS (basisVec 𝕜 1) (basisVec 𝕜 1) -
      (Real.sqrt 2 : 𝕜) • rankOneHS (basisVec 𝕜 2) (basisVec 𝕜 1)
  have h12 : (1 : ℕ) ≠ 2 := by decide
  have h21 : (2 : ℕ) ≠ 1 := by decide
  have hG1 : (exBasisHSFrame (𝕜 := 𝕜) 1).adjoint A₁ = basisVec 𝕜 1 := by
    rw [adjoint_exBasisHSFrame_apply]
    change ⟪rankOneHS (basisVec 𝕜 1) (basisVec 𝕜 1), A₁⟫_𝕜 • basisVec 𝕜 1 = basisVec 𝕜 1
    have hinner : ⟪rankOneHS (basisVec 𝕜 1) (basisVec 𝕜 1), A₁⟫_𝕜 = 1 := by
      simp only [A₁, inner_sub_right, inner_smul_right, inner_rankOneHS,
        inner_basisVec_self, inner_basisVec_of_ne h12]
      ring
    rw [hinner, one_smul]
  have hH1 : (exPerturbedHSFamily (𝕜 := 𝕜) 1).adjoint A₁ = 0 := by
    rw [adjoint_exPerturbedHSFamily_apply]
    change ⟪(Real.sqrt 2 : 𝕜) • rankOneHS (basisVec 𝕜 1) (basisVec 𝕜 1) +
        rankOneHS (basisVec 𝕜 2) (basisVec 𝕜 1), A₁⟫_𝕜 • basisVec 𝕜 1 = 0
    have hinner :
        ⟪(Real.sqrt 2 : 𝕜) • rankOneHS (basisVec 𝕜 1) (basisVec 𝕜 1) +
          rankOneHS (basisVec 𝕜 2) (basisVec 𝕜 1), A₁⟫_𝕜 = 0 := by
      simp only [A₁, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_ofReal, inner_rankOneHS, inner_basisVec_self,
        inner_basisVec_of_ne h12, inner_basisVec_of_ne h21]
      ring
    rw [hinner, zero_smul]
  have hspec := hpert {1} (fun _ ↦ A₁)
  simp only [Finset.sum_singleton, hG1, hH1, sub_zero, norm_basisVec, norm_zero] at hspec
  have hlam_lt : lam < 1 := by
    have h1 : lam ≤ lam + mu * eps := by nlinarith
    exact h1.trans_lt ((le_max_left _ _).trans_lt hmax)
  linarith

end NagyExampleAndSeparation

/-! ### Pre-frame Nagy perturbation under operator composition -/

section PreFrameCompositionExample

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If `Θ : ℓ²(ℕ) →L[𝕜] ℓ²(ℕ)` satisfies `‖1 - Θ‖ < 1`, then the composed family
`i ↦ (exBasisHSFrame i).comp Θ` is an HS-frame for $\ell^2(\mathbb{N})$ with frame bounds
`(1 - ‖1 - Θ‖) ^ 2` and `(1 + ‖1 - Θ‖) ^ 2`. -/
theorem isHSFrameWithBounds_exBasis_comp_of_norm_sub_lt_one
    (Θ : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) (hΘ : ‖1 - Θ‖ < 1) :
    IsHSFrameWithBounds (fun i ↦ (exBasisHSFrame (𝕜 := 𝕜) i).comp Θ)
      ((1 - ‖1 - Θ‖) ^ 2) ((1 + ‖1 - Θ‖) ^ 2) := by
  have hnorm_adj : ‖1 - Θ.adjoint‖ = ‖1 - Θ‖ := by
    have hadj : 1 - Θ.adjoint = (1 - Θ).adjoint := by
      rw [map_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
    rw [hadj, LinearIsometryEquiv.norm_map]
  have hmax : max (‖1 - Θ‖ ^ 2 + 0 * (1 : ℝ)) (0 + 0 / (4 * (1 : ℝ))) < 1 := by
    have hsq : ‖1 - Θ‖ ^ 2 < 1 := by nlinarith [norm_nonneg (1 - Θ)]
    simpa [max_eq_left (sq_nonneg ‖1 - Θ‖)] using hsq
  have hpert : ∀ (J : Finset ℕ)
      (C : ℕ → TauCeti.HilbertSchmidtOp 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) (lp (fun _ : ℕ ↦ 𝕜) 2)),
      ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i) -
        ((exBasisHSFrame (𝕜 := 𝕜) i).comp Θ).adjoint (C i))‖ ^ 2 ≤
        ‖1 - Θ‖ ^ 2 * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖ ^ 2 +
          0 * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖ *
            ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).comp Θ).adjoint (C i)‖ +
          0 * ‖∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).comp Θ).adjoint (C i)‖ ^ 2 := by
    intro J C
    have hfactor :
        ∑ i ∈ J, ((exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i) -
          ((exBasisHSFrame (𝕜 := 𝕜) i).comp Θ).adjoint (C i)) =
        (1 - Θ.adjoint) (∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
        sub_apply, one_apply_eq_self]
    rw [hfactor]
    have hle : ‖(1 - Θ.adjoint) (∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i))‖ ≤
        ‖1 - Θ‖ * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖ := by
      rw [← hnorm_adj]
      exact (1 - Θ.adjoint).le_opNorm _
    have hsq : ‖(1 - Θ.adjoint) (∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i))‖ ^ 2 ≤
        (‖1 - Θ‖ * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith [show (‖1 - Θ‖ * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖) ^ 2 =
        ‖1 - Θ‖ ^ 2 * ‖∑ i ∈ J, (exBasisHSFrame (𝕜 := 𝕜) i).adjoint (C i)‖ ^ 2 by ring]
  have hres := isHSFrameWithBounds_exBasisHSFrame (𝕜 := 𝕜).of_nagy_preframe_perturbation
    (sq_nonneg _) le_rfl le_rfl zero_lt_one hmax hpert
  simpa only [mul_zero, zero_mul, add_zero, sub_zero, zero_div, Real.sqrt_zero,
    Real.sqrt_sq (norm_nonneg _), div_one, one_mul] using hres

end PreFrameCompositionExample

end Papers.arxiv_2609_22528
