module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avijit Mandal, Noah Shutty, Henry D.
   Pfister, Stephen P. Jordan, "Affine Filtering Measurements and Their Applications to Quantum
   Decoding", arXiv:2606.07852 (v1), https://arxiv.org/abs/2606.07852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07852.AffineSymmetry
public import Papers.arxiv_2606_07852.CharacterBasis
public import Papers.arxiv_2606_07852.Characters
public import Papers.arxiv_2606_07852.Defs
public import Papers.arxiv_2606_07852.QuditOperators
public import Papers.arxiv_2606_07852.Subspaces
public import TauCeti.InformationTheory.Coding.Basic

/-!
# Dual-Coset Zeta Basis and Diagonalization of Affine Filtering POVM Elements

Formalization of Section 3.4 (and coset-shift covariance of `zetaVec` from Section 3.5) of
`arXiv:2606.07852v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Shift action `multiQuditX_mulVec_unnormCharVec`, `multiQuditX_mulVec_charVec`, and dual-coset
  vanishing (`lem: povm dual cosets`).
- Dual-coset basis `zetaVecAt` / `zetaVec`, `etaValue_gramEigenvalue_pos`, representative
  independence (`pureStateProjector_zetaVecAt_eq`), `X`-shift covariance
  (`conj_multiQuditX_pureStateProjector_zetaVec`), and `inner_charVec_zetaVec`
  (`eq:character zeta relation`).
- Orthonormality `inner_zetaVec` / `orthonormal_zetaVec`, codeword-state overlaps
  `inner_codewordState_zetaVec` / `norm_sq_inner_codewordState_zetaVec_eq`,
  `finrank_notCosetOrthogonal_inter_codewordSpan`, and `sum_proj_zetaVec_eq_projMatrix`.
- Diagonalization `zetaDiagCoeff`, `inner_zetaVec_povm_zetaVec`,
  `povm_eq_sum_zetaVec_of_actsOnSubspace` (`lem: povm zeta diagonal form`), and
  `IsCosetSymmetric.zetaDiagCoeff_eq`.

Source: `affine_povm_lp.tex`, lines 923–1080, 1130–1151.
Errata: None.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

open Matrix
open scoped ComplexOrder Matrix InnerProductSpace

/-! ### Private arithmetic, projector, and trace helpers -/

section Helpers

private lemma inv_sqrt_sq_eq_inv {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℂ))⁻¹ * ((Real.sqrt r : ℂ))⁻¹ = (r : ℂ)⁻¹ := by
  have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hr
  rw [← mul_inv, hsq]

private lemma inv_sqrt_mul_inv_sqrt {a b : ℝ} (ha : 0 ≤ a) :
    ((Real.sqrt a : ℂ))⁻¹ * ((Real.sqrt b : ℂ))⁻¹ = ((Real.sqrt (a * b) : ℂ))⁻¹ := by
  rw [Real.sqrt_mul ha, Complex.ofReal_mul, mul_inv]

private lemma conj_inv_sqrt (r : ℝ) :
    starRingEnd ℂ (((Real.sqrt r : ℂ))⁻¹) = ((Real.sqrt r : ℂ))⁻¹ := by simp

private lemma sum_codewords_add_left {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {β : Type*} [AddCommMonoid β] {C : TauCeti.LinearCode (ZMod q) I} (c : C) (f : C → β) :
    ∑ c' ∈ codewords C, f c' = ∑ a ∈ codewords C, f (c + a) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [sum_codewords_eq_univ, sum_codewords_eq_univ]
  exact (Fintype.sum_equiv (Equiv.addLeft c) _ _ fun _ ↦ rfl).symm

private lemma toEuclideanLin_pureStateProjector_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v w : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (pureStateProjector v.ofLp) w = ⟪v, w⟫_ℂ • v := by
  ext i
  change (pureStateProjector v.ofLp *ᵥ w.ofLp) i = ⟪v, w⟫_ℂ * v.ofLp i
  simp only [mulVec, dotProduct, pureStateProjector_apply, mul_assoc]
  rw [← Finset.mul_sum, mul_comm (v.ofLp i), EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rfl

private lemma trace_pureStateProjector_mul_pureStateProjector {n : Type*} [Fintype n]
    (u v : EuclideanSpace ℂ n) :
    (pureStateProjector u.ofLp * pureStateProjector v.ofLp).trace =
      ((‖⟪v, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [trace_mul_pureStateProjector]
  have hmul : pureStateProjector u.ofLp *ᵥ v.ofLp = ⟪u, v⟫_ℂ • u.ofLp :=
    congrArg WithLp.ofLp (toEuclideanLin_pureStateProjector_apply u v)
  rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct]
  nth_rw 1 [← inner_conj_symm v u]
  rw [RCLike.mul_conj, norm_inner_symm]; push_cast; rfl

private lemma trace_conj_multiQuditX_mul_conj {q : ℕ} [NeZero q] {I : Type*} [Fintype I]
    [DecidableEq I] (w : I → ZMod q) (A B : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    ((multiQuditX w * A * multiQuditX (-w)) *
        (multiQuditX w * B * multiQuditX (-w))).trace = (A * B).trace := by
  have hmid : (multiQuditX w * A * multiQuditX (-w)) * (multiQuditX w * B * multiQuditX (-w)) =
      multiQuditX w * (A * B) * multiQuditX (-w) := by
    calc (multiQuditX w * A * multiQuditX (-w)) * (multiQuditX w * B * multiQuditX (-w))
        = multiQuditX w * A * (multiQuditX (-w) * multiQuditX w) * B * multiQuditX (-w) := by
            simp only [Matrix.mul_assoc]
      _ = multiQuditX w * (A * B) * multiQuditX (-w) := by
            rw [multiQuditX_mul, neg_add_cancel, multiQuditX_zero, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hmid, Matrix.mul_assoc, trace_mul_comm (multiQuditX w), Matrix.mul_assoc (A * B),
    multiQuditX_mul, neg_add_cancel, multiQuditX_zero, Matrix.mul_one]

private lemma pureStateProjector_smul_addChar {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {C : TauCeti.LinearCode (ZMod q) I} (χ : AddChar C ℂ) (d : C)
    (v : EuclideanSpace ℂ (I → ZMod q)) :
    pureStateProjector (χ d • v).ofLp = pureStateProjector v.ofLp := by
  ext i j
  simp only [pureStateProjector_apply, PiLp.smul_apply, smul_eq_mul, star_mul']
  have hunit : χ d * star (χ d) = 1 := by
    rw [← starRingEnd_apply, ← addChar_inv_apply_eq_conj, addChar_inv_apply_eq_neg,
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  linear_combination (v.ofLp i * star (v.ofLp j)) * hunit

private lemma mem_affineCoset_quotient_out {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {C : TauCeti.LinearCode (ZMod q) I} (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    Quotient.out s ∈ affineCoset V s :=
  mem_affineCoset_iff.mpr (Quotient.out_eq s)

end Helpers

/-! ### Shift action on character basis and dual-coset vanishing -/

section CharacterShiftAndDualCosets

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Action of a codeword shift `X^w` on an unnormalized character vector:
`X^w |χ̃⟩ = χ⁻¹(w) |χ̃⟩`. -/
theorem multiQuditX_mulVec_unnormCharVec (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (χ : AddChar C ℂ) (w : C) :
    Matrix.toEuclideanLin (multiQuditX w.1) (unnormCharVec C ψ χ) =
      χ⁻¹ w • unnormCharVec C ψ χ := by
  rw [unnormCharVec_def, map_smul, map_sum, smul_comm]
  congr 1
  conv_rhs => rw [sum_codewords_add_left w, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, smul_smul]
  have hvec : Matrix.toEuclideanLin (multiQuditX w.1) (WithLp.toLp 2 (codewordState ψ c.1)) =
      WithLp.toLp 2 (codewordState ψ (w + c).1) := by
    ext i
    change (multiQuditX w.1 *ᵥ codewordState ψ c.1) i = codewordState ψ (w + c).1 i
    rw [multiQuditX_mulVec_codewordState, Submodule.coe_add]
  have hscal : χ c = χ⁻¹ w * χ (w + c) := by
    rw [addChar_inv_apply_eq_neg, ← AddChar.map_add_eq_mul, neg_add_cancel_left]
  rw [hvec, hscal]

/-- Action of a codeword shift `X^w` on a normalized character basis vector:
`X^w |χ⟩ = χ⁻¹(w) |χ⟩`. -/
theorem multiQuditX_mulVec_charVec (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ) (χ : AddChar C ℂ) (w : C) :
    Matrix.toEuclideanLin (multiQuditX w.1) (charVec C ψ χ) = χ⁻¹ w • charVec C ψ χ := by
  rw [charVec_def, map_smul, multiQuditX_mulVec_unnormCharVec, smul_comm]

/-- Lemma `lem: povm dual cosets`: if `Π_{V, s}` commutes with `X^v` for all `v ∈ V`, then
`⟨χ₁ | Π_{V, s} | χ₂⟩ = 0` whenever `χ₂ * χ₁⁻¹ ∉ charAnnihilator V`. -/
theorem inner_charVec_povm_charVec_eq_zero_of_notMem_charAnnihilator
    {C : TauCeti.LinearCode (ZMod q) I} {M : AffineFilteringPOVM I C}
    (ψ : (I → ZMod q) → ℂ) {V : Submodule (ZMod q) C} {s : C ⧸ V}
    (hX : ∀ v ∈ V, multiQuditX v.1 * M.«Π» V s * multiQuditX (-v.1) = M.«Π» V s)
    {χ₁ χ₂ : AddChar C ℂ} (hχ : χ₂ * χ₁⁻¹ ∉ charAnnihilator V) :
    ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.«Π» V s) (charVec C ψ χ₂)⟫_ℂ = 0 := by
  obtain ⟨v, hv, hne⟩ := exists_mem_subspace_apply_ne_one_of_notMem_charAnnihilator V hχ
  have hstep :
      ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.«Π» V s) (charVec C ψ χ₂)⟫_ℂ =
        (χ₂ * χ₁⁻¹) v *
          ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.«Π» V s) (charVec C ψ χ₂)⟫_ℂ := by
    nth_rw 1 [← hX v hv]
    change ⟪charVec C ψ χ₁,
        Matrix.toLpLin 2 2 (multiQuditX v.1 * M.«Π» V s * multiQuditX (-v.1))
          (charVec C ψ χ₂)⟫_ℂ = _
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    change ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (multiQuditX v.1)
        (Matrix.toEuclideanLin (M.«Π» V s)
          (Matrix.toEuclideanLin (multiQuditX (-v).1) (charVec C ψ χ₂)))⟫_ℂ = _
    rw [multiQuditX_mulVec_charVec C ψ χ₂ (-v), map_smul, map_smul, inner_smul_right,
      ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      multiQuditX_conjTranspose, show -v.1 = (-v).1 from rfl,
      multiQuditX_mulVec_charVec C ψ χ₁ (-v), inner_smul_left, addChar_inv_apply_eq_neg,
      addChar_inv_apply_eq_neg, neg_neg, ← addChar_inv_apply_eq_conj, mul_apply]
    ring
  have hzero : ((χ₂ * χ₁⁻¹) v - 1) *
      ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.«Π» V s) (charVec C ψ χ₂)⟫_ℂ = 0 := by
    linear_combination -hstep
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Specialization of `lem: povm dual cosets` to a coset-symmetric POVM `M` and proper subspace
`V ∈ properCodeSubspaces C`. -/
theorem IsCosetSymmetric.inner_charVec_povm_charVec_eq_zero_of_notMem_charAnnihilator
    {C : TauCeti.LinearCode (ZMod q) I} {M : AffineFilteringPOVM I C} (hM : IsCosetSymmetric M)
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C) (s : C ⧸ V)
    (ψ : (I → ZMod q) → ℂ) {χ₁ χ₂ : AddChar C ℂ} (hχ : χ₂ * χ₁⁻¹ ∉ charAnnihilator V) :
    ⟪charVec C ψ χ₁, Matrix.toEuclideanLin (M.«Π» V s) (charVec C ψ χ₂)⟫_ℂ = 0 :=
  Papers.arxiv_2606_07852.inner_charVec_povm_charVec_eq_zero_of_notMem_charAnnihilator ψ
    (fun _ hv ↦ hM.conj_multiQuditX_mem_subspace hV s hv) hχ

end CharacterShiftAndDualCosets

/-! ### Dual-coset zeta basis vectors and representative independence -/

section ZetaBasisVectors

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Positivity of `etaValue C (gramEigenvalue C ψ) V m` under positive Gram eigenvalues. -/
theorem etaValue_gramEigenvalue_pos {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (V : Submodule (ZMod q) C)
    (m : AddChar C ℂ ⧸ charAnnihilator V) :
    0 < etaValue C (gramEigenvalue C ψ) V m := by
  rw [etaValue_def]
  exact Finset.sum_pos (fun χ _ ↦ inv_pos.mpr (hκ χ)) (dualCosetFinset_nonempty V m)

/-- Dual-coset vector `|ζ_{V, s}^{M, a}⟩ = η_V(M)^{-1/2} ∑_{χ ∈ M} κ_χ^{-1/2} χ(-a) |χ⟩` for
an explicit representative `a : C`. -/
def zetaVecAt (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) (a : C) :
    EuclideanSpace ℂ (I → ZMod q) :=
  (((Real.sqrt (etaValue C (gramEigenvalue C ψ) V m) : ℂ))⁻¹) •
    ∑ χ ∈ dualCosetFinset V m,
      (((Real.sqrt (gramEigenvalue C ψ χ) : ℂ))⁻¹ * χ (-a)) • charVec C ψ χ

theorem zetaVecAt_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) (a : C) :
    zetaVecAt C ψ V m a = (((Real.sqrt (etaValue C (gramEigenvalue C ψ) V m) : ℂ))⁻¹) •
      ∑ χ ∈ dualCosetFinset V m,
        (((Real.sqrt (gramEigenvalue C ψ χ) : ℂ))⁻¹ * χ (-a)) • charVec C ψ χ := by rfl

/-- Every representative-dependent vector `zetaVecAt C ψ V m a` lies in `codewordSpan C ψ`. -/
theorem zetaVecAt_mem_codewordSpan (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) (a : C) :
    zetaVecAt C ψ V m a ∈ codewordSpan C ψ := by
  rw [zetaVecAt_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun χ _ ↦
    Submodule.smul_mem _ _ (charVec_mem_codewordSpan C ψ χ))

/-- Canonical dual-coset basis vector `|ζ_{V, s}^M⟩`, evaluated at `Quotient.out s ∈ V_s`. -/
def zetaVec (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    EuclideanSpace ℂ (I → ZMod q) :=
  zetaVecAt C ψ V m (Quotient.out s)

theorem zetaVec_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    zetaVec C ψ V s m = zetaVecAt C ψ V m (Quotient.out s) := by rfl

/-- Changing the coset representative `a₁, a₂ ∈ affineCoset V s` scales `zetaVecAt` by the
character phase `χ₀ (-(a₂ - a₁))` for any `χ₀ ∈ dualCosetFinset V m`. -/
theorem zetaVecAt_eq_smul_of_mem_affineCoset {C : TauCeti.LinearCode (ZMod q) I}
    (ψ : (I → ZMod q) → ℂ) {V : Submodule (ZMod q) C} {s : C ⧸ V}
    {m : AddChar C ℂ ⧸ charAnnihilator V} {a₁ a₂ : C} (ha₁ : a₁ ∈ affineCoset V s)
    (ha₂ : a₂ ∈ affineCoset V s) {χ₀ : AddChar C ℂ} (hχ₀ : χ₀ ∈ dualCosetFinset V m) :
    zetaVecAt C ψ V m a₂ = χ₀ (-(a₂ - a₁)) • zetaVecAt C ψ V m a₁ := by
  have hsub : -(a₂ - a₁) ∈ V := V.neg_mem (sub_mem_of_mem_affineCoset ha₁ ha₂)
  rw [zetaVecAt_def, zetaVecAt_def, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun χ hχ ↦ ?_
  have hann : χ * χ₀⁻¹ ∈ charAnnihilator V :=
    (mul_inv_mem_charAnnihilator_iff V hχ₀ hχ).mpr rfl
  have hdiff : χ (-(a₂ - a₁)) = χ₀ (-(a₂ - a₁)) := by
    have h1 : (χ * χ₀⁻¹) (-(a₂ - a₁)) = 1 := (mem_charAnnihilator_iff.mp hann) _ hsub
    rw [mul_apply, addChar_inv_apply_eq_inv] at h1
    exact (mul_inv_eq_one₀ (χ₀.val_isUnit _).ne_zero).mp h1
  have hneg : -a₂ = -(a₂ - a₁) + -a₁ := by abel
  rw [hneg, AddChar.map_add_eq_mul, hdiff, smul_smul]; congr 1; ring

/-- The rank-one projector `|ζ_{V, s}^{M, a}⟩⟨ζ_{V, s}^{M, a}|` is independent of the choice
of coset representative `a ∈ affineCoset V s`. -/
theorem pureStateProjector_zetaVecAt_eq {C : TauCeti.LinearCode (ZMod q) I}
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) {s : C ⧸ V}
    (m : AddChar C ℂ ⧸ charAnnihilator V) {a : C} (ha : a ∈ affineCoset V s) :
    pureStateProjector (zetaVecAt C ψ V m a).ofLp =
      pureStateProjector (zetaVec C ψ V s m).ofLp := by
  obtain ⟨χ₀, hχ₀⟩ := dualCosetFinset_nonempty V m
  rw [zetaVec_def,
    zetaVecAt_eq_smul_of_mem_affineCoset ψ (mem_affineCoset_quotient_out V s) ha hχ₀,
    pureStateProjector_smul_addChar]

/-- Action of a codeword shift `X^w` on `zetaVecAt`:
`X^w |ζ_{V, s}^{M, a}⟩ = |ζ_{V, s}^{M, a + w}⟩`. -/
theorem multiQuditX_mulVec_zetaVecAt (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) (a w : C) :
    Matrix.toEuclideanLin (multiQuditX w.1) (zetaVecAt C ψ V m a) =
      zetaVecAt C ψ V m (a + w) := by
  rw [zetaVecAt_def, zetaVecAt_def, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [map_smul, multiQuditX_mulVec_charVec, smul_smul]
  have hexp : χ (-a) * χ⁻¹ w = χ (-(a + w)) := by
    rw [addChar_inv_apply_eq_neg, ← AddChar.map_add_eq_mul, neg_add]
  congr 1; linear_combination ((Real.sqrt (gramEigenvalue C ψ χ) : ℂ))⁻¹ * hexp

/-- Conjugation by `X^{w₂ - w₁}` for `w₁ ∈ affineCoset V s₁` and `w₂ ∈ affineCoset V s₂` maps
`|ζ_{V, s₁}^M⟩⟨ζ_{V, s₁}^M|` to `|ζ_{V, s₂}^M⟩⟨ζ_{V, s₂}^M|`. -/
theorem conj_multiQuditX_pureStateProjector_zetaVec {C : TauCeti.LinearCode (ZMod q) I}
    (ψ : (I → ZMod q) → ℂ) {V : Submodule (ZMod q) C} {s₁ s₂ : C ⧸ V}
    (m : AddChar C ℂ ⧸ charAnnihilator V) {w₁ w₂ : C} (hw₁ : w₁ ∈ affineCoset V s₁)
    (hw₂ : w₂ ∈ affineCoset V s₂) :
    multiQuditX (w₂.1 - w₁.1) * pureStateProjector (zetaVec C ψ V s₁ m).ofLp *
        multiQuditX (-(w₂.1 - w₁.1)) =
      pureStateProjector (zetaVec C ψ V s₂ m).ofLp := by
  rw [← pureStateProjector_zetaVecAt_eq ψ V m hw₁, conj_multiQuditX_pureStateProjector]
  have hmul : multiQuditX (w₂.1 - w₁.1) *ᵥ (zetaVecAt C ψ V m w₁).ofLp =
      (Matrix.toEuclideanLin (multiQuditX (w₂ - w₁).1) (zetaVecAt C ψ V m w₁)).ofLp := by
    rw [Submodule.coe_sub]; rfl
  rw [hmul, multiQuditX_mulVec_zetaVecAt, add_sub_cancel,
    pureStateProjector_zetaVecAt_eq ψ V m hw₂]

/-- Character overlap `⟨χ | ζ_{V, s}^M⟩` (`\eqref{eq:character zeta relation}`). -/
theorem inner_charVec_zetaVec {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (V : Submodule (ZMod q) C) (s : C ⧸ V)
    (m : AddChar C ℂ ⧸ charAnnihilator V) (χ : AddChar C ℂ) :
    ⟪charVec C ψ χ, zetaVec C ψ V s m⟫_ℂ =
      if χ ∈ dualCosetFinset V m then
        ((Real.sqrt (etaValue C (gramEigenvalue C ψ) V m * gramEigenvalue C ψ χ) : ℂ))⁻¹ *
          χ (-Quotient.out s)
      else 0 := by
  classical
  rw [zetaVec_def, zetaVecAt_def, inner_smul_right, inner_sum]
  have hterm : ∀ χ' ∈ dualCosetFinset V m,
      ⟪charVec C ψ χ,
        (((Real.sqrt (gramEigenvalue C ψ χ') : ℂ))⁻¹ * χ' (-Quotient.out s)) •
          charVec C ψ χ'⟫_ℂ =
        if χ = χ' then ((Real.sqrt (gramEigenvalue C ψ χ) : ℂ))⁻¹ * χ (-Quotient.out s)
        else 0 := fun χ' _ ↦ by
    rw [inner_smul_right, inner_charVec hκ χ χ']; split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hmem
  · rw [← mul_assoc, inv_sqrt_mul_inv_sqrt (etaValue_gramEigenvalue_pos hκ V m).le]
  · rw [mul_zero]

/-- Squared modulus `|⟨χ | ζ_{V, s}^M⟩|^2 = 1_{χ ∈ M} / (η_V(M) κ_χ)`. -/
theorem norm_sq_inner_charVec_zetaVec {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (V : Submodule (ZMod q) C) (s : C ⧸ V)
    (m : AddChar C ℂ ⧸ charAnnihilator V) (χ : AddChar C ℂ) :
    ‖⟪charVec C ψ χ, zetaVec C ψ V s m⟫_ℂ‖ ^ 2 =
      if χ ∈ dualCosetFinset V m then
        (etaValue C (gramEigenvalue C ψ) V m * gramEigenvalue C ψ χ)⁻¹
      else 0 := by
  rw [inner_charVec_zetaVec hκ V s m χ]
  split_ifs with hmem
  · have hpos := mul_nonneg (etaValue_gramEigenvalue_pos hκ V m).le (hκ χ).le
    rw [norm_mul, addChar_norm_eq_one, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos]
  · simp

end ZetaBasisVectors

/-! ### Orthonormality, orthogonality to `W_{~V_s}`, and basis completeness -/

section OrthonormalityAndSpan

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Orthonormality relation `⟨ζ_{V, s}^{M₁} | ζ_{V, s}^{M₂}⟩ = δ_{M₁, M₂}`
(`\eqref{eq:zeta orthogonality}`). -/
theorem inner_zetaVec {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (V : Submodule (ZMod q) C) (s : C ⧸ V)
    (m₁ m₂ : AddChar C ℂ ⧸ charAnnihilator V) [Decidable (m₁ = m₂)] :
    ⟪zetaVec C ψ V s m₁, zetaVec C ψ V s m₂⟫_ℂ = if m₁ = m₂ then 1 else 0 := by
  classical
  rw [zetaVec_def, zetaVec_def, zetaVecAt_def, zetaVecAt_def, inner_smul_left,
    inner_smul_right, ← mul_assoc, conj_inv_sqrt]
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [↓reduceIte]
    have heta := etaValue_gramEigenvalue_pos hκ V m₁
    rw [inv_sqrt_sq_eq_inv heta.le, sum_inner]
    have hterm : ∀ χ₁ ∈ dualCosetFinset V m₁,
        ⟪(((Real.sqrt (gramEigenvalue C ψ χ₁) : ℂ))⁻¹ * χ₁ (-Quotient.out s)) •
            charVec C ψ χ₁,
          ∑ χ₂ ∈ dualCosetFinset V m₁,
            (((Real.sqrt (gramEigenvalue C ψ χ₂) : ℂ))⁻¹ * χ₂ (-Quotient.out s)) •
              charVec C ψ χ₂⟫_ℂ = ((gramEigenvalue C ψ χ₁ : ℂ))⁻¹ := fun χ₁ hχ₁ ↦ by
      rw [inner_smul_left, inner_sum]
      have hinner : ∀ χ₂ ∈ dualCosetFinset V m₁,
          ⟪charVec C ψ χ₁,
            (((Real.sqrt (gramEigenvalue C ψ χ₂) : ℂ))⁻¹ * χ₂ (-Quotient.out s)) •
              charVec C ψ χ₂⟫_ℂ =
            if χ₁ = χ₂ then ((Real.sqrt (gramEigenvalue C ψ χ₁) : ℂ))⁻¹ * χ₁ (-Quotient.out s)
            else 0 := fun χ₂ _ ↦ by
        rw [inner_smul_right, inner_charVec hκ χ₁ χ₂]; split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]
      simp only [hχ₁, ↓reduceIte]
      rw [map_mul, conj_inv_sqrt, ← addChar_inv_apply_eq_conj, addChar_inv_apply_eq_neg]
      have hphase : χ₁ (- -Quotient.out s) * χ₁ (-Quotient.out s) = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_neg, add_neg_cancel, AddChar.map_zero_eq_one]
      rw [mul_mul_mul_comm, inv_sqrt_sq_eq_inv (hκ χ₁).le, hphase, mul_one]
    rw [Finset.sum_congr rfl hterm]
    have hsum : (∑ χ₁ ∈ dualCosetFinset V m₁, ((gramEigenvalue C ψ χ₁ : ℂ))⁻¹) =
        (etaValue C (gramEigenvalue C ψ) V m₁ : ℂ) := by rw [etaValue_def]; push_cast; rfl
    rw [hsum, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr heta.ne')]
  · simp only [hm, ↓reduceIte]
    have hdisj := disjoint_dualCosetFinset_of_ne hm
    rw [sum_inner, Finset.sum_eq_zero fun χ₁ hχ₁ ↦ ?_, mul_zero]
    rw [inner_smul_left, inner_sum, Finset.sum_eq_zero fun χ₂ hχ₂ ↦ ?_, mul_zero]
    have hne : χ₁ ≠ χ₂ := fun h ↦ Finset.disjoint_left.mp hdisj hχ₁ (h ▸ hχ₂)
    rw [inner_smul_right, inner_charVec hκ χ₁ χ₂]; simp only [hne, ↓reduceIte, mul_zero]

/-- The family `{zetaVec C ψ V s m}` is orthonormal in `EuclideanSpace ℂ (I → ZMod q)`. -/
theorem orthonormal_zetaVec {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (V : Submodule (ZMod q) C)
    (s : C ⧸ V) :
    Orthonormal ℂ (zetaVec C ψ V s) := by
  classical
  rw [orthonormal_iff_ite]
  exact fun m₁ m₂ ↦ inner_zetaVec hκ V s m₁ m₂

/-- Every dual-coset basis vector `zetaVec C ψ V s m` lies in `codewordSpan C ψ`. -/
theorem zetaVec_mem_codewordSpan (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    zetaVec C ψ V s m ∈ codewordSpan C ψ :=
  zetaVecAt_mem_codewordSpan C ψ V m (Quotient.out s)

/-- Overlap `⟨ψ_c | ζ_{V, s}^M⟩` with a codeword state (`\eqref{eq: psi zeta inner product}`). -/
theorem inner_codewordState_zetaVec {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (V : Submodule (ZMod q) C) (s : C ⧸ V)
    (m : AddChar C ℂ ⧸ charAnnihilator V) (c : C) :
    ⟪WithLp.toLp 2 (codewordState ψ c.1), zetaVec C ψ V s m⟫_ℂ =
      (((Real.sqrt (etaValue C (gramEigenvalue C ψ) V m * (codewords C).card) : ℂ))⁻¹) *
        ∑ χ ∈ dualCosetFinset V m, χ (c - Quotient.out s) := by
  rw [zetaVec_def, zetaVecAt_def, inner_smul_right, inner_sum]
  have hterm : ∀ χ ∈ dualCosetFinset V m,
      ⟪WithLp.toLp 2 (codewordState ψ c.1),
        (((Real.sqrt (gramEigenvalue C ψ χ) : ℂ))⁻¹ * χ (-Quotient.out s)) •
          charVec C ψ χ⟫_ℂ =
        (((Real.sqrt (codewords C).card : ℂ))⁻¹) * χ (c - Quotient.out s) := fun χ _ ↦ by
    have hcon : ⟪WithLp.toLp 2 (codewordState ψ c.1), charVec C ψ χ⟫_ℂ =
        (Real.sqrt (gramEigenvalue C ψ χ / (codewords C).card) : ℂ) * χ c := by
      rw [← inner_conj_symm, inner_charVec_codewordState (hκ χ) c, starRingEnd_apply,
        star_mul', ← starRingEnd_apply, ← starRingEnd_apply, Complex.conj_ofReal,
        ← addChar_inv_apply_eq_conj, inv_inv]
    have hsqrt : ((Real.sqrt (gramEigenvalue C ψ χ) : ℂ))⁻¹ *
          (Real.sqrt (gramEigenvalue C ψ χ / (codewords C).card) : ℂ) =
        ((Real.sqrt (codewords C).card : ℂ))⁻¹ := by
      exact_mod_cast (by
        rw [Real.sqrt_div (hκ χ).le, div_eq_mul_inv, ← mul_assoc,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (hκ χ)).ne', one_mul] :
        (Real.sqrt (gramEigenvalue C ψ χ))⁻¹ *
            Real.sqrt (gramEigenvalue C ψ χ / (codewords C).card) =
          (Real.sqrt (codewords C).card)⁻¹)
    have hphase : χ (-Quotient.out s) * χ c = χ (c - Quotient.out s) := by
      rw [← AddChar.map_add_eq_mul, neg_add_eq_sub]
    rw [inner_smul_right, hcon, mul_mul_mul_comm, hsqrt, hphase]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc,
    inv_sqrt_mul_inv_sqrt (etaValue_gramEigenvalue_pos hκ V m).le]

/-- Outside the affine coset `affineCoset V s`, `⟨ψ_c | ζ_{V, s}^M⟩ = 0`. -/
theorem inner_codewordState_zetaVec_eq_zero_of_notMem {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    {V : Submodule (ZMod q) C} {s : C ⧸ V} (m : AddChar C ℂ ⧸ charAnnihilator V) {c : C}
    (hc : c ∉ affineCoset V s) :
    ⟪WithLp.toLp 2 (codewordState ψ c.1), zetaVec C ψ V s m⟫_ℂ = 0 := by
  have hcV : c - Quotient.out s ∉ V := fun hmem ↦ hc <| by
    rw [mem_affineCoset_iff, ← Quotient.out_eq s]
    exact (Submodule.Quotient.eq V).mpr hmem
  rw [inner_codewordState_zetaVec hκ V s m c,
    sum_dualCosetFinset_apply_eq_zero_of_notMem V m hcV, mul_zero]

/-- Squared overlap `|⟨ψ_c | ζ_{V, s}^M⟩|^2` inside and outside `affineCoset V s`. -/
theorem norm_sq_inner_codewordState_zetaVec_eq {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) (m : AddChar C ℂ ⧸ charAnnihilator V) (c : C) :
    ‖⟪WithLp.toLp 2 (codewordState ψ c.1), zetaVec C ψ V s m⟫_ℂ‖ ^ 2 =
      if c ∈ affineCoset V s then
        ((q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)) : ℕ) : ℝ) /
          (etaValue C (gramEigenvalue C ψ) V m * ((codewords C).card : ℝ))
      else 0 := by
  split_ifs with hc
  · have hcV := sub_mem_of_mem_affineCoset (mem_affineCoset_quotient_out V s) hc
    have heta : 0 ≤ etaValue C (gramEigenvalue C ψ) V m * ((codewords C).card : ℝ) :=
      mul_nonneg (etaValue_gramEigenvalue_pos hκ V m).le (Nat.cast_nonneg _)
    rw [inner_codewordState_zetaVec hκ V s m c, norm_mul, mul_pow,
      norm_sum_dualCosetFinset_apply_of_mem V m hcV, card_charAnnihilatorFinset, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt heta]
    have hpow : ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) ^ 2 =
        ((q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)) : ℕ) : ℝ) := by
      push_cast; rw [← pow_mul, mul_comm 2]
    rw [hpow, div_eq_mul_inv, mul_comm]
  · rw [inner_codewordState_zetaVec_eq_zero_of_notMem hκ m hc, norm_zero, sq, mul_zero]

/-- Trace `Tr(|ζ_{V, s}^M⟩⟨ζ_{V, s}^M| |ψ_c⟩⟨ψ_c|)` when `c ∈ affineCoset V s`. -/
theorem trace_pureStateProjector_zetaVec_mul_codewordState_of_mem
    {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) {V : Submodule (ZMod q) C} {s : C ⧸ V}
    (m : AddChar C ℂ ⧸ charAnnihilator V) {c : C} (hc : c ∈ affineCoset V s) :
    (pureStateProjector (zetaVec C ψ V s m).ofLp *
        pureStateProjector (codewordState ψ c.1)).trace =
      ((q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)) : ℕ) : ℂ) /
        ((etaValue C (gramEigenvalue C ψ) V m : ℂ) * ((codewords C).card : ℂ)) := by
  rw [trace_pureStateProjector_mul_pureStateProjector,
    norm_sq_inner_codewordState_zetaVec_eq hκ V s m c]
  simp only [hc, ↓reduceIte]; push_cast; rfl

/-- Rank-one trace overlap `Tr(|ζ_{V, s}^M⟩⟨ζ_{V, s}^M| |ψ_c⟩⟨ψ_c|) = 0` when
`c ∉ affineCoset V s`. -/
theorem trace_pureStateProjector_zetaVec_mul_codewordState_of_notMem
    {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) {V : Submodule (ZMod q) C} {s : C ⧸ V}
    (m : AddChar C ℂ ⧸ charAnnihilator V) {c : C} (hc : c ∉ affineCoset V s) :
    (pureStateProjector (zetaVec C ψ V s m).ofLp *
        pureStateProjector (codewordState ψ c.1)).trace = 0 := by
  rw [trace_pureStateProjector_mul_pureStateProjector,
    norm_sq_inner_codewordState_zetaVec_eq hκ V s m c]
  simp only [hc, ↓reduceIte, Complex.ofReal_zero]

/-- Every `zetaVec C ψ V s m` lies in `(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ`. -/
theorem zetaVec_mem_notCosetOrthogonal_inter_codewordSpan {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    zetaVec C ψ V s m ∈ (notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ := by
  refine ⟨fun u hu ↦ ?_, zetaVec_mem_codewordSpan C ψ V s m⟩
  rw [notCosetCodewordSpan_def] at hu
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun a _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
  rintro _ ⟨c, hc, rfl⟩
  exact inner_codewordState_zetaVec_eq_zero_of_notMem hκ m hc

/-- Under positive Gram eigenvalues, `(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ` has
dimension `q ^ Module.finrank (ZMod q) V`. -/
theorem finrank_notCosetOrthogonal_inter_codewordSpan {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    Module.finrank ℂ ↥((notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ) =
      q ^ Module.finrank (ZMod q) V := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let W := codewordSpan C ψ
  let Wout := notCosetCodewordSpan C ψ V s
  have hlin : LinearIndependent ℂ (fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1)) :=
    (posDef_codewordGram_iff_linearIndependent C ψ).mp
      ((posDef_codewordGram_iff_forall_gramEigenvalue_pos C ψ).mpr hκ)
  have hdimW : Module.finrank ℂ W = (codewords C).card := by
    rw [show W = codewordSpan C ψ from rfl, codewordSpan_def, finrank_span_eq_card hlin,
      codewords_def, Finset.card_univ]
  have hrange : (fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1)) '' {c : C | c ∉ affineCoset V s} =
      Set.range ((fun c : C ↦ WithLp.toLp 2 (codewordState ψ c.1)) ∘
        (Subtype.val : {c : C // c ∉ affineCoset V s} → C)) := by ext x; simp
  have hdimOut : Module.finrank ℂ Wout = ((codewords C).filter (· ∉ affineCoset V s)).card := by
    rw [show Wout = notCosetCodewordSpan C ψ V s from rfl, notCosetCodewordSpan_def, hrange,
      finrank_span_eq_card (hlin.comp Subtype.val Subtype.coe_injective), Fintype.card_subtype]
    congr 1; ext c; simp
  have hpart : (affineCoset V s).card + ((codewords C).filter (· ∉ affineCoset V s)).card =
      (codewords C).card := by
    have hfilt : (codewords C).filter (· ∈ affineCoset V s) = affineCoset V s := by ext c; simp
    simpa only [hfilt] using
      Finset.card_filter_add_card_filter_not (fun c : C ↦ c ∈ affineCoset V s) (s := codewords C)
  have hsup : Wout ⊔ (Woutᗮ ⊓ W) = W := by
    refine le_antisymm (sup_le (notCosetCodewordSpan_le_codewordSpan C ψ V s) inf_le_right) ?_
    intro x hx
    have hx1 := Wout.starProjection_apply_mem x
    have hx2 : x - Wout.starProjection x ∈ Woutᗮ ⊓ W :=
      ⟨Wout.sub_starProjection_mem_orthogonal x,
        W.sub_mem hx (notCosetCodewordSpan_le_codewordSpan C ψ V s hx1)⟩
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hx1 hx2
  have hinf : Wout ⊓ (Woutᗮ ⊓ W) = ⊥ := by
    rw [← inf_assoc, Wout.inf_orthogonal_eq_bot, bot_inf_eq]
  have hdimSum := Submodule.finrank_sup_add_finrank_inf_eq Wout (Woutᗮ ⊓ W)
  rw [hsup, hinf, finrank_bot, add_zero, hdimW, hdimOut] at hdimSum
  dsimp only [W, Wout] at hdimSum
  rw [← card_affineCoset V s]; omega

/-- Orthogonal projector resolution on `(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ`:
`∑_{M} |ζ_{V, s}^M⟩⟨ζ_{V, s}^M| = P_{W_{~V_s}^⊥ ∩ W}`. -/
theorem sum_proj_zetaVec_eq_projMatrix {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    ∑ m ∈ dualCosets V, pureStateProjector (zetaVec C ψ V s m).ofLp =
      projMatrix ((notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ) := by
  classical
  let _ : Finite (AddChar C ℂ ⧸ charAnnihilator V) :=
    Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : Fintype (AddChar C ℂ ⧸ charAnnihilator V) := Fintype.ofFinite _
  let U := (notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ
  let Uspan := Submodule.span ℂ (Set.range (zetaVec C ψ V s))
  have hle : Uspan ≤ U := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact zetaVec_mem_notCosetOrthogonal_inter_codewordSpan hκ V s m
  have hfinUspan : Module.finrank ℂ Uspan = q ^ Module.finrank (ZMod q) V := by
    rw [show Uspan = Submodule.span ℂ (Set.range (zetaVec C ψ V s)) from rfl,
      finrank_span_eq_card (orthonormal_zetaVec hκ V s).linearIndependent, ← Finset.card_univ,
      show (Finset.univ : Finset (AddChar C ℂ ⧸ charAnnihilator V)) = dualCosets V from by
        ext m; simp,
      card_dualCosets V]
  have hEq := Submodule.eq_of_le_of_finrank_eq hle
    (hfinUspan.trans (finrank_notCosetOrthogonal_inter_codewordSpan hκ V s).symm)
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun w ↦ ?_
  rw [map_sum, LinearMap.sum_apply, toEuclideanLin_projMatrix_apply,
    Finset.sum_congr rfl fun m _ ↦ toEuclideanLin_pureStateProjector_apply _ w]
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (zetaVec_mem_notCosetOrthogonal_inter_codewordSpan hκ V s m))
    fun z hz ↦ ?_
  have horth : ∀ m, ⟪w - ∑ m' ∈ dualCosets V, ⟪zetaVec C ψ V s m', w⟫_ℂ • zetaVec C ψ V s m',
        zetaVec C ψ V s m⟫_ℂ = 0 := fun m ↦ by
    rw [← inner_eq_zero_symm, inner_sub_right,
      (orthonormal_zetaVec hκ V s).inner_right_sum _ (mem_dualCosets m), sub_self]
  change z ∈ U at hz; rw [← hEq] at hz
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun a _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz
  rintro _ ⟨m, rfl⟩; exact horth m

end OrthonormalityAndSpan

/-! ### Diagonalization of POVM elements in the zeta basis (Lemma `lem: povm zeta diagonal form`) -/

section ZetaDiagonalization

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Diagonal zeta-basis coefficient `β_{V, s}(M) = Re ⟨ζ_{V, s}^M | Π_{V, s} | ζ_{V, s}^M⟩`. -/
def zetaDiagCoeff (C : TauCeti.LinearCode (ZMod q) I) (M : AffineFilteringPOVM I C)
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) (s : C ⧸ V)
    (m : AddChar C ℂ ⧸ charAnnihilator V) : ℝ :=
  RCLike.re ⟪zetaVec C ψ V s m, Matrix.toEuclideanLin (M.«Π» V s) (zetaVec C ψ V s m)⟫_ℂ

theorem zetaDiagCoeff_def (C : TauCeti.LinearCode (ZMod q) I) (M : AffineFilteringPOVM I C)
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) (s : C ⧸ V)
    (m : AddChar C ℂ ⧸ charAnnihilator V) :
    zetaDiagCoeff C M ψ V s m =
      RCLike.re ⟪zetaVec C ψ V s m, Matrix.toEuclideanLin (M.«Π» V s) (zetaVec C ψ V s m)⟫_ℂ := by
  rfl

/-- Nonnegativity of `zetaDiagCoeff` when `M.«Π» V s` is positive semidefinite. -/
theorem zetaDiagCoeff_nonneg_of_posSemidef (C : TauCeti.LinearCode (ZMod q) I)
    (M : AffineFilteringPOVM I C) (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) (s : C ⧸ V)
    (m : AddChar C ℂ ⧸ charAnnihilator V) (hM : (M.«Π» V s).PosSemidef) :
    0 ≤ zetaDiagCoeff C M ψ V s m := by
  rw [zetaDiagCoeff_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hM.re_dotProduct_nonneg _

/-- Trace representation `β_{V, s}(M) = Re Tr(Π_{V, s} |ζ_{V, s}^M⟩⟨ζ_{V, s}^M|)`. -/
theorem zetaDiagCoeff_eq_re_trace (C : TauCeti.LinearCode (ZMod q) I)
    (M : AffineFilteringPOVM I C) (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) (s : C ⧸ V)
    (m : AddChar C ℂ ⧸ charAnnihilator V) :
    zetaDiagCoeff C M ψ V s m =
      RCLike.re (M.«Π» V s * pureStateProjector (zetaVec C ψ V s m).ofLp).trace := by
  rw [zetaDiagCoeff_def, trace_mul_pureStateProjector, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rfl

/-- Matrix elements of a `V`-shift-invariant Hermitian POVM operator `M.«Π» V s` are diagonal
in the zeta basis `{|ζ_{V, s}^M⟩}`. -/
theorem inner_zetaVec_povm_zetaVec {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ} {V : Submodule (ZMod q) C} {s : C ⧸ V}
    (hX : ∀ v ∈ V, multiQuditX v.1 * M.«Π» V s * multiQuditX (-v.1) = M.«Π» V s)
    (hHerm : (M.«Π» V s).IsHermitian)
    (m₁ m₂ : AddChar C ℂ ⧸ charAnnihilator V) [Decidable (m₁ = m₂)] :
    ⟪zetaVec C ψ V s m₁, Matrix.toEuclideanLin (M.«Π» V s) (zetaVec C ψ V s m₂)⟫_ℂ =
      if m₁ = m₂ then (zetaDiagCoeff C M ψ V s m₁ : ℂ) else 0 := by
  by_cases hm : m₁ = m₂
  · subst hm
    have hconj : starRingEnd ℂ
          ⟪zetaVec C ψ V s m₁, Matrix.toEuclideanLin (M.«Π» V s) (zetaVec C ψ V s m₁)⟫_ℂ =
        ⟪zetaVec C ψ V s m₁, Matrix.toEuclideanLin (M.«Π» V s) (zetaVec C ψ V s m₁)⟫_ℂ := by
      rw [inner_conj_symm]
      exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm)
        (zetaVec C ψ V s m₁) (zetaVec C ψ V s m₁)
    have him : (⟪zetaVec C ψ V s m₁,
        Matrix.toEuclideanLin (M.«Π» V s) (zetaVec C ψ V s m₁)⟫_ℂ).im = 0 := by
      have him2 := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him2; linarith
    simp only [↓reduceIte, zetaDiagCoeff_def]; exact Complex.ext rfl (by simp [him])
  · simp only [hm, ↓reduceIte]
    rw [zetaVec_def, zetaVec_def, zetaVecAt_def, zetaVecAt_def, map_smul, inner_smul_left,
      inner_smul_right, ← mul_assoc, conj_inv_sqrt, sum_inner]
    rw [Finset.sum_eq_zero fun χ₁ hχ₁ ↦ ?_, mul_zero]
    rw [inner_smul_left, map_sum, inner_sum, Finset.sum_eq_zero fun χ₂ hχ₂ ↦ ?_, mul_zero]
    have hnot : χ₂ * χ₁⁻¹ ∉ charAnnihilator V := by
      rwa [mul_inv_mem_charAnnihilator_iff V hχ₁ hχ₂]
    rw [map_smul, inner_smul_right,
      inner_charVec_povm_charVec_eq_zero_of_notMem_charAnnihilator ψ hX hnot, mul_zero]

/-- Lemma `lem: povm zeta diagonal form`: a `V`-shift-invariant Hermitian POVM operator
`M.«Π» V s` acting on `(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ` is diagonal in
the zeta basis `{|ζ_{V, s}^M⟩}` under positive Gram eigenvalues. -/
theorem povm_eq_sum_zetaVec_of_actsOnSubspace {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ} {V : Submodule (ZMod q) C} {s : C ⧸ V}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (hX : ∀ v ∈ V, multiQuditX v.1 * M.«Π» V s * multiQuditX (-v.1) = M.«Π» V s)
    (hHerm : (M.«Π» V s).IsHermitian)
    (hact : ActsOnSubspace ((notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ) (M.«Π» V s)) :
    M.«Π» V s =
      ∑ m ∈ dualCosets V,
        (zetaDiagCoeff C M ψ V s m : ℂ) • pureStateProjector (zetaVec C ψ V s m).ofLp := by
  classical
  let U := (notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ
  rw [← (actsOnSubspace_iff_projMatrix_mul_eq U (M.«Π» V s)).mp hact]
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun w ↦ ?_
  change Matrix.toLpLin 2 2 (projMatrix U * M.«Π» V s * projMatrix U) w = _
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  change Matrix.toEuclideanLin (projMatrix U)
      (Matrix.toEuclideanLin (M.«Π» V s) (Matrix.toEuclideanLin (projMatrix U) w)) = _
  rw [show U = (notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ from rfl,
    ← sum_proj_zetaVec_eq_projMatrix hκ V s, map_sum, map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_pureStateProjector_apply]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [map_sum, inner_sum]
  have hterm : ∀ m₂ ∈ dualCosets V,
      ⟪zetaVec C ψ V s m₁,
        Matrix.toEuclideanLin (M.«Π» V s)
          (⟪zetaVec C ψ V s m₂, w⟫_ℂ • zetaVec C ψ V s m₂)⟫_ℂ =
        if m₁ = m₂ then (zetaDiagCoeff C M ψ V s m₁ : ℂ) * ⟪zetaVec C ψ V s m₁, w⟫_ℂ
        else 0 := fun m₂ _ ↦ by
    rw [map_smul, inner_smul_right, inner_zetaVec_povm_zetaVec hX hHerm m₁ m₂]
    split_ifs with h <;> simp [h, mul_comm]
  rw [Finset.sum_congr rfl hterm]; simp [smul_smul]

/-- For a coset-symmetric POVM `M` and `V ∈ properCodeSubspaces C`, the zeta-basis diagonal
coefficients `zetaDiagCoeff C M ψ V s m` are independent of the syndrome coset `s`. -/
theorem IsCosetSymmetric.zetaDiagCoeff_eq {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} (hM : IsCosetSymmetric M) {V : Submodule (ZMod q) C}
    (hV : V ∈ properCodeSubspaces C) (ψ : (I → ZMod q) → ℂ) (s₁ s₂ : C ⧸ V)
    (m : AddChar C ℂ ⧸ charAnnihilator V) :
    zetaDiagCoeff C M ψ V s₁ m = zetaDiagCoeff C M ψ V s₂ m := by
  obtain ⟨w₁, hw₁⟩ := affineCoset_nonempty V s₁
  obtain ⟨w₂, hw₂⟩ := affineCoset_nonempty V s₂
  have hPi := (isCosetSymmetric_iff M).mp hM V hV s₁ (mem_syndromeCosets s₁) s₂
    (mem_syndromeCosets s₂) w₁ hw₁ w₂ hw₂
  have hP := conj_multiQuditX_pureStateProjector_zetaVec ψ m hw₁ hw₂
  rw [zetaDiagCoeff_eq_re_trace, zetaDiagCoeff_eq_re_trace, hPi, ← hP,
    trace_conj_multiQuditX_mul_conj]

end ZetaDiagonalization

end

end Papers.arxiv_2606_07852
