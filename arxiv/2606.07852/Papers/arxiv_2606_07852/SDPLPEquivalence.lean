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
public import Papers.arxiv_2606_07852.ZetaBasis
public import TauCeti.InformationTheory.Coding.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Equivalence of the Affine Filtering SDP, Primal LPs, and Dual LP

Formalization of Sections 3.5 and 3.6 of `arXiv:2606.07852v2` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- POVM from `β` & SDP-to-LP reduction (`thm:affine usd sdp-lp equivalence`): `povmFromBeta`,
  `betaOfPOVM`, `isFeasible_povmFromBeta`, `isBetaLPFeasible_betaOfPOVM`,
  `optimalAffineFilteringSDP_eq_optimalBetaLP`.
- Rescaled `θ`-LP (`eq:theta-LP form`): `thetaOfBeta`, `betaOfTheta`,
  `optimalBetaLP_eq_optimalThetaLP`, `optimalAffineFilteringSDP_eq_optimalThetaLP`.
- Compactness attainment (`0 ≤ κ`) & optimal POVM: `exists_optimal_thetaLP`,
  `exists_optimal_betaLP`, `exists_optimal_affineFilteringPOVM`.
- Dual LP weak and strong duality: `dual_weak_duality`, `optimalThetaLP_eq_optimalDualLP`,
  `optimalBetaLP_eq_optimalDualLP`, `optimalAffineFilteringSDP_eq_optimalDualLP`,
  `exists_optimal_thetaLP_and_dualLP`.

Source: `affine_povm_lp.tex`, lines 1081–1318. Errata: None.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

open Matrix
open scoped ComplexOrder Matrix InnerProductSpace

section Helpers

private abbrev ProperIdx {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    (C : TauCeti.LinearCode (ZMod q) I) :=
  Σ V : {V : Submodule (ZMod q) C // V ∈ properCodeSubspaces C},
    AddChar C ℂ ⧸ charAnnihilator V.1

private lemma pow_nat_real_ne_zero {q : ℕ} [Fact q.Prime] (k : ℕ) : ((q ^ k : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pow_pos (Fact.out : q.Prime).pos).ne'

private lemma inv_pow_finrank_eq_div_card {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {C : TauCeti.LinearCode (ZMod q) I} {V : Submodule (ZMod q) C}
    (hV : V ∈ properCodeSubspaces C) :
    ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
        ((codewords C).card : ℝ) = (((q ^ Module.finrank (ZMod q) V : ℕ) : ℝ))⁻¹ := by
  have hcast : ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) *
      ((q ^ Module.finrank (ZMod q) V : ℕ) : ℝ) = ((codewords C).card : ℝ) := by
    exact_mod_cast (by rw [card_codewords, ← pow_add,
      Nat.sub_add_cancel (finrank_lt_of_mem_properCodeSubspaces hV).le] : _ = (codewords C).card)
  rw [← hcast, div_mul_eq_div_div, div_self (pow_nat_real_ne_zero _), one_div]

private lemma inner_toEuclideanLin_pureStateProjector {n : Type*} [Fintype n] [DecidableEq n]
    (u v : EuclideanSpace ℂ n) :
    ⟪u, Matrix.toEuclideanLin (pureStateProjector v.ofLp) u⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have hmul : Matrix.toEuclideanLin (pureStateProjector v.ofLp) u = ⟪v, u⟫_ℂ • v := by
    ext i; change (pureStateProjector v.ofLp *ᵥ u.ofLp) i = ⟪v, u⟫_ℂ * v.ofLp i
    simp only [mulVec, dotProduct, pureStateProjector_apply, mul_assoc]
    rw [← Finset.mul_sum, mul_comm (v.ofLp i), EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]; rfl
  rw [hmul, inner_smul_right, ← inner_conj_symm v u, RCLike.conj_mul]; push_cast; rfl

private lemma etaValue_pos_of_pos {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ} (hκ : ∀ χ, 0 < κ χ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) : 0 < etaValue C κ V m :=
  etaValue_def C κ V m ▸ Finset.sum_pos (fun χ _ ↦ inv_pos.mpr (hκ χ))
    (dualCosetFinset_nonempty V m)

private lemma sum_sigma_properCodeSubspaces {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {β : Type*} [AddCommMonoid β] (C : TauCeti.LinearCode (ZMod q) I)
    [∀ V : Submodule (ZMod q) C, Fintype (AddChar C ℂ ⧸ charAnnihilator V)]
    (f : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → β) :
    ∑ p : ProperIdx C, f p.1.1 p.2 = ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V, f V m := by
  rw [Fintype.sum_sigma, Finset.univ_eq_attach, Finset.sum_attach (properCodeSubspaces C)
    (fun V ↦ ∑ m : AddChar C ℂ ⧸ charAnnihilator V, f V m)]
  exact Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr (by ext m; simp) fun _ _ ↦ rfl

private lemma sum_dualChars_ite_dualCosetFinset {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {β : Type*} [AddCommMonoid β] {C : TauCeti.LinearCode (ZMod q) I}
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) (f : AddChar C ℂ → β) :
    ∑ χ ∈ dualChars C, (if χ ∈ dualCosetFinset V m then f χ else 0) =
      ∑ χ ∈ dualCosetFinset V m, f χ := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext χ; simp) fun _ _ ↦ rfl

private lemma continuous_sum_univ {ι : Type*} [Fintype ι] {α : Type*} [TopologicalSpace α]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private def properDualToTheta {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    (C : TauCeti.LinearCode (ZMod q) I) (y : ProperIdx C → ℝ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) : ℝ :=
  if hV : V ∈ properCodeSubspaces C then y ⟨⟨V, hV⟩, m⟩ else 0

private lemma properDualToTheta_pos {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {C : TauCeti.LinearCode (ZMod q) I} (y : ProperIdx C → ℝ)
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C)
    (m : AddChar C ℂ ⧸ charAnnihilator V) : properDualToTheta C y V m = y ⟨⟨V, hV⟩, m⟩ := by
  unfold properDualToTheta; rw [dite_eq_left_of_eq_true (eq_true hV)]

private lemma properDualToTheta_zero {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    (C : TauCeti.LinearCode (ZMod q) I) : properDualToTheta C 0 = fun _ _ ↦ 0 := by
  ext V m; unfold properDualToTheta; split_ifs <;> rfl

private lemma isThetaLPFeasible_properDual_ofTheta {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    {θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ}
    (hθ : IsThetaLPFeasible C κ θ) :
    IsThetaLPFeasible C κ (properDualToTheta C fun p ↦ θ p.1.1 p.2) := by
  rw [isThetaLPFeasible_def] at hθ ⊢
  refine ⟨fun V hV m hm ↦ (properDualToTheta_pos _ hV m).symm ▸ hθ.1 V hV m hm, fun χ hχ ↦ ?_⟩
  refine (Finset.sum_congr rfl fun V hV ↦ Finset.sum_congr rfl fun m _ ↦ ?_).trans_le (hθ.2 χ hχ)
  split_ifs <;> simp [properDualToTheta_pos _ hV m]

private lemma thetaLPObj_properDual_ofTheta {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]
    {C : TauCeti.LinearCode (ZMod q) I} (R : Submodule (ZMod q) C → ℝ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    thetaLPObj C R (properDualToTheta C fun p ↦ θ p.1.1 p.2) = thetaLPObj C R θ := by
  rw [thetaLPObj_def, thetaLPObj_def]
  exact Finset.sum_congr rfl fun V hV ↦ Finset.sum_congr rfl fun m _ ↦
    by rw [properDualToTheta_pos _ hV m]

end Helpers

/-! ### Section 3.5a: POVM construction from `β`-LP scalars -/

section POVMFromBeta

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Construct an affine filtering POVM from dual-coset scalar variables `β`. -/
def povmFromBeta (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    AffineFilteringPOVM I C where
  «Π» V s := ∑ m ∈ dualCosets V, (β V m : ℂ) • pureStateProjector (zetaVec C ψ V s m).ofLp
  «Π_e» := 1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, ∑ m ∈ dualCosets V,
    (β V m : ℂ) • pureStateProjector (zetaVec C ψ V s m).ofLp

theorem povmFromBeta_def (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    povmFromBeta C ψ β = ⟨fun V s ↦ ∑ m ∈ dualCosets V, (β V m : ℂ) •
      pureStateProjector (zetaVec C ψ V s m).ofLp, 1 - ∑ V ∈ properCodeSubspaces C,
      ∑ s ∈ syndromeCosets V, ∑ m ∈ dualCosets V,
      (β V m : ℂ) • pureStateProjector (zetaVec C ψ V s m).ofLp⟩ := by rfl

@[simp, grind =]
theorem «povmFromBeta_Π» (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) : (povmFromBeta C ψ β).«Π» V s =
      ∑ m ∈ dualCosets V, (β V m : ℂ) • pureStateProjector (zetaVec C ψ V s m).ofLp := by rfl

@[simp, grind =]
theorem «povmFromBeta_Π_e» (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    (povmFromBeta C ψ β).«Π_e» =
      1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
        (povmFromBeta C ψ β).«Π» V s := by rfl

/-- Any POVM constructed from `β` via `povmFromBeta` is coset-symmetric. -/
theorem isCosetSymmetric_povmFromBeta (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    IsCosetSymmetric (povmFromBeta C ψ β) := by
  rw [isCosetSymmetric_iff]; intro V _ s₁ _ s₂ _ w₁ hw₁ w₂ hw₂
  simp only [«povmFromBeta_Π», Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact Finset.sum_congr rfl fun m _ ↦
    congrArg ((β V m : ℂ) • ·) (conj_multiQuditX_pureStateProjector_zetaVec ψ m hw₁ hw₂).symm

private lemma actsOnSubspace_povmFromBeta_of_mem {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} {U : Submodule ℂ (EuclideanSpace ℂ (I → ZMod q))}
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) (hmem : ∀ m, zetaVec C ψ V s m ∈ U) :
    ActsOnSubspace U ((povmFromBeta C ψ β).«Π» V s) := by
  rw [actsOnSubspace_iff_projMatrix_mul_eq, «povmFromBeta_Π», Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, projMatrix_mul_pureStateProjector_mul_of_mem (hmem m)]

/-- Every conclusive element `(povmFromBeta C ψ β).«Π» V s` acts on `codewordSpan C ψ`. -/
theorem actsOnSubspace_codewordSpan_povmFromBeta (C : TauCeti.LinearCode (ZMod q) I)
    (ψ : (I → ZMod q) → ℂ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    ActsOnSubspace (codewordSpan C ψ) ((povmFromBeta C ψ β).«Π» V s) :=
  actsOnSubspace_povmFromBeta_of_mem β V s (fun m ↦ zetaVec_mem_codewordSpan C ψ V s m)

/-- Under positive Gram eigenvalues, every `(povmFromBeta C ψ β).«Π» V s` acts on both
`codewordSpan C ψ` and `(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ`. -/
theorem actsOnSubspace_povmFromBeta {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    ActsOnSubspace (codewordSpan C ψ) ((povmFromBeta C ψ β).«Π» V s) ∧
      ActsOnSubspace ((notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ)
        ((povmFromBeta C ψ β).«Π» V s) :=
  ⟨actsOnSubspace_codewordSpan_povmFromBeta C ψ β V s, actsOnSubspace_povmFromBeta_of_mem β V s
    (fun m ↦ zetaVec_mem_notCosetOrthogonal_inter_codewordSpan hκ V s m)⟩

/-- Explicit formula for `charDiagCoeff` of `povmFromBeta C ψ β` in terms of `β` (`Eq. (1162)`). -/
theorem charDiagCoeff_povmFromBeta {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (χ : AddChar C ℂ) :
    charDiagCoeff C (povmFromBeta C ψ β) ψ V χ =
      ∑ m ∈ dualCosets V, if χ ∈ dualCosetFinset V m then
          β V m * ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
            (etaValue C (gramEigenvalue C ψ) V m * gramEigenvalue C ψ χ)
        else 0 := by
  rw [charDiagCoeff_def, AffineFilteringPOVM.subspaceOp_def]
  simp only [«povmFromBeta_Π», map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    inner_sum, inner_smul_right, inner_toEuclideanLin_pureStateProjector]
  have hre : ∀ s m, RCLike.re ((β V m : ℂ) *
      ((‖⟪charVec C ψ χ, zetaVec C ψ V s m⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
      β V m * ‖⟪charVec C ψ χ, zetaVec C ψ V s m⟫_ℂ‖ ^ 2 := fun s m ↦ by
    rw [← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
  simp_rw [hre, norm_sq_inner_charVec_zetaVec hκ V _ _ χ]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_syndromeCosets V]
  split_ifs <;> [ (rw [div_eq_mul_inv]; ring); simp ]

/-- Feasibility of `povmFromBeta C ψ β` from `β`-LP feasibility under positive Gram eigenvalues. -/
theorem isFeasible_povmFromBeta {C : TauCeti.LinearCode (ZMod q) I} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    {β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ}
    (hβ : IsBetaLPFeasible C (gramEigenvalue C ψ) β) :
    (povmFromBeta C ψ β).IsFeasible ψ := by
  rw [isBetaLPFeasible_def] at hβ; let M := povmFromBeta C ψ β
  have hpsd_el : ∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V, (M.«Π» V s).PosSemidef := by
    intro V hV s _
    have hsum : M.«Π» V s = ∑ m ∈ dualCosets V,
        (β V m : ℝ) • pureStateProjector (zetaVec C ψ V s m).ofLp := by
      rw [show M.«Π» V s = (povmFromBeta C ψ β).«Π» V s from rfl, «povmFromBeta_Π»]
      exact Finset.sum_congr rfl fun m _ ↦ (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    rw [hsum]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero
      fun m hm ↦ (posSemidef_pureStateProjector _).smul (hβ.1 V hV m hm)
  refine ⟨fun V _ s _ c hc ↦ ?_, by rw [«povmFromBeta_Π_e», add_sub_cancel], hpsd_el, ?_⟩
  · rw [«povmFromBeta_Π», Finset.sum_mul, trace_sum]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [Matrix.smul_mul, trace_smul,
        trace_pureStateProjector_zetaVec_mul_codewordState_of_notMem hκ m hc, smul_zero]
  · have hsub_diag : ∀ V ∈ properCodeSubspaces C, M.subspaceOp V = ∑ χ ∈ dualChars C,
        (charDiagCoeff C M ψ V χ : ℂ) • pureStateProjector (charVec C ψ χ).ofLp := fun V hV ↦
      subspaceOp_eq_sum_charVec_of_actsOnSubspace hκ
        ((isCosetSymmetric_povmFromBeta C ψ β).conj_multiQuditX_subspaceOp hV)
        ((by
          rw [AffineFilteringPOVM.subspaceOp_def]
          exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ a b ↦ a.add b) PosSemidef.zero
            fun s hs ↦ hpsd_el V hV s hs : (M.subspaceOp V).PosSemidef).isHermitian)
        ((actsOnSubspace_iff_projMatrix_mul_eq _ _).mpr <| by
          rw [AffineFilteringPOVM.subspaceOp_def, Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ (actsOnSubspace_iff_projMatrix_mul_eq _ _).mp
            (actsOnSubspace_codewordSpan_povmFromBeta C ψ β V s))
    have hcomp_er : M.«Π_e» = (1 - projMatrix (codewordSpan C ψ)) + ∑ χ ∈ dualChars C,
        ((1 - ∑ V ∈ properCodeSubspaces C, charDiagCoeff C M ψ V χ : ℝ) : ℂ) •
          pureStateProjector (charVec C ψ χ).ofLp := by
      rw [«povmFromBeta_Π_e», show 1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
          M.«Π» V s = (1 - projMatrix (codewordSpan C ψ)) +
          (projMatrix (codewordSpan C ψ) - ∑ V ∈ properCodeSubspaces C, M.subspaceOp V) from by
        simp only [AffineFilteringPOVM.subspaceOp_def]; abel]
      congr 1; rw [Finset.sum_congr rfl hsub_diag, Finset.sum_comm,
        ← sum_proj_charVec_eq_projMatrix_codewordSpan hκ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      nth_rw 1 [← one_smul ℂ (pureStateProjector (charVec C ψ χ).ofLp)]
      rw [← Finset.sum_smul, ← sub_smul]; push_cast; rfl
    rw [hcomp_er]; refine (posSemidef_one_sub_projMatrix (codewordSpan C ψ)).add
      (Finset.sum_induction _ Matrix.PosSemidef (fun _ _ a b ↦ a.add b) PosSemidef.zero
        fun χ hχ ↦ ?_)
    rw [Complex.coe_smul]; refine (posSemidef_pureStateProjector _).smul (sub_nonneg.mpr ?_)
    dsimp only [M]; simp_rw [charDiagCoeff_povmFromBeta hκ]; exact hβ.2 χ hχ

/-- The SDP objective of `povmFromBeta C ψ β` equals `betaLPObj C (gramEigenvalue C ψ) R β`. -/
theorem affineFilteringSDPObj_povmFromBeta {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (R : Submodule (ZMod q) C → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    affineFilteringSDPObj C ψ R (povmFromBeta C ψ β) = betaLPObj C (gramEigenvalue C ψ) R β := by
  classical
  rw [(isCosetSymmetric_povmFromBeta C ψ β).affineFilteringSDPObj_eq_sum_subspaceOp_zero,
    betaLPObj_def]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [AffineFilteringPOVM.subspaceOp_def, Finset.sum_mul, trace_sum, map_sum, Finset.sum_mul]
  have hs0 : ∀ s ∈ syndromeCosets V, RCLike.re ((povmFromBeta C ψ β).«Π» V s *
      pureStateProjector (codewordState ψ 0)).trace * R V = if s = 0 then ∑ m ∈ dualCosets V,
      β V m * (((q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)) : ℕ) : ℝ) /
        (etaValue C (gramEigenvalue C ψ) V m * ((codewords C).card : ℝ))) * R V else 0 :=
    fun s _ ↦ by
      rw [«povmFromBeta_Π», Finset.sum_mul, trace_sum, map_sum, Finset.sum_mul]
      split_ifs with hs
      · subst hs; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Matrix.smul_mul, trace_smul, smul_eq_mul, show (0 : I → ZMod q) = (0 : C).1 from rfl,
          trace_pureStateProjector_zetaVec_mul_codewordState_of_mem hκ m
            (mem_affineCoset_zero_iff.mpr V.zero_mem), ← Complex.ofReal_natCast
            (q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V))),
          ← Complex.ofReal_natCast (codewords C).card, ← Complex.ofReal_mul (etaValue _ _ _ _),
          ← Complex.ofReal_div, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
      · exact Finset.sum_eq_zero fun m _ ↦ by
          rw [Matrix.smul_mul, trace_smul, show (0 : I → ZMod q) = (0 : C).1 from rfl,
            trace_pureStateProjector_zetaVec_mul_codewordState_of_notMem hκ m
              (fun hm ↦ hs (mem_affineCoset_iff.mp hm).symm), smul_zero, map_zero, zero_mul]
  rw [Finset.sum_congr rfl hs0, Finset.sum_ite_eq']; simp only [mem_syndromeCosets, ↓reduceIte]

end POVMFromBeta

/-! ### Section 3.5b: SDP-to-LP reduction and optimal value equivalence -/

section SDPToLP

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]

/-- Extract the scalar `β_V(M) = zetaDiagCoeff C M ψ V 0 M` from an affine filtering POVM `M`. -/
def betaOfPOVM (C : TauCeti.LinearCode (ZMod q) I) (M : AffineFilteringPOVM I C)
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C)
    (m : AddChar C ℂ ⧸ charAnnihilator V) : ℝ := zetaDiagCoeff C M ψ V 0 m

theorem betaOfPOVM_def (C : TauCeti.LinearCode (ZMod q) I) (M : AffineFilteringPOVM I C)
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C)
    (m : AddChar C ℂ ⧸ charAnnihilator V) :
    betaOfPOVM C M ψ V m = zetaDiagCoeff C M ψ V 0 m := by rfl

/-- Any feasible, coset-symmetric POVM acting on
`(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ` induces a feasible `β`-LP point with the same
objective (`thm:affine usd sdp-lp equivalence`). -/
theorem isBetaLPFeasible_betaOfPOVM {C : TauCeti.LinearCode (ZMod q) I}
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (hM : M.IsFeasible ψ)
    (hM_symm : IsCosetSymmetric M)
    (hact : ∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V,
      ActsOnSubspace ((notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ) (M.«Π» V s))
    (R : Submodule (ZMod q) C → ℝ) :
    IsBetaLPFeasible C (gramEigenvalue C ψ) (betaOfPOVM C M ψ) ∧
      affineFilteringSDPObj C ψ R M = betaLPObj C (gramEigenvalue C ψ) R (betaOfPOVM C M ψ) := by
  let β := betaOfPOVM C M ψ
  have hPi : ∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V,
      M.«Π» V s = (povmFromBeta C ψ β).«Π» V s := fun V hV s hs ↦ by
    rw [povm_eq_sum_zetaVec_of_actsOnSubspace hκ
      (fun _ hv ↦ hM_symm.conj_multiQuditX_mem_subspace hV s hv)
      (hM.posSemidef V hV s hs).isHermitian (hact V hV s hs), «povmFromBeta_Π»]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [hM_symm.zetaDiagCoeff_eq hV ψ s 0 m, ← betaOfPOVM_def C M ψ V m]
  rw [isBetaLPFeasible_def]
  refine ⟨⟨fun V hV m _ ↦ zetaDiagCoeff_nonneg_of_posSemidef C M ψ V 0 m
      (hM.posSemidef V hV 0 (mem_syndromeCosets 0)), fun χ _ ↦ ?_⟩, ?_⟩
  · have hsum : (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
        if χ ∈ dualCosetFinset V m then
          β V m * ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
            (etaValue C (gramEigenvalue C ψ) V m * gramEigenvalue C ψ χ)
        else 0) = ∑ V ∈ properCodeSubspaces C, charDiagCoeff C M ψ V χ :=
      Finset.sum_congr rfl fun V hV ↦ by
        rw [← charDiagCoeff_povmFromBeta hκ β V χ, charDiagCoeff_def, charDiagCoeff_def,
          AffineFilteringPOVM.subspaceOp_def, AffineFilteringPOVM.subspaceOp_def,
          Finset.sum_congr rfl fun s hs ↦ (hPi V hV s hs).symm]
    exact hsum ▸ sum_charDiagCoeff_le_one hM χ
  · rw [← affineFilteringSDPObj_povmFromBeta hκ R β, affineFilteringSDPObj_def,
      affineFilteringSDPObj_def]
    congr 1; exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun V hV ↦
      Finset.sum_congr rfl fun s hs ↦ by rw [hPi V hV s hs]

/-- Theorem `thm:affine usd sdp-lp equivalence`: under positive Gram eigenvalues, the optimal
affine filtering SDP value equals the optimal `β`-LP value. -/
theorem optimalAffineFilteringSDP_eq_optimalBetaLP {C : TauCeti.LinearCode (ZMod q) I}
    {ψ : (I → ZMod q) → ℂ} (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ)
    (R : Submodule (ZMod q) C → ℝ) :
    optimalAffineFilteringSDP C ψ R = optimalBetaLP C (gramEigenvalue C ψ) R := by
  rw [optimalAffineFilteringSDP_def, optimalBetaLP_def]; congr 1; ext x
  refine ⟨?_, fun ⟨β, hβ, hx⟩ ↦ ⟨povmFromBeta C ψ β, isFeasible_povmFromBeta hκ hβ,
    (affineFilteringSDPObj_povmFromBeta hκ R β).trans hx⟩⟩
  rintro ⟨M, hM, rfl⟩
  obtain ⟨M', hM', hsymm, hact, hobj⟩ :=
    exists_isCosetSymmetric_actsOnSubspace_notCoset_eq_sdpObj R hM
  obtain ⟨hβ, hobj'⟩ := isBetaLPFeasible_betaOfPOVM hκ hM' hsymm hact R
  exact ⟨betaOfPOVM C M' ψ, hβ, hobj'.symm.trans hobj⟩

end SDPToLP

/-! ### Section 3.5c: Equivalence between the `β`-LP and `θ`-LP (`eq:theta-LP form`) -/

section BetaThetaEquivalence

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

/-- Change of variables `θ_V(M) = β_V(M) * q^{dim C - dim V} / η_V(M)` (`eq:theta-LP form`). -/
def thetaOfBeta (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) : ℝ :=
  β V m * ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
    etaValue C κ V m

theorem thetaOfBeta_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    thetaOfBeta C κ β V m = β V m *
      ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
        etaValue C κ V m := by rfl

/-- Inverse change of variables `β_V(M) = θ_V(M) * η_V(M) / q^{dim C - dim V}`. -/
def betaOfTheta (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) : ℝ :=
  θ V m * etaValue C κ V m /
    ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ)

theorem betaOfTheta_def (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ)
    (V : Submodule (ZMod q) C) (m : AddChar C ℂ ⧸ charAnnihilator V) :
    betaOfTheta C κ θ V m = θ V m * etaValue C κ V m /
      ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) := by rfl

/-- Right-inverse identity `thetaOfBeta C κ (betaOfTheta C κ θ) = θ` when `∀ χ, 0 < κ χ`. -/
theorem thetaOfBeta_betaOfTheta {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    thetaOfBeta C κ (betaOfTheta C κ θ) = θ := by
  ext V m; have he := (etaValue_pos_of_pos hκ V m).ne'; have hp := pow_nat_real_ne_zero (q := q)
    (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)
  rw [thetaOfBeta_def, betaOfTheta_def]; field_simp

/-- Left-inverse identity `betaOfTheta C κ (thetaOfBeta C κ β) = β` when `∀ χ, 0 < κ χ`. -/
theorem betaOfTheta_thetaOfBeta {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    betaOfTheta C κ (thetaOfBeta C κ β) = β := by
  ext V m; have he := (etaValue_pos_of_pos hκ V m).ne'; have hp := pow_nat_real_ne_zero (q := q)
    (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)
  rw [betaOfTheta_def, thetaOfBeta_def]; field_simp

/-- Feasibility equivalence `IsThetaLPFeasible C κ (thetaOfBeta C κ β) ↔ IsBetaLPFeasible C κ β`. -/
theorem isThetaLPFeasible_thetaOfBeta_iff {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    IsThetaLPFeasible C κ (thetaOfBeta C κ β) ↔ IsBetaLPFeasible C κ β := by
  rw [isThetaLPFeasible_def, isBetaLPFeasible_def]
  refine and_congr (forall₂_congr fun V _ ↦ forall₂_congr fun m _ ↦ ?_)
    (forall₂_congr fun χ _ ↦ ?_)
  · have he := etaValue_pos_of_pos hκ V m
    have hp : (0 : ℝ) < ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) :=
      by exact_mod_cast Nat.pow_pos (Fact.out : q.Prime).pos
    rw [thetaOfBeta_def, div_nonneg_iff]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ (mul_nonneg_iff_of_pos_right hp).mp h1)
        (fun ⟨_, h2⟩ ↦ absurd he h2.not_gt), fun h ↦ Or.inl ⟨mul_nonneg h hp.le, he.le⟩⟩
  · have hdiv : (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
        if χ ∈ dualCosetFinset V m then
          β V m * ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
            (etaValue C κ V m * κ χ)
        else 0) = (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          if χ ∈ dualCosetFinset V m then thetaOfBeta C κ β V m else 0) / κ χ := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun V _ ↦ ?_; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp [thetaOfBeta_def, div_div]
    rw [hdiv, div_le_one (hκ χ)]

/-- Objective preservation `thetaLPObj C R (thetaOfBeta C κ β) = betaLPObj C κ R β`. -/
theorem thetaLPObj_thetaOfBeta {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ) (R : Submodule (ZMod q) C → ℝ)
    (β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    thetaLPObj C R (thetaOfBeta C κ β) = betaLPObj C κ R β := by
  rw [thetaLPObj_def, betaLPObj_def]
  refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have he := (etaValue_pos_of_pos hκ V m).ne'
  have hc : ((codewords C).card : ℝ) ≠ 0 := by rw [card_codewords]; exact pow_nat_real_ne_zero _
  have hp : ((q ^ (2 * (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V)) : ℕ) : ℝ) =
      ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) *
        ((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) := by
    push_cast; rw [← pow_add, two_mul]
  rw [thetaOfBeta_def, hp]; field_simp

/-- Feasibility equivalence `IsBetaLPFeasible C κ (betaOfTheta C κ θ) ↔ IsThetaLPFeasible C κ θ`. -/
theorem isBetaLPFeasible_betaOfTheta_iff {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    IsBetaLPFeasible C κ (betaOfTheta C κ θ) ↔ IsThetaLPFeasible C κ θ := by
  rw [← isThetaLPFeasible_thetaOfBeta_iff hκ, thetaOfBeta_betaOfTheta hκ]

/-- Objective preservation `betaLPObj C κ R (betaOfTheta C κ θ) = thetaLPObj C R θ`. -/
theorem betaLPObj_betaOfTheta {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ) (R : Submodule (ZMod q) C → ℝ)
    (θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ) :
    betaLPObj C κ R (betaOfTheta C κ θ) = thetaLPObj C R θ := by
  rw [← thetaLPObj_thetaOfBeta hκ R, thetaOfBeta_betaOfTheta hκ]

/-- Equality of optimal `β`-LP and `θ`-LP values when `∀ χ, 0 < κ χ`. -/
theorem optimalBetaLP_eq_optimalThetaLP {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ) (R : Submodule (ZMod q) C → ℝ) :
    optimalBetaLP C κ R = optimalThetaLP C κ R := by
  rw [optimalBetaLP_def, optimalThetaLP_def]; congr 1; ext x
  exact ⟨fun ⟨β, hβ, hx⟩ ↦ ⟨thetaOfBeta C κ β, (isThetaLPFeasible_thetaOfBeta_iff hκ β).mpr hβ,
      (thetaLPObj_thetaOfBeta hκ R β).trans hx⟩,
    fun ⟨θ, hθ, hx⟩ ↦ ⟨betaOfTheta C κ θ, (isBetaLPFeasible_betaOfTheta_iff hκ θ).mpr hθ,
      (betaLPObj_betaOfTheta hκ R θ).trans hx⟩⟩

/-- Equality of the optimal affine filtering SDP value and the optimal `θ`-LP value. -/
theorem optimalAffineFilteringSDP_eq_optimalThetaLP {I' : Type*} [Fintype I'] [DecidableEq I']
    {C : TauCeti.LinearCode (ZMod q) I'} {ψ : (I' → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (R : Submodule (ZMod q) C → ℝ) :
    optimalAffineFilteringSDP C ψ R = optimalThetaLP C (gramEigenvalue C ψ) R := by
  rw [optimalAffineFilteringSDP_eq_optimalBetaLP hκ R, optimalBetaLP_eq_optimalThetaLP hκ R]

end BetaThetaEquivalence

/-! ### Compactness attainment for `θ`-LP (`0 ≤ κ`), `β`-LP, and optimal POVM construction -/

section Attainment

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

/-- The zero `θ`-assignment is feasible whenever `∀ χ, 0 ≤ κ χ`. -/
theorem isThetaLPFeasible_zero (C : TauCeti.LinearCode (ZMod q) I) {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 ≤ κ χ) : IsThetaLPFeasible C κ (fun _ _ ↦ 0) :=
  (isThetaLPFeasible_def C κ _).mpr ⟨fun _ _ _ _ ↦ le_rfl, fun χ _ ↦ by simpa using hκ χ⟩

/-- The zero `β`-assignment is always feasible for the `β`-LP. -/
theorem isBetaLPFeasible_zero (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ) :
    IsBetaLPFeasible C κ (fun _ _ ↦ 0) :=
  (isBetaLPFeasible_def C κ _).mpr ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩

private lemma sum_theta_le_sum_kappa_of_isThetaLPFeasible {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ}
    {θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ}
    (hθ : IsThetaLPFeasible C κ θ) :
    ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V, θ V m ≤ ∑ χ ∈ dualChars C, κ χ := by
  rw [isThetaLPFeasible_def] at hθ
  calc ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V, θ V m
      ≤ ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          ∑ χ ∈ dualChars C, (if χ ∈ dualCosetFinset V m then θ V m else 0) :=
        Finset.sum_le_sum fun V hV ↦ Finset.sum_le_sum fun m hm ↦ by
          rw [sum_dualChars_ite_dualCosetFinset V m, Finset.sum_const, nsmul_eq_mul]
          exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
            (Nat.one_le_cast.mpr (Finset.card_pos.mpr (dualCosetFinset_nonempty V m)))
            (hθ.1 V hV m hm))
    _ = ∑ χ ∈ dualChars C, ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          (if χ ∈ dualCosetFinset V m then θ V m else 0) := by
        simp_rw [Finset.sum_comm (s := dualCosets _)]; exact Finset.sum_comm
    _ ≤ ∑ χ ∈ dualChars C, κ χ := Finset.sum_le_sum fun χ hχ ↦ hθ.2 χ hχ

/-- Explicit upper bound on `thetaLPObj C R θ` for every `θ`-LP feasible point. -/
theorem thetaLPObj_le_of_isThetaLPFeasible {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (R : Submodule (ZMod q) C → ℝ)
    {θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ}
    (hθ : IsThetaLPFeasible C κ θ) :
    thetaLPObj C R θ ≤
      (∑ χ ∈ dualChars C, κ χ) * ∑ V ∈ properCodeSubspaces C, max (R V) 0 := by
  have hθ' := (isThetaLPFeasible_def C κ θ).mp hθ
  let Rmax : ℝ := ∑ V ∈ properCodeSubspaces C, max (R V) 0
  have hRmax : 0 ≤ Rmax := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  calc thetaLPObj C R θ
      ≤ ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V, θ V m * Rmax := by
        rw [thetaLPObj_def]; refine Finset.sum_le_sum fun V hV ↦ Finset.sum_le_sum fun m hm ↦ ?_
        rw [inv_pow_finrank_eq_div_card hV]
        have hinv : (((q ^ Module.finrank (ZMod q) V : ℕ) : ℝ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow _ q (Fact.out : q.Prime).pos)
        exact (mul_le_mul_of_nonneg_left ((le_max_left _ 0).trans (Finset.single_le_sum
          (fun V' _ ↦ le_max_right (R V') 0) hV)) (mul_nonneg (hθ'.1 V hV m hm)
          (by positivity))).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv
          (hθ'.1 V hV m hm)) hRmax).trans_eq (by rw [mul_one]))
    _ = (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V, θ V m) * Rmax := by
        simp_rw [← Finset.sum_mul]
    _ ≤ (∑ χ ∈ dualChars C, κ χ) * Rmax :=
        mul_le_mul_of_nonneg_right (sum_theta_le_sum_kappa_of_isThetaLPFeasible hθ) hRmax

/-- The image of `thetaLPObj C R` over feasible `θ`-LP points is bounded above. -/
theorem bddAbove_image_thetaLPObj (C : TauCeti.LinearCode (ZMod q) I) (κ : AddChar C ℂ → ℝ)
    (R : Submodule (ZMod q) C → ℝ) :
    BddAbove (thetaLPObj C R '' {θ | IsThetaLPFeasible C κ θ}) :=
  ⟨(∑ χ ∈ dualChars C, κ χ) * ∑ V ∈ properCodeSubspaces C, max (R V) 0,
    by rintro _ ⟨θ, hθ, rfl⟩; exact thetaLPObj_le_of_isThetaLPFeasible R hθ⟩

/-- Attainment of `optimalThetaLP` for arbitrary nonnegative spectra `0 ≤ κ` via compactness of
the restricted finite-dimensional feasible polytope (`IsCompact.exists_isMaxOn`). -/
theorem exists_optimal_thetaLP {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 ≤ κ χ) (R : Submodule (ZMod q) C → ℝ) :
    ∃ θ, IsThetaLPFeasible C κ θ ∧ thetaLPObj C R θ = optimalThetaLP C κ R := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (AddChar C ℂ) := Fintype.ofFinite (AddChar C ℂ)
  let _ : ∀ V : Submodule (ZMod q) C, Finite (AddChar C ℂ ⧸ charAnnihilator V) :=
    fun _ ↦ Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : ∀ V : Submodule (ZMod q) C, Fintype (AddChar C ℂ ⧸ charAnnihilator V) :=
    fun _ ↦ Fintype.ofFinite _
  let S : Set (ProperIdx C → ℝ) := {x | IsThetaLPFeasible C κ (properDualToTheta C x)}
  have hS_sub : S ⊆ Set.univ.pi fun _ ↦ Set.Icc 0 (∑ χ ∈ dualChars C, κ χ) := fun x hx p _ ↦ by
    have hx' := (isThetaLPFeasible_def C κ (properDualToTheta C x)).mp hx
    have h0 : 0 ≤ x p := by
      simpa only [properDualToTheta_pos _ p.1.2] using
        hx'.1 p.1.1 p.1.2 p.2 (mem_dualCosets p.2)
    have hle : x p ≤ ∑ χ ∈ dualChars C, κ χ :=
      ((properDualToTheta_pos x p.1.2 p.2).symm.le.trans
        ((Finset.single_le_sum (fun m hm ↦ hx'.1 p.1.1 p.1.2 m hm) (mem_dualCosets p.2)).trans
          (Finset.single_le_sum (fun V hV ↦ Finset.sum_nonneg fun m hm ↦ hx'.1 V hV m hm)
            p.1.2))).trans (sum_theta_le_sum_kappa_of_isThetaLPFeasible hx)
    exact ⟨h0, hle⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S = (⋂ p : ProperIdx C, {x : ProperIdx C → ℝ | 0 ≤ x p}) ∩
        (⋂ χ ∈ dualChars C, {x : ProperIdx C → ℝ |
          (∑ p : ProperIdx C, if χ ∈ dualCosetFinset p.1.1 p.2 then x p else 0) ≤ κ χ}) := by
      ext x
      simp only [S, Set.mem_ofPred_eq, isThetaLPFeasible_def, Set.mem_inter_iff, Set.mem_iInter]
      have hsum : ∀ χ : AddChar C ℂ,
          (∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
            if χ ∈ dualCosetFinset V m then properDualToTheta C x V m else 0) =
          ∑ p : ProperIdx C, if χ ∈ dualCosetFinset p.1.1 p.2 then x p else 0 := fun χ ↦ by
        rw [← sum_sigma_properCodeSubspaces C
          (fun V m ↦ if χ ∈ dualCosetFinset V m then properDualToTheta C x V m else 0)]
        exact Finset.sum_congr rfl fun p _ ↦ by simp only [properDualToTheta_pos _ p.1.2]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun p ↦ by
          simpa only [properDualToTheta_pos _ p.1.2] using h1 p.1.1 p.1.2 p.2 (mem_dualCosets p.2),
          fun χ hχ ↦ hsum χ ▸ h2 χ hχ⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun V hV m _ ↦ (properDualToTheta_pos _ hV m).symm ▸ h1 ⟨⟨V, hV⟩, m⟩,
          fun χ hχ ↦ (hsum χ).symm ▸ h2 χ hχ⟩⟩
    rw [hS_eq]
    refine (isClosed_iInter fun p ↦ isClosed_Ici.preimage (continuous_apply p)).inter
      (isClosed_biInter fun χ _ ↦ IsClosed.preimage (continuous_sum_univ fun p ↦ ?_) isClosed_Iic)
    by_cases hm : χ ∈ dualCosetFinset p.1.1 p.2
    · simp only [hm, ↓reduceIte]; exact continuous_apply p
    · simp only [hm, ↓reduceIte]; exact continuous_const
  let f (x : ProperIdx C → ℝ) : ℝ := thetaLPObj C R (properDualToTheta C x)
  have hf_cont : Continuous f := by
    have hf_eq : f = fun x ↦ ∑ p : ProperIdx C, x p *
        (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) p.1.1) : ℕ) : ℝ) /
          ((codewords C).card : ℝ)) * R p.1.1 := by
      ext x; dsimp only [f]
      rw [thetaLPObj_def, ← sum_sigma_properCodeSubspaces C (fun V m ↦ properDualToTheta C x V m *
        (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
          ((codewords C).card : ℝ)) * R V)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [properDualToTheta_pos _ p.1.2]
    rw [hf_eq]; refine continuous_sum_univ fun p ↦ ?_
    exact ((continuous_apply p).mul continuous_const).mul continuous_const
  obtain ⟨x₀, hx₀, hmax⟩ := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hS_closed hS_sub).exists_isMaxOn ⟨0, by
      simpa only [S, Set.mem_ofPred_eq, properDualToTheta_zero] using isThetaLPFeasible_zero C hκ⟩
    hf_cont.continuousOn
  have hgreat : IsGreatest (thetaLPObj C R '' {θ | IsThetaLPFeasible C κ θ})
      (thetaLPObj C R (properDualToTheta C x₀)) := by
    refine ⟨⟨properDualToTheta C x₀, hx₀, rfl⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩; rw [← thetaLPObj_properDual_ofTheta R θ]
    exact hmax (isThetaLPFeasible_properDual_ofTheta hθ)
  refine ⟨properDualToTheta C x₀, hx₀, ?_⟩
  rw [optimalThetaLP_def, hgreat.csSup_eq]

/-- Attainment of `optimalBetaLP` when `∀ χ, 0 < κ χ`. -/
theorem exists_optimal_betaLP {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ) (R : Submodule (ZMod q) C → ℝ) :
    ∃ β, IsBetaLPFeasible C κ β ∧ betaLPObj C κ R β = optimalBetaLP C κ R := by
  obtain ⟨θ, hθ, hopt⟩ := exists_optimal_thetaLP (fun χ ↦ (hκ χ).le) R
  exact ⟨betaOfTheta C κ θ, (isBetaLPFeasible_betaOfTheta_iff hκ θ).mpr hθ,
    by rw [betaLPObj_betaOfTheta hκ R θ, hopt, optimalBetaLP_eq_optimalThetaLP hκ R]⟩

/-- Constructive optimality: given any `β` attaining `optimalBetaLP`, `povmFromBeta C ψ β` is a
feasible, coset-symmetric affine filtering POVM acting on
`(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ` and attaining
`optimalAffineFilteringSDP C ψ R`. -/
theorem povmFromBeta_attains_optimalAffineFilteringSDP {I' : Type*} [Fintype I'] [DecidableEq I']
    {C : TauCeti.LinearCode (ZMod q) I'} {ψ : (I' → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (R : Submodule (ZMod q) C → ℝ)
    {β : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ}
    (hβ : IsBetaLPFeasible C (gramEigenvalue C ψ) β)
    (hopt : betaLPObj C (gramEigenvalue C ψ) R β = optimalBetaLP C (gramEigenvalue C ψ) R) :
    (povmFromBeta C ψ β).IsFeasible ψ ∧ IsCosetSymmetric (povmFromBeta C ψ β) ∧
      (∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V,
        ActsOnSubspace ((notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ)
          ((povmFromBeta C ψ β).«Π» V s)) ∧
      affineFilteringSDPObj C ψ R (povmFromBeta C ψ β) = optimalAffineFilteringSDP C ψ R :=
  ⟨isFeasible_povmFromBeta hκ hβ, isCosetSymmetric_povmFromBeta C ψ β,
    fun V _ s _ ↦ (actsOnSubspace_povmFromBeta hκ β V s).2, by
      rw [affineFilteringSDPObj_povmFromBeta hκ R β, hopt,
        optimalAffineFilteringSDP_eq_optimalBetaLP hκ R]⟩

/-- Existence of an optimal feasible, coset-symmetric affine filtering POVM acting on
`(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ` when `∀ χ, 0 < gramEigenvalue C ψ χ`. -/
theorem exists_optimal_affineFilteringPOVM {I' : Type*} [Fintype I'] [DecidableEq I']
    {C : TauCeti.LinearCode (ZMod q) I'} {ψ : (I' → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (R : Submodule (ZMod q) C → ℝ) :
    ∃ M : AffineFilteringPOVM I' C, M.IsFeasible ψ ∧ IsCosetSymmetric M ∧
        (∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V,
          ActsOnSubspace ((notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ) (M.«Π» V s)) ∧
        affineFilteringSDPObj C ψ R M = optimalAffineFilteringSDP C ψ R := by
  obtain ⟨β, hβ, hopt⟩ := exists_optimal_betaLP hκ R
  exact ⟨povmFromBeta C ψ β, povmFromBeta_attains_optimalAffineFilteringSDP hκ R hβ hopt⟩

end Attainment

/-! ### Section 3.6: Dual LP weak and strong duality -/

section DualLP

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I]

/-- Weak duality between the `θ`-LP and the dual LP (`Section 3.6`):
`thetaLPObj C R θ ≤ dualLPObj C ν` whenever `∀ χ, 0 < κ χ`. -/
theorem dual_weak_duality {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ) {R : Submodule (ZMod q) C → ℝ}
    {θ : (V : Submodule (ZMod q) C) → (AddChar C ℂ ⧸ charAnnihilator V) → ℝ}
    {ν : AddChar C ℂ → ℝ} (hθ : IsThetaLPFeasible C κ θ) (hν : IsDualLPFeasible C κ R ν) :
    thetaLPObj C R θ ≤ dualLPObj C ν := by
  rw [isThetaLPFeasible_def] at hθ; rw [isDualLPFeasible_def] at hν
  have h1 : ∀ V (m : AddChar C ℂ ⧸ charAnnihilator V),
      θ V m * ∑ χ ∈ dualCosetFinset V m, ν χ / κ χ = ∑ χ ∈ dualChars C,
        (ν χ / κ χ) * (if χ ∈ dualCosetFinset V m then θ V m else 0) := fun V m ↦ by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun χ _ ↦ mul_comm (θ V m) (ν χ / κ χ)),
      ← sum_dualChars_ite_dualCosetFinset V m (fun χ ↦ (ν χ / κ χ) * θ V m)]
    exact Finset.sum_congr rfl fun χ _ ↦ by split_ifs <;> simp
  calc thetaLPObj C R θ
      ≤ ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          θ V m * ∑ χ ∈ dualCosetFinset V m, ν χ / κ χ := by
        rw [thetaLPObj_def]; refine Finset.sum_le_sum fun V hV ↦ Finset.sum_le_sum fun m hm ↦ ?_
        rw [inv_pow_finrank_eq_div_card hV, mul_assoc, ← div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hν.2 V hV m hm) (hθ.1 V hV m hm)
    _ = ∑ χ ∈ dualChars C, (ν χ / κ χ) * ∑ V ∈ properCodeSubspaces C, ∑ m ∈ dualCosets V,
          (if χ ∈ dualCosetFinset V m then θ V m else 0) := by
        simp_rw [h1, Finset.sum_comm (s := dualCosets _)]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun χ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun V _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ χ ∈ dualChars C, (ν χ / κ χ) * κ χ := Finset.sum_le_sum fun χ hχ ↦
        mul_le_mul_of_nonneg_left (hθ.2 χ hχ) (div_nonneg (hν.1 χ hχ) (hκ χ).le)
    _ = dualLPObj C ν := by
        rw [dualLPObj_def]; exact Finset.sum_congr rfl fun χ _ ↦ div_mul_cancel₀ (ν χ) (hκ χ).ne'

private lemma dualLP_strong_duality_aux {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ) (R : Submodule (ZMod q) C → ℝ) :
    optimalThetaLP C κ R = optimalDualLP C κ R ∧
      ∃ θ ν, IsThetaLPFeasible C κ θ ∧ IsDualLPFeasible C κ R ν ∧
        thetaLPObj C R θ = optimalThetaLP C κ R ∧ dualLPObj C ν = optimalDualLP C κ R ∧
        thetaLPObj C R θ = dualLPObj C ν := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (AddChar C ℂ) := Fintype.ofFinite (AddChar C ℂ)
  let _ : ∀ V : Submodule (ZMod q) C, Finite (AddChar C ℂ ⧸ charAnnihilator V) :=
    fun _ ↦ Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : ∀ V : Submodule (ZMod q) C, Fintype (AddChar C ℂ ⧸ charAnnihilator V) :=
    fun _ ↦ Fintype.ofFinite _
  let A : Matrix (ProperIdx C) (AddChar C ℂ) ℝ := Matrix.of fun p χ ↦
    if χ ∈ dualCosetFinset p.1.1 p.2 then (κ χ)⁻¹ else 0
  let b : ProperIdx C → ℝ := fun p ↦ R p.1.1 / ((q ^ Module.finrank (ZMod q) p.1.1 : ℕ) : ℝ)
  let c : AddChar C ℂ → ℝ := fun _ ↦ 1
  have hc_dot : ∀ ν, c ⬝ᵥ ν = dualLPObj C ν := fun ν ↦ by
    rw [dualLPObj_def, dotProduct, ← sum_dualChars_eq_univ C]
    exact Finset.sum_congr rfl fun χ _ ↦ one_mul (ν χ)
  have hA_mulVec : ∀ ν p, (A *ᵥ ν) p = ∑ χ ∈ dualCosetFinset p.1.1 p.2, ν χ / κ χ := fun ν p ↦ by
    rw [Matrix.mulVec, dotProduct, ← sum_dualChars_eq_univ C,
      ← sum_dualChars_ite_dualCosetFinset p.1.1 p.2 (fun χ ↦ ν χ / κ χ)]
    exact Finset.sum_congr rfl fun χ _ ↦ by
      simp only [A, Matrix.of_apply]; split_ifs <;> simp [div_eq_mul_inv, mul_comm]
  have hP_iff : ∀ ν, LinearProgramming.IsIneqPrimalFeasible A b ν ↔ IsDualLPFeasible C κ R ν :=
    fun ν ↦ by
      rw [LinearProgramming.isIneqPrimalFeasible_iff, isDualLPFeasible_def]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun χ _ ↦ h2 χ, fun V hV m _ ↦ by
          simpa only [b, hA_mulVec] using h1 ⟨⟨V, hV⟩, m⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨fun p ↦ by
          simpa only [b, hA_mulVec] using h2 p.1.1 p.1.2 p.2 (mem_dualCosets p.2),
          fun χ ↦ h1 χ (mem_dualChars χ)⟩⟩
  have hAT_mulVec : ∀ y χ, (Aᵀ *ᵥ y) χ = (κ χ)⁻¹ * ∑ V ∈ properCodeSubspaces C,
      ∑ m ∈ dualCosets V, (if χ ∈ dualCosetFinset V m then properDualToTheta C y V m else 0) :=
    fun y χ ↦ by
      rw [Matrix.mulVec, dotProduct, ← sum_sigma_properCodeSubspaces C
        (fun V m ↦ if χ ∈ dualCosetFinset V m then properDualToTheta C y V m else 0),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        simp only [Matrix.transpose_apply, A, Matrix.of_apply, properDualToTheta_pos _ p.1.2]
        split_ifs <;> simp [mul_comm]
  have hD_iff : ∀ y, LinearProgramming.IsIneqDualFeasible A c y ↔
      IsThetaLPFeasible C κ (properDualToTheta C y) := fun y ↦ by
    rw [LinearProgramming.isIneqDualFeasible_iff, isThetaLPFeasible_def]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun V hV m _ ↦ (properDualToTheta_pos _ hV m).symm ▸ h2 ⟨⟨V, hV⟩, m⟩,
        fun χ _ ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun χ ↦ ?_, fun p ↦ ?_⟩⟩
    · have hle := h1 χ; rw [hAT_mulVec] at hle
      change (κ χ)⁻¹ * _ ≤ 1 at hle; rwa [← div_eq_inv_mul, div_le_one (hκ χ)] at hle
    · rw [hAT_mulVec]; change (κ χ)⁻¹ * _ ≤ 1
      rw [← div_eq_inv_mul, div_le_one (hκ χ)]; exact h2 χ (mem_dualChars χ)
    · simpa only [properDualToTheta_pos _ p.1.2] using h1 p.1.1 p.1.2 p.2 (mem_dualCosets p.2)
  have hb_dot : ∀ y, b ⬝ᵥ y = thetaLPObj C R (properDualToTheta C y) := fun y ↦ by
    rw [thetaLPObj_def, dotProduct, ← sum_sigma_properCodeSubspaces C
      (fun V m ↦ properDualToTheta C y V m *
        (((q ^ (Module.finrank (ZMod q) C - Module.finrank (ZMod q) V) : ℕ) : ℝ) /
          ((codewords C).card : ℝ)) * R V)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [b, properDualToTheta_pos _ p.1.2, inv_pow_finrank_eq_div_card p.1.2]; ring
  have him_P : dualLPObj C '' {ν | IsDualLPFeasible C κ R ν} =
      (c ⬝ᵥ ·) '' {x | LinearProgramming.IsIneqPrimalFeasible A b x} := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, hP_iff, hc_dot]
  have him_D : thetaLPObj C R '' {θ | IsThetaLPFeasible C κ θ} =
      (b ⬝ᵥ ·) '' {y | LinearProgramming.IsIneqDualFeasible A c y} := by
    ext z; refine ⟨?_, fun ⟨y, hy, hz⟩ ↦ ⟨properDualToTheta C y, (hD_iff y).mp hy, ?_⟩⟩
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨fun p ↦ θ p.1.1 p.2, (hD_iff _).mpr (isThetaLPFeasible_properDual_ofTheta hθ), ?_⟩
      dsimp only; rw [hb_dot, thetaLPObj_properDual_ofTheta]
    · exact (hb_dot y).symm.trans hz
  let C₀ : ℝ := ∑ V ∈ properCodeSubspaces C,
    max (R V / ((q ^ Module.finrank (ZMod q) V : ℕ) : ℝ)) 0
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hP_feas : ∃ x, LinearProgramming.IsIneqPrimalFeasible A b x := by
    refine ⟨fun χ ↦ C₀ * κ χ, (hP_iff _).mpr ((isDualLPFeasible_def C κ R _).mpr
      ⟨fun χ _ ↦ mul_nonneg hC₀ (hκ χ).le, fun V hV m _ ↦ ?_⟩)⟩
    have hsum : ∑ χ ∈ dualCosetFinset V m, (C₀ * κ χ) / κ χ =
        ((dualCosetFinset V m).card : ℝ) * C₀ := by
      rw [Finset.sum_congr rfl fun χ _ ↦ mul_div_cancel_right₀ C₀ (hκ χ).ne',
        Finset.sum_const, nsmul_eq_mul]
    exact (le_max_left _ 0).trans <| (Finset.single_le_sum (fun V' _ ↦
      le_max_right (R V' / ((q ^ Module.finrank (ZMod q) V' : ℕ) : ℝ)) 0) hV).trans <|
      ((one_mul C₀).symm.trans_le (mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr
        (Finset.card_pos.mpr (dualCosetFinset_nonempty V m))) hC₀)).trans_eq hsum.symm
  have hD_feas : ∃ y, LinearProgramming.IsIneqDualFeasible A c y := ⟨0, (hD_iff 0).mpr (by
    simpa only [properDualToTheta_zero] using isThetaLPFeasible_zero C fun χ ↦ (hκ χ).le)⟩
  obtain ⟨ν, y, hν_opt, hy_opt, hval⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP_feas hD_feas
  refine ⟨by rw [optimalThetaLP_def, optimalDualLP_def, him_P, him_D]; exact
      (LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible hP_feas hD_feas).symm,
    properDualToTheta C y, ν, (hD_iff y).mp hy_opt.isIneqDualFeasible,
    (hP_iff ν).mp hν_opt.isIneqPrimalFeasible,
    by rw [← hb_dot y, hy_opt.dotProduct_eq_sSup, ← him_D, ← optimalThetaLP_def],
    by rw [← hc_dot ν, hν_opt.dotProduct_eq_sInf, ← him_P, ← optimalDualLP_def],
    by rw [← hb_dot y, ← hc_dot ν, hval]⟩

/-- Strong LP duality: `optimalThetaLP C κ R = optimalDualLP C κ R` when `∀ χ, 0 < κ χ`. -/
theorem optimalThetaLP_eq_optimalDualLP {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ) (R : Submodule (ZMod q) C → ℝ) :
    optimalThetaLP C κ R = optimalDualLP C κ R := (dualLP_strong_duality_aux hκ R).1

/-- Strong LP duality between the `β`-LP and the dual LP when `∀ χ, 0 < κ χ`. -/
theorem optimalBetaLP_eq_optimalDualLP {C : TauCeti.LinearCode (ZMod q) I} {κ : AddChar C ℂ → ℝ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ) (R : Submodule (ZMod q) C → ℝ) :
    optimalBetaLP C κ R = optimalDualLP C κ R := by
  rw [optimalBetaLP_eq_optimalThetaLP hκ R, optimalThetaLP_eq_optimalDualLP hκ R]

/-- Strong duality equating the optimal affine filtering SDP value with the optimal dual LP value
under positive Gram eigenvalues. -/
theorem optimalAffineFilteringSDP_eq_optimalDualLP {I' : Type*} [Fintype I'] [DecidableEq I']
    {C : TauCeti.LinearCode (ZMod q) I'} {ψ : (I' → ZMod q) → ℂ}
    (hκ : ∀ χ : AddChar C ℂ, 0 < gramEigenvalue C ψ χ) (R : Submodule (ZMod q) C → ℝ) :
    optimalAffineFilteringSDP C ψ R = optimalDualLP C (gramEigenvalue C ψ) R := by
  rw [optimalAffineFilteringSDP_eq_optimalThetaLP hκ R, optimalThetaLP_eq_optimalDualLP hκ R]

/-- Simultaneous primal and dual LP attainment with zero duality gap when `∀ χ, 0 < κ χ`. -/
theorem exists_optimal_thetaLP_and_dualLP {C : TauCeti.LinearCode (ZMod q) I}
    {κ : AddChar C ℂ → ℝ} (hκ : ∀ χ : AddChar C ℂ, 0 < κ χ) (R : Submodule (ZMod q) C → ℝ) :
    ∃ θ ν, IsThetaLPFeasible C κ θ ∧ IsDualLPFeasible C κ R ν ∧
      thetaLPObj C R θ = optimalThetaLP C κ R ∧ dualLPObj C ν = optimalDualLP C κ R ∧
      thetaLPObj C R θ = dualLPObj C ν := (dualLP_strong_duality_aux hκ R).2

end DualLP

end

end Papers.arxiv_2606_07852
