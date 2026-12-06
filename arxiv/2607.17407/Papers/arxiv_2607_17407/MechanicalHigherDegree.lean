module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.MechanicalVectorField

import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Symplectic Pullback Calculus for Higher-Degree Symmetric Tensor Fields

This module formalizes Section 4.2 and Appendix A of `ReebCosy.tex` (`arXiv:2607.17407v2`),
establishing the coordinate-free
identities for `i_{X_H} \omega_{T_k}` and `d(i_{X_H} \omega_{T_k})` on pairs of basic and linear
Hamiltonian vector fields for symmetric `(k + 1, 0)`-tensor fields (`k \ge 1`), together with a
genuine-carrier counterexample to the paper's sign in Proposition 4.8(ii).

## Main declarations

- `Papers.arxiv_2607_17407.eval₂_pulledBackSymplecticForm_basic`,
  `Papers.arxiv_2607_17407.eval₂_pulledBackSymplecticForm_basic_eq_mvfderiv`,
  `Papers.arxiv_2607_17407.eval₂_pulledBackSymplecticForm_linear`
- `Papers.arxiv_2607_17407.mextDeriv_interior_bundleMapOfTensor_basic_basic`,
  `Papers.arxiv_2607_17407.mextDeriv_interior_bundleMapOfTensor_basic_linear_one`,
  `Papers.arxiv_2607_17407.mextDeriv_interior_bundleMapOfTensor_basic_linear_of_two_le`,
  `Papers.arxiv_2607_17407.mextDeriv_interior_bundleMapOfTensor_linear_linear`
- `Papers.arxiv_2607_17407.prop_4_8_ii_paper_sign_counterexample`

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Section 4.2
  (lines 721–795) and Appendix A (lines 1636–1783).

## Formalization notes

- Proposition 4.6(a) (line 727): `\omega_{T_k}(X_H, X_{f \circ \pi_Q}) =
  -k (i_{df} T_k)^{\mathrm{hom}} = k X_{f \circ \pi_Q}(T_k^{\mathrm{hom}})`.
- Proposition 4.8(ii) (line 761): `d(i_{X_H} \omega_{T_k})(X_{f \circ \pi_Q},
  X_{Y^\ell}) = (i_{df} i_{\flat Y} R_{T_k})^{\mathrm{hom}} - (i_{dV} i_{df} i_{\flat Y}
  T_k)^{\mathrm{hom}}` (opposite signs to the paper's display).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec lieDeriv lieDeriv_apply_one
  interior_apply isClosed_mextDerivₗ coe_ofFunction neg_toRoughForm smul_toRoughForm
  lieDeriv_eq_mextDeriv_interior_of_isClosed)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms)
open ContMDiffSection (evalLinearMap_surjective evalLinearMap_apply
  vectorFieldDerivation_apply_apply)
open scoped ContDiff Manifold Topology

/-! ### Local coordinate-free helpers -/

section Helpers

private abbrev mkCot {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] (q : Q)
    (p : TangentSpace I q →L[ℝ] ℝ) : CotangentBundle I Q :=
  TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ) q p

private theorem mvf_zero {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    (x : M) : mvfderiv JM (0 : M → ℝ) x = 0 := by
  ext v; rw [mvfderiv_apply_eq_mfderiv_apply]; change mfderiv _ _ (fun _ ↦ (0 : ℝ)) x v = 0
  rw [mfderiv_const]; rfl

private theorem ev1_int0 {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold JM ∞ M] (φ : SmoothForm JM M ℝ 1)
    (X : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯) (x : M) :
    φ.1 x ![X x] = (φ.interior X).1 x 0 := by
  rw [interior_apply]; congr 1; funext i; rw [Fin.fin_one_eq_zero i]; rfl

private theorem d1_ev {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold JM ∞ M] (η : SmoothForm JM M ℝ 1)
    (W₁ W₂ : Cₛ^∞⟮JM; EM, (TangentSpace JM : M → Type _)⟯) {f₁ f₂ : M → ℝ}
    (h1 : (fun y ↦ η.1 y ![W₁ y]) = f₁) (h2 : (fun y ↦ η.1 y ![W₂ y]) = f₂) (x : M) :
    (mextDerivₗ JM 1 η).1 x ![W₁ x, W₂ x] =
      mvfderiv JM f₂ x (W₁ x) - mvfderiv JM f₁ x (W₂ x) -
        η.1 x ![mlieBracket JM W₁ W₂ x] := by
  rw [mextDerivₗ_apply, SmoothForm.mextDeriv_apply_one (W₁.contMDiff.mdifferentiableAt (by simp))
    (W₂.contMDiff.mdifferentiableAt (by simp)), h1, h2]

private theorem upd_const {α : Type*} {n : ℕ} (x y : α) (i : Fin (n + 1)) :
    update (fun _ : Fin (n + 1) ↦ x) i y =
      Fin.cons y (fun _ : Fin n ↦ x) ∘ Equiv.swap 0 i := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => exact (hji rfl).elim
      | succ r => simp [hji]
    | succ r =>
      rw [update_of_ne hji, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r) hji, Fin.cons_succ]

private theorem snoc_cons_helper {α : Type*} {k : ℕ} (v : Fin k → α) (x : α) :
    Fin.snoc v x = Fin.cons x v ∘
      ({ toFun := Fin.lastCases 0 Fin.succ
         invFun := Fin.cases (Fin.last k) Fin.castSucc
         left_inv := fun i ↦ by cases i using Fin.lastCases <;> simp
         right_inv := fun i ↦ by cases i using Fin.cases <;> simp } :
        Equiv.Perm (Fin (k + 1))) := by
  ext i; cases i using Fin.lastCases <;> simp

private theorem contractFirst_sub_right {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q] {k : ℕ} (θ : SmoothForm I Q ℝ 1) (S T : ContravariantTensor I Q (k + 1)) :
    contractFirst θ (S - T) = contractFirst θ S - contractFirst θ T := by
  ext q ξ; simp

end Helpers

/-! ### Section 4.2 & Appendix A: Proposition 4.6 and Proposition 4.8 -/

section TensorFieldCase

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Q]
  [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]

omit [I.Boundaryless] [T2Space Q] in
private theorem br_bb (f h : C^∞⟮I, Q; ℝ⟯) :
    mlieBracket (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (hamiltonianSection (basicFunction f)) (hamiltonianSection (basicFunction h)) = 0 := by
  rw [mlieBracket_hamiltonianSection, poissonBracket_basicFunction_basicFunction]; funext α
  have hs0 : hamiltonianSection (0 : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯) =
      0 := by
    ext β; rw [hamiltonianSection_apply, SmoothTwoForm.hamiltonianVectorField_def]
    change ((CotangentBundle.symplecticForm I Q).flat β).inverse
      (mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (0 : CotangentBundle I Q → ℝ) β) = 0
    rw [mvf_zero, ContinuousLinearMap.map_zero]
  change -(CotangentBundle.symplecticForm I Q).hamiltonianVectorField
    ⇑(0 : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯) α = 0
  rw [← hamiltonianSection_apply, hs0]; simp

omit [I.Boundaryless] [T2Space Q] in
private theorem br_bl (f : C^∞⟮I, Q; ℝ⟯) (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    mlieBracket (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (hamiltonianSection (basicFunction f)) (hamiltonianSection (linearFunction Y)) =
      -⇑(hamiltonianSection
        (basicFunction (evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) Y))) := by
  rw [mlieBracket_hamiltonianSection, poissonBracket_basicFunction_linearFunction]; funext α
  rw [Pi.neg_apply]; exact congrArg Neg.neg (hamiltonianSection_apply _ α).symm

omit [I.Boundaryless] in
private theorem br_ll (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    mlieBracket (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (hamiltonianSection (linearFunction Y)) (hamiltonianSection (linearFunction Z)) =
      ⇑(hamiltonianSection (linearFunction ⟨mlieBracket I Y Z,
        VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩)) := by
  rw [mlieBracket_hamiltonianSection, poissonBracket_linearFunction_linearFunction]; funext α
  rw [Pi.neg_apply, SmoothTwoForm.hamiltonianVectorField_neg, neg_neg, hamiltonianSection_apply]

private theorem br_mech_b (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (V f : C^∞⟮I, Q; ℝ⟯) :
    mlieBracket (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (hamiltonianSection (mechanicalHamiltonian g V))
      (hamiltonianSection (basicFunction f)) =
      ⇑(hamiltonianSection
        (linearFunction (sharpOneForm g (mextDerivₗ I 0 (SmoothForm.ofFunction f))))) := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isNondegenerate
  have hpb : (CotangentBundle.symplecticForm I Q).poissonBracket
      (mechanicalHamiltonian g V) (basicFunction f) =
      -⇑(linearFunction (sharpOneForm g (mextDerivₗ I 0 (SmoothForm.ofFunction f)))) := by
    ext α; rw [mechanicalHamiltonian_def]
    change (CotangentBundle.symplecticForm I Q).poissonBracket
      (⇑(kineticEnergy g) + ⇑(basicFunction V)) (basicFunction f) α = _
    rw [(CotangentBundle.symplecticForm I Q).poissonBracket_add_left
        ((kineticEnergy g).contMDiff.mdifferentiableAt (by simp))
        ((basicFunction V).contMDiff.mdifferentiableAt (by simp)),
      poissonBracket_basicFunction_basicFunction, Pi.zero_apply, add_zero,
      hnd.poissonBracket_eq_mvfderiv (kineticEnergy g), ← hamiltonianSection_apply,
      ← hom_dualMetricTensor g, mvfderiv_hom_hamiltonianSection_basicFunction_succ
        (isSymmetric_dualMetricTensor g) f α, Pi.neg_apply, hom_apply, contractFirst_apply,
      dualMetricTensor_apply, dualMetric_def, linearFunction_apply, sharpOneForm_apply]
    norm_num [Nat.factorial]
  rw [mlieBracket_hamiltonianSection, hpb]; funext α
  rw [Pi.neg_apply, SmoothTwoForm.hamiltonianVectorField_neg, neg_neg, hamiltonianSection_apply]

/-- **Proposition 4.6(a) (repaired sign)** (line 727):
`\omega_T(X_H, X_{f \circ \pi_Q}) = -k (i_{df} T)^{\mathrm{hom}}`. -/
theorem eval₂_pulledBackSymplecticForm_basic
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    {T : ContravariantTensor I Q (k + 1)} (hT : T.IsSymmetric) (V f : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) :
    (pulledBackSymplecticForm (bundleMapOfTensor g T)).1 α
        ![hamiltonianSection (mechanicalHamiltonian g V) α,
          hamiltonianSection (basicFunction f) α] =
      -((k : ℝ) * hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction f)) T) α) := by
  let df := mextDerivₗ I 0 (SmoothForm.ofFunction f)
  have hXf : (fun β ↦ (pulledBackLiouvilleForm (bundleMapOfTensor g T)).1 β
      ![hamiltonianSection (basicFunction f) β]) = 0 := funext fun β ↦ by
    rw [ev1_int0, pulledBackLiouvilleForm_bundleMapOfTensor_interior_basic]; rfl
  have hXH : (fun β ↦ (pulledBackLiouvilleForm (bundleMapOfTensor g T)).1 β
      ![hamiltonianSection (mechanicalHamiltonian g V) β]) =
      fun β ↦ (k + 1 : ℝ) * hom T β := funext fun β ↦ by
    rw [ev1_int0, pulledBackLiouvilleForm_bundleMapOfTensor_interior_mechanical]
    simp [smul_eq_mul]
  have hbr : (pulledBackLiouvilleForm (bundleMapOfTensor g T)).1 α
      ![mlieBracket (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (hamiltonianSection (mechanicalHamiltonian g V))
        (hamiltonianSection (basicFunction f)) α] =
      hom (contractFirst df T) α := by
    rw [br_mech_b, ev1_int0, pulledBackLiouvilleForm_bundleMapOfTensor_interior_linear g hT,
      flatVectorField_sharpOneForm, coe_ofFunction, RoughForm.ofFunction_apply]
  rw [pulledBackSymplecticForm_eq_neg_mextDeriv_pulledBackLiouvilleForm, neg_toRoughForm,
    Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    d1_ev _ (hamiltonianSection (mechanicalHamiltonian g V))
      (hamiltonianSection (basicFunction f)) hXH hXf α,
    mvf_zero, zero_apply,
    show (fun β ↦ (k + 1 : ℝ) * hom T β) = (k + 1 : ℝ) • ⇑(hom T) from rfl,
    mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    mvfderiv_hom_hamiltonianSection_basicFunction_succ hT f α, hbr]
  change -(0 - (k + 1 : ℝ) * -hom (contractFirst df T) α - hom (contractFirst df T) α) = _
  ring

/-- **Proposition 4.6(a) (derivative form)**:
`\omega_T(X_H, X_{f \circ \pi_Q}) = k X_{f \circ \pi_Q}(T^{\mathrm{hom}})`. -/
theorem eval₂_pulledBackSymplecticForm_basic_eq_mvfderiv
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    {T : ContravariantTensor I Q (k + 1)} (hT : T.IsSymmetric) (V f : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) :
    (pulledBackSymplecticForm (bundleMapOfTensor g T)).1 α
        ![hamiltonianSection (mechanicalHamiltonian g V) α,
          hamiltonianSection (basicFunction f) α] =
      (k : ℝ) * mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom T) α
        (hamiltonianSection (basicFunction f) α) := by
  rw [eval₂_pulledBackSymplecticForm_basic g hT V f α,
    mvfderiv_hom_hamiltonianSection_basicFunction_succ hT f α, mul_neg]

private theorem ι_Xb (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    {T : ContravariantTensor I Q (k + 1)} (hT : T.IsSymmetric) (V u : C^∞⟮I, Q; ℝ⟯) :
    (fun β ↦ ((pulledBackSymplecticForm (bundleMapOfTensor g T)).interior
        (hamiltonianSection (mechanicalHamiltonian g V))).1 β
        ![hamiltonianSection (basicFunction u) β]) =
      -(k : ℝ) • ⇑(hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction u)) T)) :=
  funext fun β ↦ by rw [interior_apply, eval₂_pulledBackSymplecticForm_basic g hT]; simp

omit [I.Boundaryless] in
private theorem lc_sub_swap (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (q : Q) :
    g.leviCivitaConnection Y q (X q) - g.leviCivitaConnection X q (Y q) =
      mlieBracket I X Y q := by
  apply (g.isInvertible q).injective; ext v
  obtain ⟨Z, hZ⟩ := evalLinearMap_surjective (I := I) (F := E) (V := TangentSpace I) ∞ q v
  rw [evalLinearMap_apply] at hZ; rw [← hZ]
  have h1 := g.two_apply_leviCivitaConnection_eq_koszul
    (X.contMDiff.mdifferentiableAt (x := q) (by simp))
    (Y.contMDiff.mdifferentiableAt (x := q) (by simp))
    (Z.contMDiff.mdifferentiableAt (x := q) (by simp))
  have h2 := g.two_apply_leviCivitaConnection_eq_koszul
    (Y.contMDiff.mdifferentiableAt (x := q) (by simp))
    (X.contMDiff.mdifferentiableAt (x := q) (by simp))
    (Z.contMDiff.mdifferentiableAt (x := q) (by simp))
  have h3 := (congrArg₂ (· - · : ℝ → ℝ → ℝ) h1 h2).trans g.koszul_sub_koszul_swap_first_two
  change g q (g.leviCivitaConnection Y q (X q) - g.leviCivitaConnection X q (Y q)) (Z q) =
    g q (mlieBracket I X Y q) (Z q); rw [map_sub, sub_apply]; linarith

omit [I.Boundaryless] in
private theorem ev_lie_cov (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (Y W : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (θ : SmoothForm I Q ℝ 1) (q : Q) :
    evalVectorField (lieDeriv Y θ - covDerivOneForm g Y θ) W q =
      degreeOneEquiv θ q (g.leviCivitaConnection Y q (W q)) := by
  have hfn : (fun y ↦ θ.1 y ![W y]) = evalVectorField θ W := funext fun y ↦ by
    rw [← degreeOneEquiv_apply_apply_vec, evalVectorField_apply]
  rw [evalVectorField_apply, map_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, degreeOneEquiv_apply_apply_vec, lieDeriv_apply_one, hfn,
    ← degreeOneEquiv_apply_apply_vec, ← evalVectorField_apply, evalVectorField_covDerivOneForm,
    ← lc_sub_swap g Y W q, map_sub]; ring

omit [I.Boundaryless] in
private theorem ef_lie_g (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (θ η : SmoothForm I Q ℝ 1) (q : Q) :
    evalForms (lieDerivTensor Y (dualMetricTensor g)) ![θ, η] q =
      -degreeOneEquiv θ q (g.leviCivitaConnection Y q (sharpOneForm g η q)) -
        degreeOneEquiv η q (g.leviCivitaConnection Y q (sharpOneForm g θ q)) := by
  rw [evalForms_lieDerivTensor, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum,
    Finset.sum_apply, Fin.sum_univ_two, evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction]
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    ((sharpOneForm g θ).contMDiff.mdifferentiableAt (by simp))
    ((sharpOneForm g η).contMDiff.mdifferentiableAt (by simp)) (Y q)
  have hfn : ⇑(evalForms (dualMetricTensor g) ![θ, η]) =
      fun y ↦ g y (sharpOneForm g θ y) (sharpOneForm g η y) := funext fun y ↦ by
    rw [evalForms_apply, dualMetricTensor_apply, dualMetric_def, sharpOneForm_apply,
      ← (g.isInvertible y).self_apply_inverse (degreeOneEquiv θ y), g.apply_comm]
    simp [sharpOneForm_apply]
  have h1 : evalForms (dualMetricTensor g) (update ![θ, η] 0 (lieDeriv Y θ)) q =
      evalVectorField (lieDeriv Y θ) (sharpOneForm g η) q := by
    rw [evalForms_apply, dualMetricTensor_apply]; simp only [update_self,
      update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [dualMetric_symm, dualMetric_def, ← sharpOneForm_apply, evalVectorField_apply]
  have h2 : evalForms (dualMetricTensor g) (update ![θ, η] 1 (lieDeriv Y η)) q =
      evalVectorField (lieDeriv Y η) (sharpOneForm g θ) q := by
    rw [evalForms_apply, dualMetricTensor_apply]
    simp only [update_of_ne (by decide : (0 : Fin 2) ≠ 1), update_self, Matrix.cons_val_zero]
    rw [dualMetric_def, ← sharpOneForm_apply, evalVectorField_apply]
  have hc1 : g q (g.leviCivitaConnection (sharpOneForm g θ) q (Y q)) (sharpOneForm g η q) =
      evalVectorField (covDerivOneForm g Y θ) (sharpOneForm g η) q := by
    rw [evalVectorField_apply, degreeOneEquiv_covDerivOneForm]
  have hc2 : g q (sharpOneForm g θ q) (g.leviCivitaConnection (sharpOneForm g η) q (Y q)) =
      evalVectorField (covDerivOneForm g Y η) (sharpOneForm g θ) q := by
    rw [g.apply_comm, evalVectorField_apply, degreeOneEquiv_covDerivOneForm]
  have hl1 := ev_lie_cov g Y (sharpOneForm g η) θ q
  have hl2 := ev_lie_cov g Y (sharpOneForm g θ) η q
  rw [evalVectorField_apply, map_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply] at hl1 hl2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hfn, hmc, h1, h2, hc1, hc2, evalVectorField_apply, evalVectorField_apply,
    evalVectorField_apply, evalVectorField_apply]
  linarith

omit [I.Boundaryless] in
private theorem ef_cov_cf (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (γ θ : SmoothForm I Q ℝ 1)
    (T : ContravariantTensor I Q (m + 2)) (q : Q) :
    evalForms (covDerivTensor g X (contractFirst γ T)) (fun _ : Fin (m + 1) ↦ θ) q =
      evalForms (covDerivTensor g X T) (Fin.cons γ (fun _ ↦ θ)) q +
        evalForms T (Fin.cons (covDerivOneForm g X γ) (fun _ ↦ θ)) q := by
  have htl (i : Fin (m + 1)) :
      evalForms (contractFirst γ T) (update (fun _ ↦ θ) i (covDerivOneForm g X θ)) q =
        evalForms T (update (Fin.cons γ (fun _ ↦ θ)) i.succ (covDerivOneForm g X θ)) q := by
    rw [evalForms_contractFirst]; congr 2; ext j; cases j using Fin.cases with
    | zero => rw [Fin.cons_zero, update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
    | succ r => by_cases hr : r = i <;> simp [hr]
  have h0 : evalForms T
      (update (Fin.cons γ (fun _ : Fin (m + 1) ↦ θ)) 0 (covDerivOneForm g X γ)) q =
      evalForms T (Fin.cons (covDerivOneForm g X γ) (fun _ ↦ θ)) q := by
    congr 2; ext j; cases j using Fin.cases <;> simp
  rw [evalForms_covDerivTensor, evalForms_covDerivTensor, ContMDiffMap.coe_sub, Pi.sub_apply,
    ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
    ContMDiffMap.coe_sum, Finset.sum_apply, evalForms_contractFirst]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp_rw [Fin.cons_zero, Fin.cons_succ, htl]; rw [h0]; ring

omit [I.Boundaryless] in
private theorem ef_cf_R (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ}
    {T : ContravariantTensor I Q (m + 2)} (hT : T.IsSymmetric) (γ θ : SmoothForm I Q ℝ 1)
    (q : Q) :
    evalForms (contractFirst γ (foulingObstruction g T)) (fun _ : Fin (m + 2) ↦ θ) q =
      (m + 2 : ℝ) * evalForms (covDerivTensor g (sharpOneForm g θ) T)
          (Fin.cons γ (fun _ ↦ θ)) q -
        evalForms (covDerivTensor g (sharpOneForm g γ) T) (fun _ ↦ θ) q := by
  rw [evalForms_contractFirst, evalForms_foulingObstruction, ContMDiffMap.coe_sub, Pi.sub_apply,
    ContMDiffMap.coe_sum, Finset.sum_apply, Fin.cons_zero, Fin.tail_cons]
  have htm (i : Fin (m + 2)) :
      evalForms (covDerivTensor g
          (sharpOneForm g (Fin.cons (α := fun _ ↦ SmoothForm I Q ℝ 1) γ (fun _ ↦ θ) i.succ)) T)
          (update (fun _ : Fin (m + 2) ↦ θ) i γ) q =
        evalForms (covDerivTensor g (sharpOneForm g θ) T) (Fin.cons γ (fun _ ↦ θ)) q := by
    rw [Fin.cons_succ, upd_const]
    exact congrArg (· q) ((isSymmetric_iff_evalForms _).mp
      (hT.covDerivTensor g (sharpOneForm g θ)) (Equiv.swap 0 i) _)
  simp_rw [htm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
  ring

omit [I.Boundaryless] in
private theorem ef_lie_sub_cov (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    {m : ℕ} {T : ContravariantTensor I Q (m + 2)} (hT : T.IsSymmetric)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (θ : SmoothForm I Q ℝ 1) (q : Q) :
    evalForms (lieDerivTensor Y T - covDerivTensor g Y T) (fun _ : Fin (m + 2) ↦ θ) q =
      -(m + 2 : ℝ) * evalForms T (Fin.cons (lieDeriv Y θ - covDerivOneForm g Y θ)
        (fun _ ↦ θ)) q := by
  rw [evalForms_sub, ContMDiffMap.coe_sub, Pi.sub_apply, evalForms_lieDerivTensor,
    evalForms_covDerivTensor, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sub,
    Pi.sub_apply, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
    evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction, vectorFieldDerivation_apply_apply]
  have hdf (D : SmoothForm I Q ℝ 1) (i : Fin (m + 2)) :
      evalForms T (update (fun _ : Fin (m + 2) ↦ θ) i D) q =
        evalForms T (Fin.cons D (fun _ ↦ θ)) q := by
    rw [upd_const]; exact congrArg (· q) ((isSymmetric_iff_evalForms T).mp hT (Equiv.swap 0 i) _)
  have hln : evalForms T (Fin.cons (α := fun _ ↦ SmoothForm I Q ℝ 1)
        (lieDeriv Y θ - covDerivOneForm g Y θ) (fun _ ↦ θ)) q =
      evalForms T (Fin.cons (α := fun _ ↦ SmoothForm I Q ℝ 1) (lieDeriv Y θ) (fun _ ↦ θ)) q -
        evalForms T (Fin.cons (α := fun _ ↦ SmoothForm I Q ℝ 1)
          (covDerivOneForm g Y θ) (fun _ ↦ θ)) q := by
    have h0 := congrArg (· q) (evalForms_update_add T (fun _ ↦ θ) 0
      (lieDeriv Y θ - covDerivOneForm g Y θ) (covDerivOneForm g Y θ))
    simp only [sub_add_cancel, ContMDiffMap.coe_add, Pi.add_apply] at h0
    have hup (γ : SmoothForm I Q ℝ 1) : update (fun _ : Fin (m + 2) ↦ θ) 0 γ =
        Fin.cons (α := fun _ ↦ SmoothForm I Q ℝ 1) γ (fun _ ↦ θ) := by
      ext j; cases j using Fin.cases <;> rfl
    rw [hup, hup, hup] at h0; linarith
  simp_rw [hdf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
  rw [hln]; ring

/-- **Proposition 4.6(b)** (line 729, Appendix A): for `k = m + 1 \ge 1` and symmetric
`T : \mathcal{T}(m + 2)`,
`\omega_T(X_H, X_{Y^\ell}) = (k L_Y T - i_{\flat Y} R_T)^{\mathrm{hom}} +
(i_{dV} i_{\flat Y} T)^{\mathrm{hom}}`. -/
theorem eval₂_pulledBackSymplecticForm_linear
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ}
    {T : ContravariantTensor I Q (m + 2)} (hT : T.IsSymmetric) (V : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (pulledBackSymplecticForm (bundleMapOfTensor g T)).1 α
        ![hamiltonianSection (mechanicalHamiltonian g V) α,
          hamiltonianSection (linearFunction Y) α] =
      hom (((m + 1 : ℝ) • lieDerivTensor Y T) -
          contractFirst (flatVectorField g Y) (foulingObstruction g T)) α +
        hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
          (contractFirst (flatVectorField g Y) T)) α := by
  let S := contractFirst (flatVectorField g Y) T
  have hS : S.IsSymmetric := hT.contractFirst (flatVectorField g Y)
  have hXY : (fun β ↦ (pulledBackLiouvilleForm (bundleMapOfTensor g T)).1 β
      ![hamiltonianSection (linearFunction Y) β]) = hom S := funext fun β ↦ by
    rw [ev1_int0, pulledBackLiouvilleForm_bundleMapOfTensor_interior_linear g hT, coe_ofFunction,
      RoughForm.ofFunction_apply]
  have hXH : (fun β ↦ (pulledBackLiouvilleForm (bundleMapOfTensor g T)).1 β
      ![hamiltonianSection (mechanicalHamiltonian g V) β]) =
      fun β ↦ ((m + 2 : ℝ) * hom T β) := funext fun β ↦ by
    rw [ev1_int0, pulledBackLiouvilleForm_bundleMapOfTensor_interior_mechanical, smul_toRoughForm,
      Pi.smul_apply, ContinuousAlternatingMap.smul_apply, coe_ofFunction,
      RoughForm.ofFunction_apply, smul_eq_mul]; push_cast; ring
  have ht1 : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom S) α
      (hamiltonianSection (mechanicalHamiltonian g V) α) =
      (m + 2 : ℝ) * hom (symmetrize (totalCovDerivTensor g S)) α -
        hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V)) S) α := by
    rw [hamiltonianSection_mechanicalHamiltonian, map_add,
      mvfderiv_hom_hamiltonianSection_kineticEnergy g S α,
      mvfderiv_hom_hamiltonianSection_basicFunction_succ hS V α, sub_eq_add_neg,
      show ((m + 1 : ℕ) : ℝ) + 1 = m + 2 by push_cast; ring]
  have ht2 : mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun β ↦ (m + 2 : ℝ) * hom T β) α
      (hamiltonianSection (linearFunction Y) α) = (m + 2 : ℝ) * hom (lieDerivTensor Y T) α := by
    rw [show (fun β ↦ (m + 2 : ℝ) * hom T β) = (m + 2 : ℝ) • ⇑(hom T) from rfl,
      mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
      mvfderiv_hom_hamiltonianSection_linearFunction]
  rw [pulledBackSymplecticForm_eq_neg_mextDeriv_pulledBackLiouvilleForm, neg_toRoughForm,
    Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    d1_ev _ (hamiltonianSection (mechanicalHamiltonian g V))
      (hamiltonianSection (linearFunction Y)) hXH hXY α, ht1, ht2]
  change -(_ - _ - (pulledBackLiouvilleForm (bundleMapOfTensor g T)).1 α
    ![mlieBracket (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hamiltonianSection (mechanicalHamiltonian g V))
      (hamiltonianSection (linearFunction Y)) α]) = _
  rw [pulledBackLiouvilleForm_bundleMapOfTensor_mlieBracket_mechanical_linear g T V Y α]
  obtain ⟨θ, hθ⟩ := evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
    (V := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) ∞ α.proj α.2
  let θ₁ : SmoothForm I Q ℝ 1 := degreeOneEquiv.symm θ
  have hθ₁ : degreeOneEquiv θ₁ α.proj = α.2 := by simpa [θ₁, evalLinearMap_apply] using hθ
  have hθv : (fun _ : Fin (m + 2) ↦ α.2) = fun _ ↦ degreeOneEquiv θ₁ α.proj :=
    funext fun _ ↦ hθ₁.symm
  obtain ⟨Z, hZ⟩ := evalLinearMap_surjective (I := I) (F := E) (V := TangentSpace I) ∞ α.proj
    ((g α.proj).inverse ((bundleMapOfTensor g T).fiberMap α))
  rw [evalLinearMap_apply] at hZ
  have hfZ : degreeOneEquiv (flatVectorField g Z) α.proj = (bundleMapOfTensor g T).fiberMap α := by
    rw [degreeOneEquiv_flatVectorField, hZ, (g.isInvertible α.proj).self_apply_inverse]
  let c2 := ((m + 2).factorial : ℝ)⁻¹; let c1 := ((m + 1).factorial : ℝ)⁻¹
  have hfac' : (m + 2 : ℝ) * c2 = c1 := by
    dsimp [c2, c1]; rw [Nat.factorial_succ, Nat.cast_mul, mul_inv,
      show ((m + 1 + 1 : ℕ) : ℝ) = m + 2 by push_cast; ring]
    field_simp [show (m : ℝ) + 2 ≠ 0 by positivity,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))]
  let Ac := evalForms (covDerivTensor g (sharpOneForm g θ₁) T)
    (Fin.cons (flatVectorField g Y) (fun _ ↦ θ₁)) α.proj
  let Ab := evalForms T
    (Fin.cons (covDerivOneForm g (sharpOneForm g θ₁) (flatVectorField g Y)) (fun _ ↦ θ₁)) α.proj
  let AL := evalForms (lieDerivTensor Y T) (fun _ ↦ θ₁) α.proj
  let AY := evalForms (covDerivTensor g Y T) (fun _ ↦ θ₁) α.proj
  have harg (γ : SmoothForm I Q ℝ 1) (σ : Equiv.Perm (Fin (m + 2))) :
      Fin.cons (degreeOneEquiv γ α.proj) (fun _ : Fin (m + 1) ↦ α.2) ∘ σ =
      (fun i ↦ degreeOneEquiv (Fin.cons (α := fun _ ↦ SmoothForm I Q ℝ 1) γ (fun _ ↦ θ₁) i)
        α.proj) ∘ σ := by
    congr 1; ext i; cases i using Fin.cases <;> simp [hθ₁]
  have hLg : -(lieDerivTensor Y (dualMetricTensor g)) α.proj
        ![α.2, (bundleMapOfTensor g T).fiberMap α] = -(c2 * (AL - AY)) + c1 * Ab := by
    have hdz : (lieDerivTensor Y (dualMetricTensor g)) α.proj
          ![α.2, (bundleMapOfTensor g T).fiberMap α] =
        evalForms (lieDerivTensor Y (dualMetricTensor g)) ![θ₁, flatVectorField g Z] α.proj := by
      rw [evalForms_apply]; congr 1; ext i; fin_cases i <;> simp [hθ₁, hfZ]
    have hP1 : degreeOneEquiv θ₁ α.proj (g.leviCivitaConnection Y α.proj (Z α.proj)) =
        -(c2 * evalForms (lieDerivTensor Y T - covDerivTensor g Y T) (fun _ ↦ θ₁) α.proj) := by
      have hev := ev_lie_cov g Y Z θ₁ α.proj; rw [evalVectorField_apply] at hev; rw [← hev, hZ]
      have hdm : degreeOneEquiv (lieDeriv Y θ₁ - covDerivOneForm g Y θ₁) α.proj
            ((g α.proj).inverse ((bundleMapOfTensor g T).fiberMap α)) =
          ((bundleMapOfTensor g T).fiberMap α) ((g α.proj).inverse
            (degreeOneEquiv (lieDeriv Y θ₁ - covDerivOneForm g Y θ₁) α.proj)) := by
        simpa only [dualMetric_def] using dualMetric_symm g α.proj _ _
      rw [hdm, bundleMapOfTensor_fiberMap_apply, (g.isInvertible α.proj).self_apply_inverse,
        snoc_cons_helper, harg _ _, (isSymmetric_iff T).mp hT α.proj _,
        ← evalForms_apply T (Fin.cons _ _), ef_lie_sub_cov g hT]
      change c1 * _ = -(c2 * _); rw [← hfac']; ring
    have hP2 : degreeOneEquiv (flatVectorField g Z) α.proj
          (g.leviCivitaConnection Y α.proj (sharpOneForm g θ₁ α.proj)) = c1 * Ab := by
      have hcov : g α.proj (g.leviCivitaConnection Y α.proj (sharpOneForm g θ₁ α.proj)) =
          degreeOneEquiv (covDerivOneForm g (sharpOneForm g θ₁) (flatVectorField g Y)) α.proj := by
        rw [degreeOneEquiv_covDerivOneForm, sharpOneForm_flatVectorField]
      rw [hfZ, bundleMapOfTensor_fiberMap_apply, snoc_cons_helper, hcov, harg _ _,
        (isSymmetric_iff T).mp hT α.proj _, ← evalForms_apply]
    have hsub : evalForms (lieDerivTensor Y T - covDerivTensor g Y T) (fun _ ↦ θ₁) α.proj =
        AL - AY := by
      rw [evalForms_sub, ContMDiffMap.coe_sub, Pi.sub_apply]
    rw [hdz, ef_lie_g, sharpOneForm_flatVectorField, hP1, hP2, hsub]; ring
  have hsymS : hom (symmetrize (totalCovDerivTensor g S)) α = c2 * (Ac + Ab) := by
    rw [hom_apply, symmetrize_apply_const, hθv, ← evalForms_apply, evalForms_totalCovDerivTensor]
    exact congrArg (c2 * ·) (ef_cov_cf g (sharpOneForm g θ₁) (flatVectorField g Y) θ₁ T α.proj)
  have hLT : hom (lieDerivTensor Y T) α = c2 * AL := by
    rw [hom_apply, hθv, ← evalForms_apply]
  have hR : hom (((m + 1 : ℝ) • lieDerivTensor Y T) -
        contractFirst (flatVectorField g Y) (foulingObstruction g T)) α =
      c2 * ((m + 1 : ℝ) * AL - ((m + 2 : ℝ) * Ac - AY)) := by
    rw [hom_sub, ContMDiffMap.coe_sub, Pi.sub_apply, hom_smul, ContMDiffMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, hLT, hom_apply, hθv, ← evalForms_apply, ef_cf_R g hT,
      sharpOneForm_flatVectorField]; ring
  rw [hLg, hsymS, hLT, hR, ← hfac']; ring

private theorem ι_Xl (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ}
    {T : ContravariantTensor I Q (m + 2)} (hT : T.IsSymmetric) (V : C^∞⟮I, Q; ℝ⟯)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    (fun β ↦ ((pulledBackSymplecticForm (bundleMapOfTensor g T)).interior
        (hamiltonianSection (mechanicalHamiltonian g V))).1 β
        ![hamiltonianSection (linearFunction U) β]) =
      ⇑(hom ((m + 1 : ℝ) • lieDerivTensor U T -
          contractFirst (flatVectorField g U) (foulingObstruction g T))) +
        ⇑(hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
          (contractFirst (flatVectorField g U) T))) := funext fun β ↦ by
  rw [interior_apply, eval₂_pulledBackSymplecticForm_linear g hT]; rfl

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space Q] in
/-- Commutativity of two contractions on a symmetric tensor field. -/
theorem contractFirst_contractFirst_comm {k : ℕ} {T : ContravariantTensor I Q (k + 2)}
    (hT : T.IsSymmetric) (α β : SmoothForm I Q ℝ 1) :
    contractFirst α (contractFirst β T) = contractFirst β (contractFirst α T) := by
  ext q ξ; simp only [contractFirst_apply]
  have hcons : Fin.cons (degreeOneEquiv β q) (Fin.cons (degreeOneEquiv α q) ξ) =
      Fin.cons (degreeOneEquiv α q) (Fin.cons (degreeOneEquiv β q) ξ) ∘ Equiv.swap 0 1 := by
    ext i; cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ r => simp [Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
  rw [hcons, (isSymmetric_iff T).mp hT q (Equiv.swap 0 1)]

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space Q] in
private theorem lie_d₀ (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (f : C^∞⟮I, Q; ℝ⟯) :
    lieDeriv Y (mextDerivₗ I 0 (SmoothForm.ofFunction f)) =
      mextDerivₗ I 0 (SmoothForm.ofFunction
        (evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) Y)) := by
  rw [lieDeriv_eq_mextDeriv_interior_of_isClosed Y (isClosed_mextDerivₗ _)]; congr 1; ext q v
  rw [Subsingleton.elim v 0, ← ev1_int0, coe_ofFunction, RoughForm.ofFunction_apply,
    evalVectorField_apply, degreeOneEquiv_apply_apply_vec]

omit [I.Boundaryless] in
private theorem lT_cf {k : ℕ} (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    (α : SmoothForm I Q ℝ 1) (T : ContravariantTensor I Q (k + 1)) :
    lieDerivTensor Y (contractFirst α T) =
      contractFirst (lieDeriv Y α) T + contractFirst α (lieDerivTensor Y T) := by
  rw [ext_evalForms]; intro β
  simp only [evalForms_lieDerivTensor, evalForms_add, evalForms_contractFirst,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have htl (i : Fin k) :
      evalForms T (Fin.cons α (update β i (lieDeriv Y (β i)))) =
        evalForms T (update (Fin.cons (α := fun _ ↦ SmoothForm I Q ℝ 1) α β) i.succ
          (lieDeriv Y (β i))) := by
    congr 1; ext j; cases j using Fin.cases with
    | zero => rw [Fin.cons_zero, update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero]
    | succ r => by_cases hr : r = i <;> simp [hr]
  have h0 : evalForms T (Fin.cons (lieDeriv Y α) β) =
      evalForms T (update (Fin.cons (α := fun _ ↦ SmoothForm I Q ℝ 1) α β) 0 (lieDeriv Y α)) := by
    congr 1; ext j; cases j using Fin.cases <;> simp
  simp_rw [htl, h0]; abel

private theorem lT_lT_sub {k : ℕ} (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯)
    {T : ContravariantTensor I Q k} (hT : T.IsSymmetric) :
    lieDerivTensor Y (lieDerivTensor Z T) - lieDerivTensor Z (lieDerivTensor Y T) =
      lieDerivTensor ⟨mlieBracket I Y Z,
        VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩ T := by
  let _ : IsManifold (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (minSmoothness ℝ 2) (CotangentBundle I Q) :=
    IsManifold.of_le (n := ∞) (by simp)
  apply hom_injective_of_isSymmetric
    ((hT.lieDerivTensor Z).lieDerivTensor Y |>.sub ((hT.lieDerivTensor Y).lieDerivTensor Z))
    (hT.lieDerivTensor _)
  ext α
  have hfn (U : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
      (fun β ↦ mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (hom T) β
        (hamiltonianSection (linearFunction U) β)) = hom (lieDerivTensor U T) :=
    funext fun β ↦ mvfderiv_hom_hamiltonianSection_linearFunction T U β
  have hbr := mvfderiv_mlieBracket ((hom T).contMDiff.contMDiffAt (x := α)) (by simp)
    ((hamiltonianSection (linearFunction Y)).contMDiff.mdifferentiableAt (by simp))
    ((hamiltonianSection (linearFunction Z)).contMDiff.mdifferentiableAt (by simp))
  rw [hom_sub, ContMDiffMap.coe_sub, Pi.sub_apply,
    ← mvfderiv_hom_hamiltonianSection_linearFunction,
    ← mvfderiv_hom_hamiltonianSection_linearFunction, ← hfn Y, ← hfn Z,
    ← mvfderiv_hom_hamiltonianSection_linearFunction, ← hbr, br_ll]

/-- **Proposition 4.8(i)** (line 760): for symmetric `T : \mathcal{T}(m + 2)`,
`d(i_{X_H} \omega_T)(X_{f \circ \pi_Q}, X_{h \circ \pi_Q}) = 0`. -/
theorem mextDeriv_interior_bundleMapOfTensor_basic_basic
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ}
    {T : ContravariantTensor I Q (m + 2)} (hT : T.IsSymmetric) (V f h : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g T)).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (basicFunction f) α,
        hamiltonianSection (basicFunction h) α] = 0 := by
  rw [d1_ev _ _ _ (ι_Xb g hT V f) (ι_Xb g hT V h) α, br_bb, Pi.zero_apply,
    ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 1) rfl, sub_zero,
    mvfderiv_const_smul_field, mvfderiv_const_smul_field,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    mvfderiv_hom_hamiltonianSection_basicFunction_succ (hT.contractFirst _) f α,
    mvfderiv_hom_hamiltonianSection_basicFunction_succ (hT.contractFirst _) h α,
    contractFirst_contractFirst_comm hT]; ring

private theorem d_int_bl_aux (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    {m : ℕ} {T : ContravariantTensor I Q (m + 2)} (hT : T.IsSymmetric) (V f : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g T)).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (basicFunction f) α, hamiltonianSection (linearFunction Y) α] =
      hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction f))
          (contractFirst (flatVectorField g Y) (foulingObstruction g T))) α +
        mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
            (contractFirst (flatVectorField g Y) T))) α
          (hamiltonianSection (basicFunction f) α) := by
  let df := mextDerivₗ I 0 (SmoothForm.ofFunction f)
  let dV := mextDerivₗ I 0 (SmoothForm.ofFunction V)
  let A := (m + 1 : ℝ) • lieDerivTensor Y T - contractFirst (flatVectorField g Y)
    (foulingObstruction g T)
  let B := contractFirst dV (contractFirst (flatVectorField g Y) T)
  have hA : A.IsSymmetric := (hT.lieDerivTensor Y).smul _ |>.sub
    (hT.contractFirst_foulingObstruction g (flatVectorField g Y))
  have hf_add := DFunLike.congr_fun
    (mvfderiv_add ((hom A).contMDiff.mdifferentiableAt (x := α) (by simp))
      ((hom B).contMDiff.mdifferentiableAt (x := α) (by simp)))
    (hamiltonianSection (basicFunction f) α)
  rw [add_apply] at hf_add
  have hneg : ((pulledBackSymplecticForm (bundleMapOfTensor g T)).interior
      (hamiltonianSection (mechanicalHamiltonian g V))).1 α
      ![-(hamiltonianSection (basicFunction (evalVectorField df Y)) α)] =
      -(pulledBackSymplecticForm (bundleMapOfTensor g T)).1 α
        ![hamiltonianSection (mechanicalHamiltonian g V) α,
          hamiltonianSection (basicFunction (evalVectorField df Y)) α] := by
    rw [interior_apply, ← SmoothBundleForm.eval₂_apply, ← SmoothTwoForm.flat_apply, map_neg,
      SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply]
  rw [d1_ev _ _ _ (ι_Xb g hT V f) (ι_Xl g hT V Y) α, hf_add, mvfderiv_const_smul_field,
    smul_apply, smul_eq_mul,
    mvfderiv_hom_hamiltonianSection_basicFunction_succ hA f α,
    mvfderiv_hom_hamiltonianSection_linearFunction, br_bl, Pi.neg_apply, hneg,
    eval₂_pulledBackSymplecticForm_basic g hT]
  simp only [A, df, contractFirst_sub_right, contractFirst_smul_right, hom_sub, hom_smul, lT_cf,
    lie_d₀, hom_add, Nat.cast_add, Nat.cast_one, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Proposition 4.8(ii) at `k = 1`** (line 761): for symmetric
`T_1 : \mathcal{T} 2`, `d(i_{X_H} \omega_{T_1})(X_{f \circ \pi_Q}, X_{Y^\ell}) =
(i_{df} i_{\flat Y} R_{T_1})^{\mathrm{hom}}`. -/
theorem mextDeriv_interior_bundleMapOfTensor_basic_linear_one
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    {T₁ : ContravariantTensor I Q 2} (hT₁ : T₁.IsSymmetric) (V f : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g T₁)).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (basicFunction f) α,
        hamiltonianSection (linearFunction Y) α] =
      hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction f))
        (contractFirst (flatVectorField g Y) (foulingObstruction g T₁))) α := by
  rw [d_int_bl_aux g hT₁ V f Y α, mvfderiv_hom_hamiltonianSection_basicFunction_zero _ f α,
    add_zero]

/-- **Proposition 4.8(ii) (repaired signs, `k \ge 2`)** (line 761): for symmetric
`T : \mathcal{T}(m + 3)`, `d(i_{X_H} \omega_T)(X_{f \circ \pi_Q}, X_{Y^\ell}) =
(i_{df} i_{\flat Y} R_T)^{\mathrm{hom}} - (i_{dV} i_{df} i_{\flat Y} T)^{\mathrm{hom}}`. -/
theorem mextDeriv_interior_bundleMapOfTensor_basic_linear_of_two_le
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ}
    {T : ContravariantTensor I Q (m + 3)} (hT : T.IsSymmetric) (V f : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g T)).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (basicFunction f) α,
        hamiltonianSection (linearFunction Y) α] =
      hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction f))
          (contractFirst (flatVectorField g Y) (foulingObstruction g T))) α -
        hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
          (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction f))
            (contractFirst (flatVectorField g Y) T))) α := by
  rw [d_int_bl_aux g hT V f Y α,
    mvfderiv_hom_hamiltonianSection_basicFunction_succ ((hT.contractFirst _).contractFirst _) f α,
    contractFirst_contractFirst_comm (hT.contractFirst _)
      (mextDerivₗ I 0 (SmoothForm.ofFunction f)) (mextDerivₗ I 0 (SmoothForm.ofFunction V)),
    sub_eq_add_neg]

/-- **Proposition 4.8(iii)** (line 763): for symmetric `T : \mathcal{T}(m + 2)`,
`d(i_{X_H} \omega_T)(X_{Y^\ell}, X_{Z^\ell}) = -(L_Y i_{\flat Z} R_T - L_Z i_{\flat Y} R_T -
i_{\flat [Y, Z]} R_T)^{\mathrm{hom}} + (L_Y i_{dV} i_{\flat Z} T - L_Z i_{dV} i_{\flat Y} T -
i_{dV} i_{\flat [Y, Z]} T)^{\mathrm{hom}}`. -/
theorem mextDeriv_interior_bundleMapOfTensor_linear_linear
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {m : ℕ}
    {T : ContravariantTensor I Q (m + 2)} (hT : T.IsSymmetric) (V : C^∞⟮I, Q; ℝ⟯)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g T)).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (linearFunction Y) α,
        hamiltonianSection (linearFunction Z) α] =
      -hom (lieDerivTensor Y (contractFirst (flatVectorField g Z) (foulingObstruction g T)) -
          lieDerivTensor Z (contractFirst (flatVectorField g Y) (foulingObstruction g T)) -
          contractFirst (flatVectorField g ⟨mlieBracket I Y Z,
            VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩)
            (foulingObstruction g T)) α +
        hom (lieDerivTensor Y (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
            (contractFirst (flatVectorField g Z) T)) -
          lieDerivTensor Z (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
            (contractFirst (flatVectorField g Y) T)) -
          contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
            (contractFirst (flatVectorField g ⟨mlieBracket I Y Z,
              VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩) T)) α := by
  have hder (U W : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
      mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (⇑(hom ((m + 1 : ℝ) • lieDerivTensor W T -
            contractFirst (flatVectorField g W) (foulingObstruction g T))) +
          ⇑(hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
            (contractFirst (flatVectorField g W) T)))) α
        (hamiltonianSection (linearFunction U) α) =
        (m + 1 : ℝ) * hom (lieDerivTensor U (lieDerivTensor W T)) α -
          hom (lieDerivTensor U (contractFirst (flatVectorField g W) (foulingObstruction g T))) α +
          hom (lieDerivTensor U (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
            (contractFirst (flatVectorField g W) T))) α := by
    let T1 := (m + 1 : ℝ) • lieDerivTensor W T -
      contractFirst (flatVectorField g W) (foulingObstruction g T)
    let T2 := contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction V))
      (contractFirst (flatVectorField g W) T)
    have hadd := DFunLike.congr_fun
      (mvfderiv_add ((hom T1).contMDiff.mdifferentiableAt (x := α) (by simp))
        ((hom T2).contMDiff.mdifferentiableAt (x := α) (by simp)))
      (hamiltonianSection (linearFunction U) α)
    rw [add_apply, mvfderiv_hom_hamiltonianSection_linearFunction,
      mvfderiv_hom_hamiltonianSection_linearFunction] at hadd
    have hL1 : lieDerivTensor U T1 = (m + 1 : ℝ) • lieDerivTensor U (lieDerivTensor W T) -
        lieDerivTensor U (contractFirst (flatVectorField g W) (foulingObstruction g T)) := by
      dsimp [T1]; rw [sub_eq_add_neg, lieDerivTensor_add_right, lieDerivTensor_smul_right,
        ← neg_one_smul ℝ, lieDerivTensor_smul_right, neg_one_smul, ← sub_eq_add_neg]
    rw [hadd, hL1, hom_sub, hom_smul]; simp [T2, smul_eq_mul]
  have hjac := congrArg (fun S ↦ hom S α) (lT_lT_sub Y Z hT)
  rw [hom_sub, ContMDiffMap.coe_sub, Pi.sub_apply] at hjac
  rw [d1_ev _ _ _ (ι_Xl g hT V Y) (ι_Xl g hT V Z) α, hder Y Z, hder Z Y, br_ll, interior_apply,
    eval₂_pulledBackSymplecticForm_linear g hT]
  simp only [hom_sub, hom_smul, ContMDiffMap.coe_sub, ContMDiffMap.coe_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]; rw [← hjac]; ring

end TensorFieldCase

/-- Genuine-carrier counterexample on `Q = ℝ`, `g = dx^2`, `V(x) = x^2 / 2`,
`T_2 = \partial_x^{\otimes 3}`, `f(x) = x`, `Y = \partial_x` witnessing the repaired signs in
Proposition 4.8(ii) (`ReebCosy.tex`, line 761): `R_{T_2} = 0` and
`\Omega_{T_2}(X_{f \circ \pi_Q}, X_{Y^\ell})(\alpha) = -1 \ne +1 =
-(i_{df} i_{\flat Y} R_{T_2})^{\mathrm{hom}}(\alpha) +
(i_{dV} i_{df} i_{\flat Y} T_2)^{\mathrm{hom}}(\alpha)` at `\alpha = (1, 0)`. -/
theorem prop_4_8_ii_paper_sign_counterexample :
    ∃ (g : Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := ℝ))
      (T₂ : ContravariantTensor 𝓘(ℝ, ℝ) ℝ 3) (V f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯)
      (Y : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯)
      (α : CotangentBundle 𝓘(ℝ, ℝ) ℝ), T₂.IsSymmetric ∧
      foulingObstruction g T₂ = 0 ∧
      (mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 1
        ((pulledBackSymplecticForm (bundleMapOfTensor g T₂)).interior
          (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
        ![hamiltonianSection (basicFunction f) α, hamiltonianSection (linearFunction Y) α] = -1 ∧
      -hom (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f))
          (contractFirst (flatVectorField g Y) (foulingObstruction g T₂))) α +
        hom (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction V))
          (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f))
            (contractFirst (flatVectorField g Y) T₂))) α = 1 ∧
      (mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 1
        ((pulledBackSymplecticForm (bundleMapOfTensor g T₂)).interior
          (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
        ![hamiltonianSection (basicFunction f) α, hamiltonianSection (linearFunction Y) α] ≠
      -hom (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f))
          (contractFirst (flatVectorField g Y) (foulingObstruction g T₂))) α +
        hom (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction V))
          (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f))
            (contractFirst (flatVectorField g Y) T₂))) α := by
  let g : Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := ℝ) :=
    TauCeti.Manifold.constNondegenerateMetric (ContinuousLinearMap.mul ℝ ℝ)
      ⟨fun x y ↦ by
          rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
            ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', mul_comm]⟩
      ⟨fun _ h ↦ by
          have h1 := h 1
          rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.mul_apply', mul_one] at h1
          exact h1,
       fun _ h ↦ by
          have h1 := h 1
          rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.mul_apply', one_mul] at h1
          exact h1⟩
  let Y := constVectorField (1 : ℝ); let f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
  let V : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨fun x : ℝ ↦ (2⁻¹ : ℝ) * (x * x),
    (contDiff_const.mul (contDiff_id.mul contDiff_id)).contMDiff⟩
  let T₂ := constSymmTensor (1 : ℝ) 3
  let α : CotangentBundle 𝓘(ℝ, ℝ) ℝ := TotalSpace.mk' (ℝ →L[ℝ] ℝ) (1 : ℝ) 0
  have hT₂ : T₂.IsSymmetric := isSymmetric_constSymmTensor (1 : ℝ) 3
  have hR : foulingObstruction g T₂ = 0 :=
    foulingObstruction_constSymmTensor (ContinuousLinearMap.mul ℝ ℝ) _ _ (1 : ℝ) (m := 1)
  have hf1 : evalVectorField (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f)) Y 1 = 1 := by
    rw [evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_eq_fderiv_apply]
    change fderiv ℝ (id : ℝ → ℝ) 1 (constVectorField (1 : ℝ) 1 : ℝ) = 1
    rw [constVectorField_apply]; simp
  have hV1 : evalVectorField (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction V)) Y 1 = 1 := by
    rw [evalVectorField_apply, degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_eq_fderiv_apply]
    have hd : HasFDerivAt (fun x : ℝ ↦ (2⁻¹ : ℝ) * (x * x)) ((2⁻¹ : ℝ) •
        ((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) 1 :=
      ((hasFDerivAt_id (1 : ℝ)).mul (hasFDerivAt_id (1 : ℝ))).const_smul (2⁻¹ : ℝ)
    change fderiv ℝ (fun x : ℝ ↦ (2⁻¹ : ℝ) * (x * x)) 1 (constVectorField (1 : ℝ) 1 : ℝ) = 1
    rw [hd.fderiv, constVectorField_apply]; norm_num
  have hfl : evalVectorField (flatVectorField g Y) Y 1 = 1 := by
    rw [evalVectorField_flatVectorField]
    refine (TauCeti.Manifold.constNondegenerateMetric_apply (ContinuousLinearMap.mul ℝ ℝ) _ _
      1 (Y 1) (Y 1)).trans ?_
    exact (congrArg₂ (fun a b : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ a b)
      (constVectorField_apply (1 : ℝ) 1) (constVectorField_apply (1 : ℝ) 1)).trans (by simp)
  have hcf0 : ∀ {r : ℕ} (θ : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1),
      contractFirst θ (0 : ContravariantTensor 𝓘(ℝ, ℝ) ℝ (r + 1)) = 0 := fun _ ↦ by
    ext q ξ; simp
  have hpr : hom (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction V))
      (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f))
        (contractFirst (flatVectorField g Y) T₂))) α = 1 := by
    have h0 : (fun _ : Fin 0 ↦ α.2) =
        fun i ↦ degreeOneEquiv ((Fin.elim0 : Fin 0 → SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1) i) α.proj := by
      ext i; exact Fin.elim0 i
    have h12 : (1 : Fin 2) = Fin.succ 0 := rfl; have h13 : (1 : Fin 3) = Fin.succ 0 := rfl
    have h23 : (2 : Fin 3) = Fin.succ 1 := rfl
    rw [hom_apply, h0, ← evalForms_apply, evalForms_contractFirst, evalForms_contractFirst,
      evalForms_contractFirst, evalForms_constSymmTensor, Fin.prod_univ_three, Fin.cons_zero, h13,
      Fin.cons_succ, Fin.cons_zero, h23, Fin.cons_succ, h12, Fin.cons_succ, Fin.cons_zero,
      show α.proj = (1 : ℝ) from rfl, show constVectorField (1 : ℝ) = Y from rfl,
      hfl, hf1, hV1]
    norm_num [Nat.factorial]
  have hpaper :
      -hom (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f))
          (contractFirst (flatVectorField g Y) (foulingObstruction g T₂))) α +
        hom (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction V))
          (contractFirst (mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction f))
            (contractFirst (flatVectorField g Y) T₂))) α = 1 := by
    rw [hR]
    simp_rw [hcf0]
    rw [hom_zero, ContMDiffMap.coe_zero, Pi.zero_apply, neg_zero, zero_add, hpr]
  have hval : (mextDerivₗ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g T₂)).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (basicFunction f) α, hamiltonianSection (linearFunction Y) α] = -1 := by
    rw [mextDeriv_interior_bundleMapOfTensor_basic_linear_of_two_le g hT₂, hR]
    simp_rw [hcf0]
    rw [hom_zero, ContMDiffMap.coe_zero, Pi.zero_apply, zero_sub, hpr]
  exact ⟨g, T₂, V, f, Y, α, hT₂, hR, hval, hpaper, by rw [hval, hpaper]; norm_num⟩

end Papers.arxiv_2607_17407
