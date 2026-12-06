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

public import Papers.arxiv_2607_17407.FoulingMaps
public import Papers.arxiv_2607_17407.HomogeneousTensors
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.PseudoRiemannian.Geodesic

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Vector-Field Fouling Maps, Musical Lowering, and Projection Calculus

This module formalizes Section 4.1 and the coordinate-free
projection and Liouville-form formulas needed throughout Section 4 of `ReebCosy.tex`
(`arXiv:2607.17407v2`):

1. **Musical lowering `flatTensorOne` and Lemma 4.3**: `R_{T_0}(\alpha, \beta)`
   `= d(\flat T_0)(\sharp\alpha, \sharp\beta)` and equivalence of `R_{T_0} = 0` with
   `d(\flat T_0) = 0`.
2. **Coordinate-free projection and Liouville-form calculus**: `d\pi_Q(X_K) = d\pi_Q(X_H) =`
   `\sharp\alpha`, contractions of `\Psi_T^* \Theta_Q` with `X_{f \circ \pi_Q}`, `X_{Y^\ell}`,
   `X_H`, and `[X_H, X_{Y^\ell}]`.
3. **Vector-field (`k = 0`) case**: Proposition 4.4, Corollary 4.5, and a
   compiling counterexample (`prop_4_4_ii_paper_sign_counterexample`) on `EuclideanSpace ℝ (Fin 2)`
   to the paper's sign in Proposition 4.4(ii).
4. **Canonical flat-space helpers**: `euclideanMetric2`, `constVectorField`, and
   `constSymmTensor` for downstream Section 4 counterexamples and Section 5 (`E^2`).

## Main declarations

- `Papers.arxiv_2607_17407.flatTensorOne`,
  `Papers.arxiv_2607_17407.mextDeriv_flatTensorOne_eval`,
  `Papers.arxiv_2607_17407.ofVectorField_sharpOneForm_flatTensorOne`
- `Papers.arxiv_2607_17407.vectorObstruction_eq_mextDeriv_flat`,
  `Papers.arxiv_2607_17407.vectorObstruction_eq_zero_iff_isClosed_flat`
- `Papers.arxiv_2607_17407.mfderiv_proj_hamiltonianSection_kineticEnergy`,
  `Papers.arxiv_2607_17407.mfderiv_proj_hamiltonianSection_mechanical`
- `Papers.arxiv_2607_17407.pulledBackSymplecticForm_ofVectorField`,
  `Papers.arxiv_2607_17407.mextDeriv_interior_ofVectorField_basic_basic`,
  `Papers.arxiv_2607_17407.mextDeriv_interior_ofVectorField_basic_linear`,
  `Papers.arxiv_2607_17407.mextDeriv_interior_ofVectorField_linear_linear`,
  `Papers.arxiv_2607_17407.isFoulingMap_ofVectorField_iff`,
  `Papers.arxiv_2607_17407.isFoulingMap_ofVectorField_iff_isClosed_flat`,
  `Papers.arxiv_2607_17407.isClosed_flat_pulledBackSymplecticForm_eq_zero`
- `Papers.arxiv_2607_17407.prop_4_4_ii_paper_sign_counterexample`
- `Papers.arxiv_2607_17407.euclideanMetric2`, `Papers.arxiv_2607_17407.constVectorField`,
  `Papers.arxiv_2607_17407.constSymmTensor`,
  `Papers.arxiv_2607_17407.foulingObstruction_constSymmTensor`

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Section 4.1
  (lines 566–718).

## Formalization notes

- Proposition 4.4(ii) (`ReebCosy.tex`, line 638): under `i_{X_H} \omega_Q = dH`,
  `d(i_{X_H} \omega_{T_0})(X_{f \circ \pi_Q}, X_{Y^\ell}) = -(i_{\flat Y} R_{T_0})(f) \circ \pi_Q`,
  not `+(i_{\flat Y} R_{T_0})(f) \circ \pi_Q`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec lieDeriv interior_apply
  isClosed_mextDerivₗ coe_ofFunction isClosed_iff_mextDerivₗ_eq_zero neg_toRoughForm
  add_toRoughForm smul_toRoughForm mextDerivₗ_mpullback)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms
  isSymmetric_of_le_one ofMultilinearForms)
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

private theorem vec1 {α : Type*} (v : Fin 1 → α) : v = ![v 0] :=
  funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl

private theorem vec2 {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private theorem closed_of_d {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
    (θ : SmoothForm I Q ℝ 1)
    (h : ∀ Y Z : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯, ∀ q : Q,
      (mextDerivₗ I 1 θ).1 q ![Y q, Z q] = 0) : θ.IsClosed := by
  rw [isClosed_iff_mextDerivₗ_eq_zero]; ext q v
  obtain ⟨Y, hY⟩ := evalLinearMap_surjective (I := I) (F := E) (V := TangentSpace I) ∞ q (v 0)
  obtain ⟨Z, hZ⟩ := evalLinearMap_surjective (I := I) (F := E) (V := TangentSpace I) ∞ q (v 1)
  rw [evalLinearMap_apply] at hY hZ; rw [vec2 v, ← hY, ← hZ]; exact h Y Z q

private theorem ex_mvf_eq {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace Q] [ChartedSpace H Q] [T2Space Q] [IsManifold I ∞ Q]
    (q₀ : Q) (ξ : TangentSpace I q₀ →L[ℝ] ℝ) :
    ∃ f : C^∞⟮I, Q; ℝ⟯, mvfderiv I f q₀ = ξ := by
  let ρ : SmoothBumpFunction I q₀ := Classical.arbitrary _
  let ξE : E →L[ℝ] ℝ := ξ
  let g : Q → ℝ := fun q ↦ ξE (extChartAt I q₀ q - extChartAt I q₀ q₀)
  let f : C^∞⟮I, Q; ℝ⟯ := ⟨fun q ↦ ρ q • g q, ρ.contMDiff_smul
    (ξE.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.sub contMDiffOn_const))⟩
  have hfg : (f : Q → ℝ) =ᶠ[𝓝 q₀] g := by
    filter_upwards [ρ.eventuallyEq_one] with q hq
    have hq1 : ρ q = 1 := hq; change ρ q • g q = g q; rw [hq1, one_smul]
  have hext : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I q₀) q₀ (ContinuousLinearMap.id ℝ E) := by
    have hd := ((contMDiffAt_extChartAt' (I := I) (n := ∞)
      (mem_chart_source H q₀)).mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [TauCeti.mfderiv_extChartAt_eq_id] at hd
  have hg : HasMFDerivAt I 𝓘(ℝ, ℝ) g q₀ (ξE.comp (ContinuousLinearMap.id ℝ E - 0)) :=
    ξE.hasFDerivAt.hasMFDerivAt.comp q₀ (hext.sub (hasMFDerivAt_const (extChartAt I q₀ q₀) q₀))
  refine ⟨f, ?_⟩; ext u
  rw [hfg.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply, hg.mfderiv]
  change ξE (((ContinuousLinearMap.id ℝ E - 0) : E →L[ℝ] E) (u : E)) = ξ u
  rw [sub_zero]; rfl

end Helpers

/-! ### Musical lowering of `(1, 0)`-tensor fields (`flatTensorOne`) -/

section FlatTensorOne

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
  [T2Space Q] [IsManifold I ∞ Q]

/-- Musical lowering `♭ : 𝒯 1 → Ω¹(Q)` sending a `(1, 0)`-tensor field `S` to the smooth
`1`-form `v ↦ S_q(g_q(v, ·))`. -/
def flatTensorOne (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (S : ContravariantTensor I Q 1) : SmoothForm I Q ℝ 1 :=
  degreeOneEquiv.symm ⟨fun q ↦ ((S q).toContinuousLinearMap 0 0).comp (g q), fun q₀ ↦ by
    set e := trivializationAt E (TangentSpace I) q₀; let B := Module.finBasis ℝ E
    set e' := trivializationAt ℝ (Bundle.Trivial Q ℝ) q₀
    have hq₀ : q₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) q₀
    refine ((Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (n := ∞) (e := e)
      (e' := e') (b := B) (f := fun y : Q ↦ y) (u := e.baseSet) contMDiffOn_id
      (fun q hq ↦ ⟨hq, by simp [e', Trivial.fiberBundle_trivializationAt']⟩) fun j q hq ↦ ?_)
      q₀ hq₀).contMDiffAt (e.open_baseSet.mem_nhds hq₀)
    refine ContMDiffAt.contMDiffWithinAt (Bundle.contMDiffAt_totalSpace_iff.mpr
      ⟨(contMDiffAt_id : ContMDiffAt I I ∞ (fun y : Q ↦ y) q), ?_⟩)
    refine (S.contMDiffAt_apply contMDiffAt_id fun _ ↦ (g.contMDiff q).clm_bundle_apply
      (contMDiffAt_localFrame_of_mem ∞ e B j hq)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply,
      ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply]
    congr 1; funext i; fin_cases i; simp⟩

/-- Evaluation of `degreeOneEquiv (flatTensorOne g S)` at a point `q : Q`. -/
@[simp] theorem degreeOneEquiv_flatTensorOne
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (S : ContravariantTensor I Q 1) (q : Q) :
    degreeOneEquiv (flatTensorOne g S) q = ((S q).toContinuousLinearMap 0 0).comp (g q) := by
  dsimp only [flatTensorOne]
  exact congrArg (fun s : Cₛ^∞⟮I; E →L[ℝ] ℝ, (fun y : Q ↦ TangentSpace I y →L[ℝ] ℝ)⟯ ↦ s q)
    (degreeOneEquiv.apply_symm_apply _)

/-- Pointwise evaluation of `flatTensorOne g S` on a tangent vector `v`. -/
theorem flatTensorOne_apply (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (S : ContravariantTensor I Q 1) (q : Q) (v : TangentSpace I q) :
    (flatTensorOne g S).1 q ![v] = S q ![g q v] := by
  rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_flatTensorOne,
    ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply]
  congr 1; funext i; fin_cases i; simp

/-- Lowering `ofVectorField X` agrees with `flatVectorField g X`. -/
@[simp] theorem flatTensorOne_ofVectorField
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    flatTensorOne g (ofVectorField X) = flatVectorField g X := by
  apply degreeOneEquiv.injective; ext q v
  rw [degreeOneEquiv_apply_apply_vec, flatTensorOne_apply,
    ofVectorField_apply, Matrix.cons_val_zero, g.apply_comm, degreeOneEquiv_flatVectorField]

/-- Lowering the zero `(1, 0)`-tensor yields `0`. -/
@[simp] theorem flatTensorOne_zero
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) :
    flatTensorOne g (0 : ContravariantTensor I Q 1) = 0 := by
  apply degreeOneEquiv.injective; ext q v; simp

/-- Lowering is additive on `(1, 0)`-tensor fields. -/
@[simp] theorem flatTensorOne_add
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (S₁ S₂ : ContravariantTensor I Q 1) :
    flatTensorOne g (S₁ + S₂) = flatTensorOne g S₁ + flatTensorOne g S₂ := by
  apply degreeOneEquiv.injective; ext q v
  rw [degreeOneEquiv_apply_apply_vec, flatTensorOne_apply, ContravariantTensor.add_apply,
    add_apply, map_add, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, degreeOneEquiv_apply_apply_vec,
    degreeOneEquiv_apply_apply_vec, flatTensorOne_apply, flatTensorOne_apply]

/-- Lowering is `ℝ`-homogeneous on `(1, 0)`-tensor fields. -/
@[simp] theorem flatTensorOne_smul
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (c : ℝ)
    (S : ContravariantTensor I Q 1) :
    flatTensorOne g (c • S) = c • flatTensorOne g S := by
  apply degreeOneEquiv.injective; ext q v
  rw [degreeOneEquiv_apply_apply_vec, flatTensorOne_apply, ContravariantTensor.smul_apply,
    smul_apply, smul_eq_mul, map_smul, ContMDiffSection.coe_smul,
    Pi.smul_apply, smul_apply, degreeOneEquiv_apply_apply_vec,
    flatTensorOne_apply, smul_eq_mul]

/-- Evaluating `d(\flat S)` on smooth vector fields `(Y, Z)` via Palais's formula. -/
theorem mextDeriv_flatTensorOne_eval
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (S : ContravariantTensor I Q 1) (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (q : Q) :
    (mextDerivₗ I 1 (flatTensorOne g S)).1 q ![Y q, Z q] =
      mvfderiv I (evalForms S ![flatVectorField g Z]) q (Y q) -
        mvfderiv I (evalForms S ![flatVectorField g Y]) q (Z q) -
        evalForms S ![flatVectorField g ⟨mlieBracket I Y Z,
          VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩] q := by
  have hfn (W : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
      (fun y ↦ (flatTensorOne g S).1 y ![W y]) = evalForms S ![flatVectorField g W] :=
    funext fun y ↦ by
      rw [flatTensorOne_apply, evalForms_apply]; congr 1; funext i; fin_cases i; simp
  rw [d1_ev _ Y Z (hfn Y) (hfn Z) q, flatTensorOne_apply, evalForms_apply]
  congr 2; funext i; fin_cases i; simp

/-- Every smooth `(1, 0)`-tensor field `S` is recovered as `ofVectorField (\sharp(\flat S))`. -/
theorem ofVectorField_sharpOneForm_flatTensorOne
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (S : ContravariantTensor I Q 1) :
    ofVectorField (sharpOneForm g (flatTensorOne g S)) = S := by
  ext q ξ; rw [ofVectorField_apply, sharpOneForm_apply]
  have h1 : ξ 0 ((g q).inverse (degreeOneEquiv (flatTensorOne g S) q)) =
      degreeOneEquiv (flatTensorOne g S) q ((g q).inverse (ξ 0)) := by
    rw [← dualMetric_def, ← dualMetric_def, dualMetric_symm]
  rw [h1, degreeOneEquiv_apply_apply_vec, flatTensorOne_apply,
    (g.isInvertible q).self_apply_inverse]; congr 1; funext i; fin_cases i; rfl

end FlatTensorOne

/-! ### Lemma 4.3:
`R_{T_0}(\alpha, \beta) = d(\flat T_0)(\sharp\alpha, \sharp\beta)` -/

section VectorObstructionLemma

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
  [T2Space Q] [IsManifold I ∞ Q]

/-- **Lemma 4.3** (Eq. (4.12), lines 609–630): for `T_0 \in \mathfrak{X}(Q)` and
`\alpha, \beta \in \Omega^1(Q)`,
`R_{T_0}(\alpha, \beta) = d(\flat T_0)(\sharp\alpha, \sharp\beta)`. -/
theorem vectorObstruction_eq_mextDeriv_flat
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α β : SmoothForm I Q ℝ 1) (q : Q) :
    evalForms (vectorObstruction g T₀) ![α, β] q =
      (mextDerivₗ I 1 (flatVectorField g T₀)).1 q
        ![sharpOneForm g α q, sharpOneForm g β q] := by
  let X := sharpOneForm g α; let Z := sharpOneForm g β
  have hX := X.contMDiff.mdifferentiableAt (x := q) (by simp)
  have hZ := Z.contMDiff.mdifferentiableAt (x := q) (by simp)
  have hT₀ := T₀.contMDiff.mdifferentiableAt (x := q) (by simp)
  have hmc1 := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hT₀ hZ
    (X q)
  have hmc2 := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hT₀ hX
    (Z q)
  have htors := (congrArg₂ (· - · : ℝ → ℝ → ℝ)
    (g.two_apply_leviCivitaConnection_eq_koszul hX hZ hT₀)
    (g.two_apply_leviCivitaConnection_eq_koszul hZ hX hT₀)).trans
    g.koszul_sub_koszul_swap_first_two
  have hfn (W : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
      (fun y ↦ (flatVectorField g T₀).1 y ![W y]) = fun y ↦ g y (T₀ y) (W y) :=
    funext fun y ↦ by rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_flatVectorField]
  have hp (γ : SmoothForm I Q ℝ 1) (v : TangentSpace I q) :
      degreeOneEquiv γ q v = g q v (sharpOneForm g γ q) := by
    rw [sharpOneForm_apply, g.apply_comm, (g.isInvertible q).self_apply_inverse]
  rw [d1_ev _ X Z (hfn X) (hfn Z) q, ← degreeOneEquiv_apply_apply_vec,
    degreeOneEquiv_flatVectorField, evalForms_vectorObstruction_apply,
    g.apply_comm q (T₀ q) (mlieBracket I X Z q), hp α, hp β]
  rw [g.apply_comm q (T₀ q)] at hmc1 hmc2; linarith

/-- Skew-symmetry of `vectorObstruction g T₀`. -/
theorem vectorObstruction_antisymm
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α β : SmoothForm I Q ℝ 1) :
    evalForms (vectorObstruction g T₀) ![α, β] = -evalForms (vectorObstruction g T₀) ![β, α] := by
  ext q; rw [ContMDiffMap.coe_neg, Pi.neg_apply, evalForms_vectorObstruction_apply,
    evalForms_vectorObstruction_apply]; ring

/-- Vanishing of `R_{T₀}` is equivalent to closedness of `\flat T₀`. -/
theorem vectorObstruction_eq_zero_iff_isClosed_flat
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    vectorObstruction g T₀ = 0 ↔ (flatVectorField g T₀).IsClosed := by
  refine ⟨fun h ↦ closed_of_d _ fun Y Z q ↦ ?_, fun h ↦ ?_⟩
  · rw [← sharpOneForm_flatVectorField g Y, ← sharpOneForm_flatVectorField g Z,
      ← vectorObstruction_eq_mextDeriv_flat, h, evalForms_zero]; rfl
  · rw [isClosed_iff_mextDerivₗ_eq_zero] at h; rw [ext_evalForms]; intro α; ext q
    rw [vec2 α, vectorObstruction_eq_mextDeriv_flat, h]; simp

end VectorObstructionLemma

/-! ### Projection and Liouville-form calculus on `T*Q` -/

section ProjectionAndLiouville

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

private theorem eval₂_ωQ (α : CotangentBundle I Q)
    (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I Q) α v w =
      (w : E × (E →L[ℝ] ℝ)).2 (v : E × (E →L[ℝ] ℝ)).1 -
        (v : E × (E →L[ℝ] ℝ)).2 (w : E × (E →L[ℝ] ℝ)).1 :=
  (CotangentBundle.eval₂_symplecticForm α v w).trans (strongDualCotangentSymplecticForm_apply _ _)

private theorem mvf_vert (F : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯)
    (α : CotangentBundle I Q) (ξ : E →L[ℝ] ℝ) :
    mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) F α (ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ) ξ) =
      fderiv ℝ (fun p : E →L[ℝ] ℝ ↦ F (mkCot α.proj p)) (α.2 : E →L[ℝ] ℝ) ξ := by
  let p₀ : E →L[ℝ] ℝ := α.2; let ι : (E →L[ℝ] ℝ) → CotangentBundle I Q := fun p ↦ mkCot α.proj p
  have hι : ι p₀ = α := by cases α; rfl
  have hc := ((F.contMDiff.mdifferentiableAt (by simp) (x := ι p₀)).hasMFDerivAt).comp p₀
    (CotangentBundle.hasMFDerivAt_mk (I := I) α.proj
      (hasMFDerivAt_id (I := 𝓘(ℝ, E →L[ℝ] ℝ)) p₀))
  have hd : DifferentiableAt ℝ (F ∘ ι) p₀ := by
    simpa [writtenInExtChartAt, differentiableWithinAt_univ] using hc.2.differentiableWithinAt
  let wξ : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α := ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ) ξ
  change mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) F α wξ = _
  rw [mvfderiv_apply_eq_mfderiv_apply, ← hι]
  exact DFunLike.congr_fun (hc.mfderiv.symm.trans hd.hasFDerivAt.hasMFDerivAt.mfderiv) ξ

private theorem diff_half (S : ContravariantTensor I Q 2) (q : Q) (p₀ : E →L[ℝ] ℝ) :
    DifferentiableAt ℝ (fun p : E →L[ℝ] ℝ ↦ (2⁻¹ : ℝ) * S q (fun _ : Fin 2 ↦ p)) p₀ := by
  let SE : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ (E →L[ℝ] ℝ)) ℝ :=
    (S q).compContinuousLinearMap (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
  let diag : (E →L[ℝ] ℝ) →L[ℝ] (Fin 2 → (E →L[ℝ] ℝ)) :=
    ContinuousLinearMap.pi (fun _ ↦ ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
  have hd : HasFDerivAt (fun p : E →L[ℝ] ℝ ↦ SE (fun _ ↦ p))
      ((SE.linearDeriv (fun _ ↦ p₀)).comp diag) p₀ :=
    (SE.hasFDerivAt (fun _ ↦ p₀)).comp p₀ diag.hasFDerivAt
  change DifferentiableAt ℝ ((2⁻¹ : ℝ) • fun p : E →L[ℝ] ℝ ↦ SE (fun _ ↦ p)) p₀
  exact (hd.const_smul (2⁻¹ : ℝ)).differentiableAt

private theorem fderiv_half {S : ContravariantTensor I Q 2} (hS : S.IsSymmetric)
    (q : Q) (p₀ ξ : E →L[ℝ] ℝ) :
    fderiv ℝ (fun p : E →L[ℝ] ℝ ↦ (2⁻¹ : ℝ) * S q (fun _ : Fin 2 ↦ p)) p₀ ξ = S q ![p₀, ξ] := by
  let SE : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ (E →L[ℝ] ℝ)) ℝ :=
    (S q).compContinuousLinearMap (fun _ : Fin 2 ↦ ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
  let diag : (E →L[ℝ] ℝ) →L[ℝ] (Fin 2 → (E →L[ℝ] ℝ)) :=
    ContinuousLinearMap.pi (fun _ ↦ ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
  have hd : HasFDerivAt (fun p : E →L[ℝ] ℝ ↦ SE (fun _ ↦ p))
      ((SE.linearDeriv (fun _ ↦ p₀)).comp diag) p₀ :=
    (SE.hasFDerivAt (fun _ ↦ p₀)).comp p₀ diag.hasFDerivAt
  rw [show (fun p : E →L[ℝ] ℝ ↦ (2⁻¹ : ℝ) * S q (fun _ : Fin 2 ↦ p)) =
      (2⁻¹ : ℝ) • fun p : E →L[ℝ] ℝ ↦ SE (fun _ ↦ p) from rfl, fderiv_const_smul_field]
  change (2⁻¹ : ℝ) * fderiv ℝ (fun p : E →L[ℝ] ℝ ↦ SE (fun _ ↦ p)) p₀ ξ = S q ![p₀, ξ]
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  let p' : TangentSpace I q →L[ℝ] ℝ := p₀; let ξ' : TangentSpace I q →L[ℝ] ℝ := ξ
  change (2⁻¹ : ℝ) * ∑ i : Fin 2, S q (update (fun _ ↦ p') i ξ') = S q ![p', ξ']
  rw [Fin.sum_univ_two, show update (fun _ : Fin 2 ↦ p') 0 ξ' = ![p', ξ'] ∘ Equiv.swap 0 1 from by
      ext i; fin_cases i <;> rfl, (isSymmetric_iff S).mp hS q (Equiv.swap 0 1) ![p', ξ'],
    show update (fun _ : Fin 2 ↦ p') 1 ξ' = ![p', ξ'] from by ext i; fin_cases i <;> rfl]; ring

variable [FiniteDimensional ℝ E]

private theorem eval_dπ_H (F : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I Q; ℝ⟯)
    (α : CotangentBundle I Q) (ξ : E →L[ℝ] ℝ) :
    ξ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α (hamiltonianSection F α) : E) =
      fderiv ℝ (fun p : E →L[ℝ] ℝ ↦ F (mkCot α.proj p)) (α.2 : E →L[ℝ] ℝ) ξ := by
  let wξ : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α := ContinuousLinearMap.inr ℝ E (E →L[ℝ] ℝ) ξ
  have hs := (CotangentBundle.isSymplectic_symplecticForm
    (I := I) (M := Q)).isNondegenerate.eval₂_hamiltonianVectorField F α wξ
  rw [eval₂_ωQ, ← hamiltonianSection_apply] at hs
  let vF : E × (E →L[ℝ] ℝ) := hamiltonianSection F α
  change ξ vF.1 - vF.2 (0 : E) = mvfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) F α wξ at hs
  rw [map_zero, sub_zero] at hs; rw [Bundle.mfderiv_proj]; exact hs.trans (mvf_vert F α ξ)

private theorem snoc_cons_helper {α : Type*} {k : ℕ} (v : Fin k → α) (x : α) :
    Fin.snoc v x = Fin.cons x v ∘
      ({ toFun := Fin.lastCases 0 Fin.succ
         invFun := Fin.cases (Fin.last k) Fin.castSucc
         left_inv := fun i ↦ by cases i using Fin.lastCases <;> simp
         right_inv := fun i ↦ by cases i using Fin.cases <;> simp } :
        Equiv.Perm (Fin (k + 1))) := by
  ext i; cases i using Fin.lastCases <;> simp

variable [T2Space Q]

omit [T2Space Q] in
/-- Under the tangent bundle projection `T \pi_Q : T(T^* Q) \to TQ`, the geodesic spray `X_K`
projects to `\alpha_q \mapsto \sharp\alpha_q`. -/
theorem mfderiv_proj_hamiltonianSection_kineticEnergy
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (α : CotangentBundle I Q) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α
        (hamiltonianSection (kineticEnergy g) α) = (g α.proj).inverse α.2 := by
  let b := Module.finBasis ℝ E; let p₀ : E →L[ℝ] ℝ := α.2
  change (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α
    (hamiltonianSection (kineticEnergy g) α) : E) = (g α.proj).inverse α.2
  refine b.ext_elem fun i ↦ ?_; let ξ := (b.coord i).toContinuousLinearMap
  change ξ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α
    (hamiltonianSection (kineticEnergy g) α) : E) = ξ ((g α.proj).inverse p₀)
  have hkin : (fun p : E →L[ℝ] ℝ ↦ kineticEnergy g (mkCot α.proj p)) =
      fun p : E →L[ℝ] ℝ ↦ (2⁻¹ : ℝ) * dualMetricTensor g α.proj (fun _ : Fin 2 ↦ p) := by
    ext p; let p' : TangentSpace I α.proj →L[ℝ] ℝ := p
    let qp : Fin 2 → TangentSpace I α.proj →L[ℝ] ℝ := fun _ ↦ p'
    rw [kineticEnergy_apply g (mkCot _ p'), show dualMetric g (mkCot α.proj p').proj
      (mkCot α.proj p').2 (mkCot α.proj p').2 = dualMetric g α.proj (qp 0) (qp 1) from rfl,
      ← dualMetricTensor_apply]
  rw [eval_dπ_H, hkin, fderiv_half (isSymmetric_dualMetricTensor g) α.proj p₀ ξ,
    dualMetricTensor_apply]; exact dualMetric_def g α.proj p₀ ξ

omit [T2Space Q] in
/-- Splitting `X_{K + V \circ \pi_Q} = X_K + X_{V \circ \pi_Q}` for mechanical Hamiltonians. -/
theorem hamiltonianSection_mechanicalHamiltonian
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (V : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) :
    hamiltonianSection (mechanicalHamiltonian g V) α =
      hamiltonianSection (kineticEnergy g) α + hamiltonianSection (basicFunction V) α := by
  rw [hamiltonianSection_apply, hamiltonianSection_apply, hamiltonianSection_apply,
    mechanicalHamiltonian_def]
  exact SmoothTwoForm.hamiltonianVectorField_add ((kineticEnergy g).contMDiff.mdifferentiableAt
    (by simp)) ((basicFunction V).contMDiff.mdifferentiableAt (by simp))

omit [T2Space Q] in
/-- Under `T \pi_Q : T(T^* Q) \to TQ`, the mechanical Hamiltonian vector field `X_H` projects to
`\alpha_q \mapsto \sharp\alpha_q`. -/
theorem mfderiv_proj_hamiltonianSection_mechanical
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (V : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α
        (hamiltonianSection (mechanicalHamiltonian g V) α) = (g α.proj).inverse α.2 := by
  rw [hamiltonianSection_mechanicalHamiltonian, map_add,
    mfderiv_proj_hamiltonianSection_kineticEnergy, mfderiv_proj_hamiltonianSection_basicFunction,
    add_zero]

/-- Pointwise evaluation of `\Psi_T^* \Theta_Q`. -/
theorem pulledBackLiouvilleForm_bundleMapOfTensor_apply
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    (T : ContravariantTensor I Q (k + 1)) (α : CotangentBundle I Q)
    (X : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    (pulledBackLiouvilleForm (bundleMapOfTensor g T)).1 α ![X] =
      (bundleMapOfTensor g T).fiberMap α
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α X) :=
  pulledBackLiouvilleForm_apply (bundleMapOfTensor g T) α X

/-- Contraction of `\Psi_T^* \Theta_Q` with `X_{f \circ \pi_Q}` vanishes. -/
@[simp] theorem pulledBackLiouvilleForm_bundleMapOfTensor_interior_basic
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    (T : ContravariantTensor I Q (k + 1)) (f : C^∞⟮I, Q; ℝ⟯) :
    (pulledBackLiouvilleForm (bundleMapOfTensor g T)).interior
      (hamiltonianSection (basicFunction f)) = 0 := by
  ext α v; rw [Subsingleton.elim v 0, ← ev1_int0, pulledBackLiouvilleForm_apply,
    mfderiv_proj_hamiltonianSection_basicFunction, map_zero]; rfl

/-- Contraction of `\Psi_T^* \Theta_Q` with `X_{Y^\ell}` equals `(i_{\flat Y} T)^{\mathrm{hom}}`
when `T` is symmetric. -/
theorem pulledBackLiouvilleForm_bundleMapOfTensor_interior_linear
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    {T : ContravariantTensor I Q (k + 1)} (hT : T.IsSymmetric)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    (pulledBackLiouvilleForm (bundleMapOfTensor g T)).interior
        (hamiltonianSection (linearFunction Y)) =
      SmoothForm.ofFunction (hom (contractFirst (flatVectorField g Y) T)) := by
  ext α v; rw [Subsingleton.elim v 0, ← ev1_int0, pulledBackLiouvilleForm_apply,
    mfderiv_proj_hamiltonianSection_linearFunction, bundleMapOfTensor_fiberMap_apply,
    coe_ofFunction, RoughForm.ofFunction_apply, hom_apply, contractFirst_apply,
    degreeOneEquiv_flatVectorField, snoc_cons_helper, (isSymmetric_iff T).mp hT α.proj _]

/-- Contraction of `\Psi_T^* \Theta_Q` with `X_H` equals `(k + 1) T^{\mathrm{hom}}`. -/
@[simp] theorem pulledBackLiouvilleForm_bundleMapOfTensor_interior_mechanical
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    (T : ContravariantTensor I Q (k + 1)) (V : C^∞⟮I, Q; ℝ⟯) :
    (pulledBackLiouvilleForm (bundleMapOfTensor g T)).interior
        (hamiltonianSection (mechanicalHamiltonian g V)) =
      (k + 1 : ℝ) • SmoothForm.ofFunction (hom T) := by
  ext α v; rw [Subsingleton.elim v 0, ← ev1_int0, pulledBackLiouvilleForm_apply,
    mfderiv_proj_hamiltonianSection_mechanical, bundleMapOfTensor_fiberMap_apply,
    (g.isInvertible α.proj).self_apply_inverse, smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, coe_ofFunction, RoughForm.ofFunction_apply, hom_apply,
    smul_eq_mul, show Fin.snoc (fun _ : Fin k ↦ α.2) α.2 = fun _ : Fin (k + 1) ↦ α.2 from by
      ext i; cases i using Fin.lastCases <;> simp, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv]
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]

private theorem pb_mech_lin [I.Boundaryless]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) (V : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    (CotangentBundle.symplecticForm I Q).poissonBracket
        (mechanicalHamiltonian g V) (linearFunction Y) =
      ⇑(hom (lieDerivTensor Y (dualMetricTensor g)) +
        basicFunction (evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction V)) Y)) := by
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := Q)).isNondegenerate
  ext α; rw [mechanicalHamiltonian_def]
  change (CotangentBundle.symplecticForm I Q).poissonBracket
    (⇑(kineticEnergy g) + ⇑(basicFunction V)) (linearFunction Y) α = _
  rw [(CotangentBundle.symplecticForm I Q).poissonBracket_add_left
      ((kineticEnergy g).contMDiff.mdifferentiableAt (by simp))
      ((basicFunction V).contMDiff.mdifferentiableAt (by simp)),
    hnd.poissonBracket_eq_mvfderiv (kineticEnergy g), ← hamiltonianSection_apply,
    ← hom_dualMetricTensor g, mvfderiv_hom_hamiltonianSection_linearFunction,
    poissonBracket_basicFunction_linearFunction]; rfl

/-- Evaluating `\Psi_T^* \Theta_Q` on `[X_H, X_{Y^\ell}]` yields
`-(L_Y g^*)(\alpha, \Psi_T(\alpha))`. -/
theorem pulledBackLiouvilleForm_bundleMapOfTensor_mlieBracket_mechanical_linear [I.Boundaryless]
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) {k : ℕ}
    (T : ContravariantTensor I Q (k + 1)) (V : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (pulledBackLiouvilleForm (bundleMapOfTensor g T)).1 α
        ![mlieBracket (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (hamiltonianSection (mechanicalHamiltonian g V))
          (hamiltonianSection (linearFunction Y)) α] =
      -(lieDerivTensor Y (dualMetricTensor g)) α.proj
        ![α.2, (bundleMapOfTensor g T).fiberMap α] := by
  rw [pulledBackLiouvilleForm_apply, mlieBracket_hamiltonianSection, Pi.neg_apply, map_neg,
    pb_mech_lin]
  set F := hom (lieDerivTensor Y (dualMetricTensor g)) +
    basicFunction (evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction V)) Y)
  rw [show (CotangentBundle.symplecticForm I Q).hamiltonianVectorField ⇑F α =
    hamiltonianSection F α from (hamiltonianSection_apply F α).symm, map_neg]; congr 1
  let p₀ : E →L[ℝ] ℝ := α.2; let ξE : E →L[ℝ] ℝ := (bundleMapOfTensor g T).fiberMap α
  let S := lieDerivTensor Y (dualMetricTensor g)
  let c₀ := evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction V)) Y α.proj
  have hF : (fun p : E →L[ℝ] ℝ ↦ F (mkCot α.proj p)) =
      (fun p : E →L[ℝ] ℝ ↦ (2⁻¹ : ℝ) * S α.proj (fun _ : Fin 2 ↦ p)) + fun _ ↦ c₀ := by
    ext p; dsimp [F, c₀, TotalSpace.mk']; rw [hom_apply]; norm_num [Nat.factorial]; rfl
  have hed := eval_dπ_H F α ξE
  change ξE (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α (hamiltonianSection F α) : E) =
    S α.proj ![p₀, ξE]
  rw [hed, hF, fderiv_add (diff_half S α.proj p₀) (differentiableAt_const c₀),
    add_apply, fderiv_const_apply, zero_apply, add_zero,
    fderiv_half ((isSymmetric_dualMetricTensor g).lieDerivTensor Y) α.proj p₀ ξE]

end ProjectionAndLiouville

/-! ### Canonical flat-space metrics, constant vector fields, and symmetric constant tensors -/

section FlatExamples

/-- Canonical flat Euclidean metric `dx^2 + dy^2` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclideanMetric2 : Manifold.ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.Manifold.constNondegenerateMetric (innerSL ℝ)
    ⟨fun u v ↦ by change inner ℝ u v = inner ℝ v u; exact real_inner_comm _ _⟩
    ⟨fun x h ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp (by
        have hx := h x; rw [ContinuousLinearMap.toBilinForm_apply, innerSL_apply_apply] at hx
        exact hx),
     fun x h ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp (by
        have hx := h x; rw [ContinuousLinearMap.toBilinForm_apply, innerSL_apply_apply] at hx
        exact hx)⟩

/-- Pointwise evaluation of `euclideanMetric2` equals the standard inner product on `ℝ^2`. -/
@[simp] theorem euclideanMetric2_apply (x : EuclideanSpace ℝ (Fin 2))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    euclideanMetric2 x u v =
      inner ℝ (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :=
  (TauCeti.Manifold.constNondegenerateMetric_apply (innerSL ℝ) _ _ x u v).trans
    (innerSL_apply_apply (𝕜 := ℝ) (u : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)))

/-- Constant smooth vector field on a normed model space `E`. -/
def constVectorField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E) :
    Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯ :=
  ⟨fun _ ↦ u, (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const⟩

/-- Evaluation of `constVectorField u` at any point returns `u`. -/
@[simp] theorem constVectorField_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u q : E) : (constVectorField u q : E) = u := by
  rw [constVectorField]; rfl

private theorem cmm_prod_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (S : Finset ι) (φ : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (x : E) :
    (∏ i ∈ S, φ i) x = ∏ i ∈ S, φ i x := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, ContMDiffMap.coe_mul, Pi.mul_apply, ih, Finset.prod_insert hi]

private theorem prod_ev_upd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E)
    {n : ℕ} (γ : Fin n → SmoothForm 𝓘(ℝ, E) E ℝ 1) (i : Fin n) (β : SmoothForm 𝓘(ℝ, E) E ℝ 1)
    (x : E) :
    (∏ j : Fin n, evalVectorField (update γ i β j) (constVectorField u)) x =
      evalVectorField β (constVectorField u) x *
        ∏ j ∈ Finset.univ.erase i, evalVectorField (γ j) (constVectorField u) x := by
  rw [cmm_prod_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by
    rw [update_of_ne (Finset.ne_of_mem_erase hj)])

/-- Constant symmetric `(n, 0)`-tensor field `u^{\otimes n}` on finite-dimensional `E`. -/
def constSymmTensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E) (n : ℕ) : ContravariantTensor 𝓘(ℝ, E) E n :=
  ofMultilinearForms (fun γ ↦ ∏ i : Fin n, evalVectorField (γ i) (constVectorField u))
    (fun γ i β₁ β₂ ↦ by
      ext x
      simp only [ContMDiffMap.coe_add, Pi.add_apply, prod_ev_upd, evalVectorField_apply, map_add,
        ContMDiffSection.coe_add, add_apply, add_mul])
    (fun γ i f β ↦ by
      ext x
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, prod_ev_upd, evalVectorField_apply,
        SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
        smul_apply, smul_eq_mul, mul_assoc])

/-- Evaluation of `constSymmTensor u n` on `1`-forms equals the product of evaluations on `u`. -/
theorem evalForms_constSymmTensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E) {n : ℕ} (γ : Fin n → SmoothForm 𝓘(ℝ, E) E ℝ 1) (x : E) :
    evalForms (constSymmTensor u n) γ x =
      ∏ i : Fin n, evalVectorField (γ i) (constVectorField u) x := by
  dsimp only [constSymmTensor]
  rw [evalForms_ofMultilinearForms, cmm_prod_apply]

/-- Every `constSymmTensor u n` is symmetric. -/
theorem isSymmetric_constSymmTensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : E) (n : ℕ) : (constSymmTensor u n).IsSymmetric :=
  (isSymmetric_iff_evalForms _).mpr fun σ γ ↦ by
    ext x
    change evalForms (constSymmTensor u n) (γ ∘ σ) x = evalForms (constSymmTensor u n) γ x
    rw [evalForms_constSymmTensor, evalForms_constSymmTensor]
    exact Equiv.prod_comp σ fun i ↦ evalVectorField (γ i) (constVectorField u) x

private theorem fderiv_prod_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (φ : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (x : E) :
    HasFDerivAt (fun y : E ↦ ∏ i ∈ S, φ i y)
      (∑ i ∈ S, (∏ j ∈ S.erase i, φ j x) • fderiv ℝ (φ i : E → ℝ) x) x := by
  induction S using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | insert i S hi ih =>
    rw [show (fun y : E ↦ ∏ j ∈ insert i S, φ j y) = fun y ↦ φ i y * ∏ j ∈ S, φ j y from
        funext fun y ↦ Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi]
    have hfi := (((φ i).contMDiff.mdifferentiableAt (x := x)
      (by simp)).hasMFDerivAt.hasFDerivAt).differentiableAt.hasFDerivAt
    have hd : φ i x • (∑ k ∈ S, (∏ j ∈ S.erase k, φ j x) • fderiv ℝ (φ k : E → ℝ) x) +
        (∏ j ∈ S, φ j x) • fderiv ℝ (φ i : E → ℝ) x = (∏ j ∈ S, φ j x) •
        fderiv ℝ (φ i : E → ℝ) x + ∑ k ∈ S, (∏ j ∈ (insert i S).erase k, φ j x) •
        fderiv ℝ (φ k : E → ℝ) x := by
      rw [Finset.smul_sum, add_comm]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hk hi).symm,
        Finset.prod_insert (by simp [hi]), smul_smul]
    exact hd ▸ hfi.mul ih

/-- Every constant symmetric tensor of degree `m + 2` has `R_T = 0` for any constant nondegenerate
metric on `E`. -/
theorem foulingObstruction_constSymmTensor {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) (u : E) {m : ℕ} :
    foulingObstruction (TauCeti.Manifold.constNondegenerateMetric B hs hnd)
      (constSymmTensor u (m + 2)) = 0 := by
  classical
  let g := TauCeti.Manifold.constNondegenerateMetric B hs hnd
  rw [foulingObstruction_eq_zero_iff_forall_covDerivTensor g
    (isSymmetric_constSymmTensor u (m + 2)) (by omega)]
  intro X; rw [ext_evalForms]; intro γ; ext x; let Xx : E := X x
  have hconn : g.leviCivitaConnection (constVectorField u) x Xx = 0 := by
    rw [TauCeti.Manifold.leviCivitaConnection_constNondegenerateMetric_apply B hs hnd
        ((constVectorField u).contMDiff.mdifferentiableAt (by simp)) Xx,
      show (constVectorField u : E → E) = fun _ : E ↦ u from funext (constVectorField_apply u),
      TauCeti.Manifold.leviCivitaConnection_const_model_space u x]; rfl
  have hc (β : SmoothForm 𝓘(ℝ, E) E ℝ 1) :
      evalVectorField (covDerivOneForm g X β) (constVectorField u) x =
        fderiv ℝ (evalVectorField β (constVectorField u) : E → ℝ) x Xx := by
    rw [evalVectorField_covDerivOneForm, show (X x : TangentSpace 𝓘(ℝ, E) x) = Xx from rfl,
      hconn, map_zero, sub_zero, mvfderiv_eq_fderiv_apply]
  have hd' := DFunLike.congr_fun
    (fderiv_prod_smooth Finset.univ
      (fun i ↦ evalVectorField (γ i) (constVectorField u)) x).fderiv Xx
  have hfn : (fun y ↦ ∏ i : Fin (m + 2), evalVectorField (γ i) (constVectorField u) y) =
      evalForms (constSymmTensor u (m + 2)) γ :=
    funext fun y ↦ (evalForms_constSymmTensor u γ y).symm
  have htm (i : Fin (m + 2)) :
      evalForms (constSymmTensor u (m + 2)) (update γ i (covDerivOneForm g X (γ i))) x =
        (∏ j ∈ Finset.univ.erase i, evalVectorField (γ j) (constVectorField u) x) *
          fderiv ℝ (evalVectorField (γ i) (constVectorField u) : E → ℝ) x Xx := by
    rw [evalForms_constSymmTensor, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      update_self, hc, mul_comm]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [evalForms_covDerivTensor, evalForms_zero, ContMDiffMap.coe_zero, Pi.zero_apply,
    ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_sum, Finset.sum_apply,
    vectorFieldDerivation_apply_apply, mvfderiv_eq_fderiv_apply, ← hfn]
  change fderiv ℝ (fun y ↦ ∏ i : Fin (m + 2), evalVectorField (γ i) (constVectorField u) y) x Xx
    - ∑ i, evalForms (constSymmTensor u (m + 2)) (update γ i (covDerivOneForm g X (γ i))) x = 0
  rw [hd', sum_apply]
  simp_rw [htm, smul_apply, smul_eq_mul]; exact sub_self _

end FlatExamples

/-! ### Section 4.1: Fouling maps induced by a vector field (`k = 0`) -/

section VectorFieldCase

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
  [T2Space Q] [IsManifold I ∞ Q]

/-- For a vector field `T_0 \in \mathfrak{X}(Q)`, `\omega_{T_0} = \Psi_{T_0}^* \omega_Q =
-\pi_Q^* d(\flat T_0)` (`ReebCosy.tex`, Eq. (4.16)). -/
theorem pulledBackSymplecticForm_ofVectorField
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
    pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀)) =
      -SmoothForm.mpullback TotalSpace.proj (Bundle.contMDiff_proj _)
        (mextDerivₗ I 1 (flatVectorField g T₀)) := by
  have hl : pulledBackLiouvilleForm (bundleMapOfTensor g (ofVectorField T₀)) =
      SmoothForm.mpullback TotalSpace.proj (Bundle.contMDiff_proj _) (flatVectorField g T₀) := by
    ext α v; rw [vec1 v, pulledBackLiouvilleForm_apply, bundleMapOfTensor_ofVectorField,
      SmoothForm.mpullback_apply,
      vec1 (fun i : Fin 1 ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α (![v 0] i))]
    simp [← degreeOneEquiv_apply_apply_vec]
  rw [pulledBackSymplecticForm_eq_neg_mextDeriv_pulledBackLiouvilleForm, hl, mextDerivₗ_mpullback]

/-- `\omega_{T_0}(X_H, X_{f \circ \pi_Q}) = 0` (`ReebCosy.tex`, Eq. (4.14)). -/
theorem eval₂_pulledBackSymplecticForm_ofVectorField_basic
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (V f : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) :
    (pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).1 α
        ![hamiltonianSection (mechanicalHamiltonian g V) α,
          hamiltonianSection (basicFunction f) α] = 0 := by
  rw [pulledBackSymplecticForm_ofVectorField, neg_toRoughForm, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, SmoothForm.mpullback_apply,
    ContinuousAlternatingMap.map_coord_zero _ (1 : Fin 2)
      (mfderiv_proj_hamiltonianSection_basicFunction f α),
    neg_zero]

/-- `\omega_{T_0}(X_H, X_{Y^\ell}) = (i_{\flat Y} R_{T_0})^{\mathrm{hom}}`
(`ReebCosy.tex`, Eq. (4.20)). -/
theorem eval₂_pulledBackSymplecticForm_ofVectorField_linear
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (V : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).1 α
        ![hamiltonianSection (mechanicalHamiltonian g V) α,
          hamiltonianSection (linearFunction Y) α] =
      hom (contractFirst (flatVectorField g Y) (vectorObstruction g T₀)) α := by
  obtain ⟨θ, hθ⟩ := evalLinearMap_surjective (I := I) (F := E →L[ℝ] ℝ)
    (V := fun q : Q ↦ TangentSpace I q →L[ℝ] ℝ) ∞ α.proj α.2
  let θ₁ := degreeOneEquiv.symm θ
  have hθ₁ : degreeOneEquiv θ₁ α.proj = α.2 := by simpa [θ₁, evalLinearMap_apply] using hθ
  have hv : (fun i : Fin 2 ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I TotalSpace.proj α
      (![hamiltonianSection (mechanicalHamiltonian g V) α,
        hamiltonianSection (linearFunction Y) α] i)) =
      ![sharpOneForm g θ₁ α.proj, sharpOneForm g (flatVectorField g Y) α.proj] := by
    ext i; fin_cases i
    · dsimp; rw [mfderiv_proj_hamiltonianSection_mechanical, ← hθ₁, sharpOneForm_apply]
    · dsimp; rw [mfderiv_proj_hamiltonianSection_linearFunction, sharpOneForm_flatVectorField]
  rw [pulledBackSymplecticForm_ofVectorField, neg_toRoughForm, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, SmoothForm.mpullback_apply, hv,
    ← vectorObstruction_eq_mextDeriv_flat,
    show evalForms (vectorObstruction g T₀) ![θ₁, flatVectorField g Y] α.proj =
        -evalForms (vectorObstruction g T₀) ![flatVectorField g Y, θ₁] α.proj from
      congrArg (· α.proj) (vectorObstruction_antisymm g T₀ θ₁ (flatVectorField g Y)),
    neg_neg, evalForms_apply, hom_apply, contractFirst_apply]
  norm_num [Nat.factorial]; congr 1; ext i; fin_cases i <;> simp [hθ₁]

section VectorFieldBoundaryless

variable [I.Boundaryless]

omit [T2Space Q] [I.Boundaryless] in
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

omit [T2Space Q] [I.Boundaryless] in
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

omit [I.Boundaryless] in
/-- **Proposition 4.4(i)** (line 637):
`d(i_{X_H} \omega_{T_0})(X_{f \circ \pi_Q}, X_{h \circ \pi_Q}) = 0`. -/
theorem mextDeriv_interior_ofVectorField_basic_basic
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (V f h : C^∞⟮I, Q; ℝ⟯)
    (α : CotangentBundle I Q) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (basicFunction f) α,
        hamiltonianSection (basicFunction h) α] = 0 := by
  have h0 (u : C^∞⟮I, Q; ℝ⟯) :
      (fun β ↦ ((pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).interior
        (hamiltonianSection (mechanicalHamiltonian g V))).1 β
        ![hamiltonianSection (basicFunction u) β]) = 0 := funext fun β ↦ by
    rw [interior_apply, eval₂_pulledBackSymplecticForm_ofVectorField_basic]; rfl
  rw [d1_ev _ _ _ (h0 f) (h0 h) α, br_bb, Pi.zero_apply, mvf_zero,
    ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 1) rfl]; simp

/-- **Proposition 4.4(ii) (repaired sign)** (line 638):
`d(i_{X_H} \omega_{T_0})(X_{f \circ \pi_Q}, X_{Y^\ell}) = -(i_{\flat Y} R_{T_0})(f) \circ \pi_Q`. -/
theorem mextDeriv_interior_ofVectorField_basic_linear
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (V f : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (basicFunction f) α,
        hamiltonianSection (linearFunction Y) α] =
      -evalForms (vectorObstruction g T₀)
        ![flatVectorField g Y, mextDerivₗ I 0 (SmoothForm.ofFunction f)] α.proj := by
  let ω₀ := pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))
  have hY : (fun β ↦ (ω₀.interior (hamiltonianSection (mechanicalHamiltonian g V))).1 β
      ![hamiltonianSection (linearFunction Y) β]) =
      hom (contractFirst (flatVectorField g Y) (vectorObstruction g T₀)) := funext fun β ↦ by
    rw [interior_apply, eval₂_pulledBackSymplecticForm_ofVectorField_linear]
  have hf : (fun β ↦ (ω₀.interior (hamiltonianSection (mechanicalHamiltonian g V))).1 β
      ![hamiltonianSection (basicFunction f) β]) = 0 := funext fun β ↦ by
    rw [interior_apply, eval₂_pulledBackSymplecticForm_ofVectorField_basic]; rfl
  have hneg : ω₀.1 α ![hamiltonianSection (mechanicalHamiltonian g V) α,
      -(hamiltonianSection (basicFunction
        (evalVectorField (mextDerivₗ I 0 (SmoothForm.ofFunction f)) Y)) α)] = 0 := by
    rw [← SmoothBundleForm.eval₂_apply, ← SmoothTwoForm.flat_apply, map_neg,
      SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
      eval₂_pulledBackSymplecticForm_ofVectorField_basic, neg_zero]
  rw [d1_ev _ _ _ hf hY α, mvf_zero, zero_apply, br_bl, Pi.neg_apply,
    interior_apply, hneg, sub_zero, sub_zero,
    mvfderiv_hom_hamiltonianSection_basicFunction_succ (isSymmetric_of_le_one le_rfl _) f α,
    hom_apply, contractFirst_apply, evalForms_apply]
  norm_num [Nat.factorial]; congr 1; funext i; fin_cases i <;> simp

/-- Homogeneous-tensor form of Proposition 4.4(ii). -/
theorem mextDeriv_interior_ofVectorField_basic_linear_eq_hom
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (V f : C^∞⟮I, Q; ℝ⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (basicFunction f) α,
        hamiltonianSection (linearFunction Y) α] =
      -hom (contractFirst (mextDerivₗ I 0 (SmoothForm.ofFunction f))
        (contractFirst (flatVectorField g Y) (vectorObstruction g T₀))) α := by
  rw [mextDeriv_interior_ofVectorField_basic_linear, evalForms_apply, hom_apply,
    contractFirst_apply]; norm_num [Nat.factorial]; congr 1; funext i; fin_cases i <;> simp

/-- **Proposition 4.4(iii)** (line 639):
`d(i_{X_H} \omega_{T_0})(X_{Y^\ell}, X_{Z^\ell}) =
(L_Y i_{\flat Z} R_{T_0} - L_Z i_{\flat Y} R_{T_0} - i_{\flat [Y, Z]} R_{T_0})^{\mathrm{hom}}`. -/
theorem mextDeriv_interior_ofVectorField_linear_linear
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (V : C^∞⟮I, Q; ℝ⟯)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (α : CotangentBundle I Q) :
    (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).interior
        (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
      ![hamiltonianSection (linearFunction Y) α,
        hamiltonianSection (linearFunction Z) α] =
      hom (lieDerivTensor Y (contractFirst (flatVectorField g Z) (vectorObstruction g T₀)) -
        lieDerivTensor Z (contractFirst (flatVectorField g Y) (vectorObstruction g T₀)) -
        contractFirst (flatVectorField g ⟨mlieBracket I Y Z,
          VectorField.contMDiff_mlieBracket Y.contMDiff Z.contMDiff⟩)
          (vectorObstruction g T₀)) α := by
  have hfn (U : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) :
      (fun β ↦ ((pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).interior
        (hamiltonianSection (mechanicalHamiltonian g V))).1 β
        ![hamiltonianSection (linearFunction U) β]) =
      hom (contractFirst (flatVectorField g U) (vectorObstruction g T₀)) := funext fun β ↦ by
    rw [interior_apply, eval₂_pulledBackSymplecticForm_ofVectorField_linear]
  rw [d1_ev _ _ _ (hfn Y) (hfn Z) α, br_ll, interior_apply,
    eval₂_pulledBackSymplecticForm_ofVectorField_linear,
    mvfderiv_hom_hamiltonianSection_linearFunction, mvfderiv_hom_hamiltonianSection_linearFunction]
  simp only [hom_sub, ContMDiffMap.coe_sub, Pi.sub_apply]

/-- **Corollary 4.5** (`ReebCosy.tex`, lines 713–715): `\Psi_{T_0}` is a fouling map for
`H = K + V \circ \pi_Q` if and only if `R_{T_0} = 0`. -/
theorem isFoulingMap_ofVectorField_iff
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (V : C^∞⟮I, Q; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian g V) (bundleMapOfTensor g (ofVectorField T₀)) ↔
      vectorObstruction g T₀ = 0 := by
  rw [isFoulingMap_iff_eval_basic_linear]
  refine ⟨fun ⟨_, hbl, _⟩ ↦ ?_, fun hR ↦ ⟨fun f h α ↦
    mextDeriv_interior_ofVectorField_basic_basic g T₀ V f h α,
    fun f Y α ↦ by rw [mextDeriv_interior_ofVectorField_basic_linear, hR, evalForms_zero]; simp,
    fun Y Z α ↦ by
      have hcf0 (θ : SmoothForm I Q ℝ 1) :
          contractFirst θ (0 : ContravariantTensor I Q 2) = 0 := by ext q ξ; simp
      rw [mextDeriv_interior_ofVectorField_linear_linear, hR]
      simp [hcf0]⟩⟩
  rw [ext_evalForms]; intro γ; ext q
  let Y := sharpOneForm g (γ 0); obtain ⟨f, hf⟩ := ex_mvf_eq (I := I) q (degreeOneEquiv (γ 1) q)
  have h0 := hbl f Y (mkCot q 0); rw [mextDeriv_interior_ofVectorField_basic_linear] at h0
  have heq : evalForms (vectorObstruction g T₀) ![γ 0, γ 1] q =
      evalForms (vectorObstruction g T₀)
        ![flatVectorField g Y, mextDerivₗ I 0 (SmoothForm.ofFunction f)] q := by
    simp only [evalForms_apply]; congr 1; funext i
    fin_cases i <;> simp [Y, hf]
  rw [vec2 γ, evalForms_zero, ContMDiffMap.coe_zero, Pi.zero_apply, heq]; change _ = (0 : ℝ)
  linarith

/-- **Corollary 4.5 (closed-form version)**: `\Psi_{T_0}` is a fouling map for
`H = K + V \circ \pi_Q` if and only if the `1`-form `\flat T_0` is closed. -/
theorem isFoulingMap_ofVectorField_iff_isClosed_flat
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    (T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯) (V : C^∞⟮I, Q; ℝ⟯) :
    IsFoulingMap (mechanicalHamiltonian g V) (bundleMapOfTensor g (ofVectorField T₀)) ↔
      (flatVectorField g T₀).IsClosed :=
  (isFoulingMap_ofVectorField_iff g T₀ V).trans (vectorObstruction_eq_zero_iff_isClosed_flat g T₀)

omit [I.Boundaryless] in
/-- Remark (`ReebCosy.tex`, line 717): if `d(\flat T_0) = 0`, then `\omega_{T_0} = 0`,
`L_{\Psi_{T_0}} = 0`, and `\mathrm{Tr}(L_{\Psi_{T_0}}^l) = 0` for all `l \ge 1`. -/
theorem isClosed_flat_pulledBackSymplecticForm_eq_zero
    (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q))
    {T₀ : Cₛ^∞⟮I; E, (TangentSpace I : Q → Type _)⟯}
    (hclosed : (flatVectorField g T₀).IsClosed) :
    pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀)) = 0 ∧
      (∀ α : CotangentBundle I Q,
        foulingOperator (bundleMapOfTensor g (ofVectorField T₀)) α = 0) ∧
      ∀ l : ℕ, 1 ≤ l →
        traceCotangentEnd
          (cotangentEndPow (foulingOperator (bundleMapOfTensor g (ofVectorField T₀))) l) = 0 := by
  have hω : pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀)) = 0 := by
    rw [pulledBackSymplecticForm_ofVectorField, (isClosed_iff_mextDerivₗ_eq_zero _).mp hclosed,
      map_zero, neg_zero]
  have hL : ∀ α : CotangentBundle I Q,
      foulingOperator (bundleMapOfTensor g (ofVectorField T₀)) α = 0 := fun α ↦ by
    ext η v; rw [foulingOperator_apply, ContinuousLinearMap.comp_apply]
    have hf0 : (pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).flat α = 0 := by
      ext u w; rw [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply, hω]; rfl
    rw [hf0]; rfl
  refine ⟨hω, hL, fun l hl ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  ext α; rw [traceCotangentEnd_def, cotangentEndPow_succ, CotangentEndField.comp_apply,
    hL α, ContinuousLinearMap.zero_comp, ContinuousLinearMap.toLinearMap_zero, map_zero]; rfl

end VectorFieldBoundaryless

/-- Genuine-carrier counterexample on `Q = EuclideanSpace ℝ (Fin 2)` witnessing the repaired `-`
sign in Proposition 4.4(ii) (`ReebCosy.tex`, line 638): `\Omega_0(X_{f \circ \pi_Q}, X_{Y^\ell}) =
-1 \ne +1`. -/
theorem prop_4_4_ii_paper_sign_counterexample :
    ∃ (g : Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (M := EuclideanSpace ℝ (Fin 2)))
      (T₀ : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _)⟯)
      (V f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯)
      (Y : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _)⟯)
      (α : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      (mextDerivₗ (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 1
        ((pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).interior
          (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
        ![hamiltonianSection (basicFunction f) α, hamiltonianSection (linearFunction Y) α] = -1 ∧
      evalForms (vectorObstruction g T₀)
        ![flatVectorField g Y, mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
          (SmoothForm.ofFunction f)] α.proj = 1 ∧
      (mextDerivₗ (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) 1
        ((pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).interior
          (hamiltonianSection (mechanicalHamiltonian g V)))).1 α
        ![hamiltonianSection (basicFunction f) α, hamiltonianSection (linearFunction Y) α] ≠
      evalForms (vectorObstruction g T₀)
        ![flatVectorField g Y, mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0
          (SmoothForm.ofFunction f)] α.proj := by
  let E := EuclideanSpace ℝ (Fin 2); let g := euclideanMetric2
  let e₀ : E := EuclideanSpace.single 0 1; let e₁ : E := EuclideanSpace.single 1 1
  let proj0 : E →L[ℝ] ℝ := EuclideanSpace.proj 0; let proj1 : E →L[ℝ] ℝ := EuclideanSpace.proj 1
  let T₀ : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯ := ⟨fun q ↦ q 0 • e₁,
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 <| proj0.contDiff.smul contDiff_const⟩
  let f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := ⟨fun q ↦ q 1, proj1.contDiff.contMDiff⟩
  let Y := constVectorField e₀; let E₁ := constVectorField e₁
  let α : CotangentBundle 𝓘(ℝ, E) E := mkCot (0 : E) 0
  have hin (i : Fin 2) (x : E) : inner ℝ (EuclideanSpace.single i (1 : ℝ)) x = x i := by
    rw [EuclideanSpace.inner_single_left]; simp
  have hdf : mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f) = flatVectorField g E₁ := by
    apply degreeOneEquiv.injective; ext q v
    rw [degreeOneEquiv_mextDeriv_ofFunction, degreeOneEquiv_flatVectorField,
      show g = euclideanMetric2 from rfl, euclideanMetric2_apply, mvfderiv_eq_fderiv_apply,
      show (f : E → ℝ) = proj1 from rfl, proj1.fderiv]
    exact (hin 1 (v : E)).symm
  have hr : evalForms (vectorObstruction g T₀)
      ![flatVectorField g Y, mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)] α.proj = 1 := by
    have he1 : (fun y : E ↦ (flatVectorField g T₀).1 y ![E₁ y]) = fun y : E ↦ y 0 :=
        funext fun y ↦ by
      rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_flatVectorField,
        show g = euclideanMetric2 from rfl, euclideanMetric2_apply]
      change inner ℝ (y 0 • e₁) e₁ = y 0; rw [real_inner_smul_left, hin 1 e₁]; simp [e₁]
    have he0 : (fun y : E ↦ (flatVectorField g T₀).1 y ![Y y]) = 0 := funext fun y ↦ by
      rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_flatVectorField,
        show g = euclideanMetric2 from rfl, euclideanMetric2_apply]
      change inner ℝ (y 0 • e₁) e₀ = 0; rw [real_inner_smul_left, hin 1 e₀]; simp [e₀]
    have hbr : mlieBracket 𝓘(ℝ, E) (⇑Y) (⇑E₁) 0 = 0 := by
      rw [show (⇑Y : E → _) = fun _ ↦ e₀ from funext (constVectorField_apply e₀),
        show (⇑E₁ : E → _) = fun _ ↦ e₁ from funext (constVectorField_apply e₁)]
      exact mlieBracket_const_model_space e₀ e₁ 0
    rw [vectorObstruction_eq_mextDeriv_flat, sharpOneForm_flatVectorField, hdf,
      sharpOneForm_flatVectorField, d1_ev _ Y E₁ he0 he1 0, hbr,
      ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 1) rfl,
      mvf_zero, zero_apply, sub_zero, sub_zero, mvfderiv_eq_fderiv_apply,
      show (fun y : E ↦ y 0) = proj0 from rfl, proj0.fderiv]
    change (e₀ 0 : ℝ) = 1; simp [e₀]
  have hval : (mextDerivₗ (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1
      ((pulledBackSymplecticForm (bundleMapOfTensor g (ofVectorField T₀))).interior
        (hamiltonianSection (mechanicalHamiltonian g 0)))).1 α
      ![hamiltonianSection (basicFunction f) α, hamiltonianSection (linearFunction Y) α] = -1 := by
    rw [mextDeriv_interior_ofVectorField_basic_linear, hr]
  exact ⟨g, T₀, 0, f, Y, α, hval, hr, by rw [hval, hr]; norm_num⟩

end VectorFieldCase

end Papers.arxiv_2607_17407
