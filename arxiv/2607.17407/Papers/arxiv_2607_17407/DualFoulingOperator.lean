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

public import Papers.arxiv_2607_17407.Defs

import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Dual Fouling Operator and Non-Nijenhuisness

This module formalizes Remark 3.5 (lines 395–418) of `ReebCosy.tex`
(`arXiv:2607.17407v2`):

1. **Dual `(1, 1)`-tensor field `\mathcal{N}`**: `dualFoulingOperator` defined as
   `\mathcal{N}_\alpha = \#_{\omega_Q} \circ \flat_{\omega_\Psi} : T_\alpha(T^*Q) \to
   `\mathcal{N}_\alpha = \#_{\omega_Q} \circ L_\Psi(\alpha) \circ \flat_{\omega_Q}`
   (Eq. `(3.4)` in `ReebCosy.tex:399` writes `\mathcal{N} := \#_{\omega_Q} \circ L_\Psi` for this
   tangent-bundle endomorphism dual to `L_\Psi`) and the duality relation
   `(L_\Psi \beta)(X) = \beta(\mathcal{N} X)`.
2. **Associated `2`-form `\omega_{\mathcal{N}}`**: `dualFoulingTwoForm` satisfying
   `\omega_{\mathcal{N}}(\alpha)(X, Y) = \omega_Q(\alpha)(\mathcal{N}_\alpha X, Y)` (Eq. `(3.5)`),
   its equality `\omega_{\mathcal{N}} = \omega_\Psi` (Eq. `(3.6)`), closedness of
   `\omega_{\mathcal{N}}`, and symplectic self-adjointness
   `\omega_Q(\alpha)(\mathcal{N}_\alpha X, Y) = \omega_Q(\alpha)(X, \mathcal{N}_\alpha Y)`.
3. **Non-Nijenhuisness**: definition of the Nijenhuis torsion `nijenhuisTorsion` of a tangent-bundle
   endomorphism field via `VectorField.mlieBracket`, and an explicit smooth bundle map over the
   identity on `T^*(EuclideanSpace ℝ (Fin 2))` whose dual fouling operator `\mathcal{N}` has
   nonzero Nijenhuis torsion (`exists_dualFoulingOperator_not_nijenhuis`).

## Main declarations

- `Papers.arxiv_2607_17407.dualFoulingOperator`
- `Papers.arxiv_2607_17407.dualFoulingOperator_eq_sharp_comp_foulingOperator_comp_flat`
- `Papers.arxiv_2607_17407.foulingOperator_apply_eq_apply_dualFoulingOperator`
- `Papers.arxiv_2607_17407.dualFoulingTwoForm`
- `Papers.arxiv_2607_17407.dualFoulingTwoForm_eq_pulledBackSymplecticForm`
- `Papers.arxiv_2607_17407.isClosed_dualFoulingTwoForm`
- `Papers.arxiv_2607_17407.eval₂_symplecticForm_dualFoulingOperator_left_eq_right`
- `Papers.arxiv_2607_17407.nijenhuisTorsion`
- `Papers.arxiv_2607_17407.exists_dualFoulingOperator_not_nijenhuis`

## Source correspondence

- `ReebCosy.tex` (`arXiv:2607.17407v2`): Section 3, Remark 3.5
  (lines 395–418, Eqs. (3.4)–(3.6)).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Dual `(1, 1)`-tensor field `\mathcal{N}` and associated `2`-form `\omega_{\mathcal{N}}` -/

section DualOperator

variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

/-- The tangent-bundle `(1, 1)`-tensor field `\mathcal{N}_\alpha = \#_{\omega_Q} \circ
\flat_{\omega_\Psi} : T_\alpha(T^*Q) \to T_\alpha(T^*Q)` dual to `L_\Psi = \flat_{\omega_\Psi}
\circ \#_{\omega_Q}` (Remark 3.5). -/
def dualFoulingOperator (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α :=
  ((CotangentBundle.symplecticForm I Q).flat α).inverse.comp
    ((pulledBackSymplecticForm Ψ).flat α)

theorem dualFoulingOperator_def (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    dualFoulingOperator Ψ α =
      ((CotangentBundle.symplecticForm I Q).flat α).inverse.comp
        ((pulledBackSymplecticForm Ψ).flat α) := by rfl

@[simp]
theorem dualFoulingOperator_apply (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q)
    (X : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    dualFoulingOperator Ψ α X =
      ((CotangentBundle.symplecticForm I Q).flat α).inverse
        ((pulledBackSymplecticForm Ψ).flat α X) := by rfl

variable [FiniteDimensional ℝ E]

/-- Applying `\flat_{\omega_Q}` to `\mathcal{N}_\alpha X` recovers `\flat_{\omega_\Psi} X`. -/
theorem flat_symplecticForm_dualFoulingOperator (Ψ : BundleMapOverId I Q)
    (α : CotangentBundle I Q) (X : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    (CotangentBundle.symplecticForm I Q).flat α (dualFoulingOperator Ψ α X) =
      (pulledBackSymplecticForm Ψ).flat α X := by
  have hinv := (CotangentBundle.isSymplectic_symplecticForm (I := I)
    (M := Q)).isNondegenerate.isInvertible_flat α
  rw [dualFoulingOperator_apply, hinv.self_apply_inverse]

/-- Characterization `\mathcal{N}_\alpha = \#_{\omega_Q} \circ L_\Psi(\alpha) \circ
\flat_{\omega_Q}` (Remark 3.5, Eq. `(3.4)`, `ReebCosy.tex:399`, where `#_{\omega_Q} \circ L_\Psi`
denotes the tangent-bundle endomorphism dual to `L_\Psi`). -/
theorem dualFoulingOperator_eq_sharp_comp_foulingOperator_comp_flat (Ψ : BundleMapOverId I Q)
    (α : CotangentBundle I Q) :
    dualFoulingOperator Ψ α =
      (((CotangentBundle.symplecticForm I Q).flat α).inverse.comp (foulingOperator Ψ α)).comp
        ((CotangentBundle.symplecticForm I Q).flat α) := by
  have hinv := (CotangentBundle.isSymplectic_symplecticForm (I := I)
    (M := Q)).isNondegenerate.isInvertible_flat α
  ext X
  simp only [dualFoulingOperator_apply, ContinuousLinearMap.comp_apply, foulingOperator_apply,
    hinv.inverse_apply_self]

/-- Pointwise duality between `L_\Psi : T^*_\alpha(T^*Q) \to T^*_\alpha(T^*Q)` and
`\mathcal{N} : T_\alpha(T^*Q) \to T_\alpha(T^*Q)`: `(L_\Psi \beta)(X) = \beta(\mathcal{N} X)`
(Remark 3.5, `ReebCosy.tex:396`). -/
theorem foulingOperator_apply_eq_apply_dualFoulingOperator (Ψ : BundleMapOverId I Q)
    (α : CotangentBundle I Q) (β : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α →L[ℝ] ℝ)
    (X : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    foulingOperator Ψ α β X = β (dualFoulingOperator Ψ α X) := by
  have hinv := (CotangentBundle.isSymplectic_symplecticForm (I := I)
    (M := Q)).isNondegenerate.isInvertible_flat α
  let v := ((CotangentBundle.symplecticForm I Q).flat α).inverse β
  have hv : (CotangentBundle.symplecticForm I Q).flat α v = β := hinv.self_apply_inverse β
  rw [foulingOperator_apply, ContinuousLinearMap.comp_apply]
  change (pulledBackSymplecticForm Ψ).flat α v X = β (dualFoulingOperator Ψ α X)
  rw [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_swap, ← SmoothTwoForm.flat_apply,
    ← flat_symplecticForm_dualFoulingOperator Ψ α X, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_swap, neg_neg, ← SmoothTwoForm.flat_apply, hv]

/-- Symplectic self-adjointness of `\mathcal{N}` with respect to `\omega_Q` (Remark 3.5,
`ReebCosy.tex:410`): `\omega_Q(\alpha)(\mathcal{N}_\alpha X, Y) =
\omega_Q(\alpha)(X, \mathcal{N}_\alpha Y)`. -/
theorem eval₂_symplecticForm_dualFoulingOperator_left_eq_right (Ψ : BundleMapOverId I Q)
    (α : CotangentBundle I Q) (X Y : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    (CotangentBundle.symplecticForm I Q).eval₂ α (dualFoulingOperator Ψ α X) Y =
      (CotangentBundle.symplecticForm I Q).eval₂ α X (dualFoulingOperator Ψ α Y) := by
  calc (CotangentBundle.symplecticForm I Q).eval₂ α (dualFoulingOperator Ψ α X) Y
      = (CotangentBundle.symplecticForm I Q).flat α (dualFoulingOperator Ψ α X) Y :=
        (SmoothTwoForm.flat_apply _ _ _ _).symm
    _ = (pulledBackSymplecticForm Ψ).flat α X Y := by
        rw [flat_symplecticForm_dualFoulingOperator]
    _ = (pulledBackSymplecticForm Ψ).eval₂ α X Y := SmoothTwoForm.flat_apply _ _ _ _
    _ = -(pulledBackSymplecticForm Ψ).eval₂ α Y X := SmoothBundleForm.eval₂_swap _ _ _ _
    _ = -(pulledBackSymplecticForm Ψ).flat α Y X := by rw [SmoothTwoForm.flat_apply]
    _ = -(CotangentBundle.symplecticForm I Q).flat α (dualFoulingOperator Ψ α Y) X := by
        rw [flat_symplecticForm_dualFoulingOperator]
    _ = -(CotangentBundle.symplecticForm I Q).eval₂ α (dualFoulingOperator Ψ α Y) X := by
        rw [SmoothTwoForm.flat_apply]
    _ = (CotangentBundle.symplecticForm I Q).eval₂ α X (dualFoulingOperator Ψ α Y) := by
        rw [SmoothBundleForm.eval₂_swap, neg_neg]

omit [FiniteDimensional ℝ E] in
private theorem dualFoulingTwoFormAt_map_update_add (Ψ : BundleMapOverId I Q)
    (α : CotangentBundle I Q) [DecidableEq (Fin 2)]
    (v : Fin 2 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α)
    (i : Fin 2) (x y : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    (CotangentBundle.symplecticForm I Q).eval₂ α
        (dualFoulingOperator Ψ α (Function.update v i (x + y) 0))
        (Function.update v i (x + y) 1) =
      (CotangentBundle.symplecticForm I Q).eval₂ α
          (dualFoulingOperator Ψ α (Function.update v i x 0))
          (Function.update v i x 1) +
        (CotangentBundle.symplecticForm I Q).eval₂ α
          (dualFoulingOperator Ψ α (Function.update v i y 0))
          (Function.update v i y 1) := by
  match i with
  | ⟨0, _⟩ =>
    simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
      map_add, ← SmoothTwoForm.flat_apply, add_apply]
  | ⟨1, _⟩ =>
    simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
      ← SmoothTwoForm.flat_apply, map_add]

omit [FiniteDimensional ℝ E] in
private theorem dualFoulingTwoFormAt_map_update_smul (Ψ : BundleMapOverId I Q)
    (α : CotangentBundle I Q) [DecidableEq (Fin 2)]
    (v : Fin 2 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α)
    (i : Fin 2) (c : ℝ) (x : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    (CotangentBundle.symplecticForm I Q).eval₂ α
        (dualFoulingOperator Ψ α (Function.update v i (c • x) 0))
        (Function.update v i (c • x) 1) =
      c • (CotangentBundle.symplecticForm I Q).eval₂ α
          (dualFoulingOperator Ψ α (Function.update v i x 0))
          (Function.update v i x 1) := by
  match i with
  | ⟨0, _⟩ =>
    simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
      map_smul, ← SmoothTwoForm.flat_apply, smul_apply]
  | ⟨1, _⟩ =>
    simp only [Fin.mk_one, Function.update_self, Function.update_of_ne Fin.zero_ne_one,
      ← SmoothTwoForm.flat_apply, map_smul]

private theorem dualFoulingTwoFormAt_fun_eq (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    (fun v : Fin 2 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α ↦
        (CotangentBundle.symplecticForm I Q).eval₂ α (dualFoulingOperator Ψ α (v 0)) (v 1)) =
      (pulledBackSymplecticForm Ψ).1 α := by
  funext v
  rw [← SmoothTwoForm.flat_apply, flat_symplecticForm_dualFoulingOperator,
    SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply]
  exact congrArg ((pulledBackSymplecticForm Ψ).1 α)
    (funext fun i ↦ match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)

private theorem dualFoulingTwoFormAt_alt (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q)
    (v : Fin 2 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) (i j : Fin 2) (hv : v i = v j)
    (hij : i ≠ j) :
    (CotangentBundle.symplecticForm I Q).eval₂ α (dualFoulingOperator Ψ α (v 0)) (v 1) = 0 := by
  have h01 : v 0 = v 1 := by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact (hij rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩ => exact hv
    | ⟨1, _⟩, ⟨0, _⟩ => exact hv.symm
    | ⟨1, _⟩, ⟨1, _⟩ => exact (hij rfl).elim
  rw [h01, ← SmoothTwoForm.flat_apply, flat_symplecticForm_dualFoulingOperator,
    SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_self]

private def dualFoulingTwoFormAt (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    ContinuousAlternatingMap ℝ (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) ℝ (Fin 2) :=
  ContinuousAlternatingMap.mk
    { toFun := fun v ↦
        (CotangentBundle.symplecticForm I Q).eval₂ α (dualFoulingOperator Ψ α (v 0)) (v 1)
      map_update_add' := fun {_} ↦ dualFoulingTwoFormAt_map_update_add Ψ α
      map_update_smul' := fun {_} ↦ dualFoulingTwoFormAt_map_update_smul Ψ α
      cont := (dualFoulingTwoFormAt_fun_eq Ψ α) ▸ ((pulledBackSymplecticForm Ψ).1 α).cont }
    (dualFoulingTwoFormAt_alt Ψ α)

private theorem dualFoulingTwoFormAt_eq (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q) :
    dualFoulingTwoFormAt Ψ α = (pulledBackSymplecticForm Ψ).1 α := by
  ext v
  exact congrFun (dualFoulingTwoFormAt_fun_eq Ψ α) v

/-- The `2`-form `\omega_{\mathcal{N}}` on `T^*Q` defined by
`\omega_{\mathcal{N}}(\alpha)(X, Y) = \omega_Q(\alpha)(\mathcal{N}_\alpha X, Y)`
(Remark 3.5, Eq. `(3.5)`, `ReebCosy.tex:403`). -/
def dualFoulingTwoForm (Ψ : BundleMapOverId I Q) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) :=
  ⟨dualFoulingTwoFormAt Ψ, by
    have heq : dualFoulingTwoFormAt Ψ = (pulledBackSymplecticForm Ψ).1 :=
      funext (dualFoulingTwoFormAt_eq Ψ)
    exact heq.symm ▸ (pulledBackSymplecticForm Ψ).2⟩

/-- Pointwise evaluation identity, Eq. `(3.5)`, for `dualFoulingTwoForm`:
`\omega_{\mathcal{N}}(\alpha)(X, Y) = \omega_Q(\alpha)(\mathcal{N}_\alpha X, Y)`. -/
theorem dualFoulingTwoForm_eval₂ (Ψ : BundleMapOverId I Q) (α : CotangentBundle I Q)
    (X Y : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) α) :
    (dualFoulingTwoForm Ψ).eval₂ α X Y =
      (CotangentBundle.symplecticForm I Q).eval₂ α (dualFoulingOperator Ψ α X) Y := by
  rw [SmoothBundleForm.eval₂_apply]
  rfl

/-- Equality `(3.6)` (`ReebCosy.tex:407`):
`\omega_{\mathcal{N}} = \omega_\Psi = \Psi^* \omega_Q`. -/
theorem dualFoulingTwoForm_eq_pulledBackSymplecticForm (Ψ : BundleMapOverId I Q) :
    dualFoulingTwoForm Ψ = pulledBackSymplecticForm Ψ := by
  apply SmoothBundleForm.ext_eval₂; intro α X Y
  rw [dualFoulingTwoForm_eval₂, ← SmoothTwoForm.flat_apply,
    flat_symplecticForm_dualFoulingOperator, SmoothTwoForm.flat_apply]

/-- The `2`-form `\omega_{\mathcal{N}}` is closed (Remark 3.5, `ReebCosy.tex:409`). -/
theorem isClosed_dualFoulingTwoForm (Ψ : BundleMapOverId I Q) :
    (dualFoulingTwoForm Ψ).IsClosed := by
  rw [dualFoulingTwoForm_eq_pulledBackSymplecticForm]
  exact isClosed_pulledBackSymplecticForm Ψ

end DualOperator

/-! ### Nijenhuis torsion and non-Nijenhuisness of `\mathcal{N}` -/

section NijenhuisTorsion

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {JM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]

/-- The Nijenhuis torsion of a tangent-bundle `(1, 1)`-tensor field `N` on a manifold `M`,
evaluated on vector fields `X, Y` at `x ∈ M`:
`N_N(X, Y) = [N X, N Y] - N([N X, Y] + [X, N Y] - N[X, Y])`. -/
def nijenhuisTorsion
    (N : (x : M) → TangentSpace JM x →L[ℝ] TangentSpace JM x)
    (X Y : (x : M) → TangentSpace JM x) (x : M) : TangentSpace JM x :=
  mlieBracket JM (fun y ↦ N y (X y)) (fun y ↦ N y (Y y)) x -
    N x (mlieBracket JM (fun y ↦ N y (X y)) Y x +
      mlieBracket JM X (fun y ↦ N y (Y y)) x -
      N x (mlieBracket JM X Y x))

theorem nijenhuisTorsion_def
    (N : (x : M) → TangentSpace JM x →L[ℝ] TangentSpace JM x)
    (X Y : (x : M) → TangentSpace JM x) (x : M) :
    nijenhuisTorsion N X Y x =
      mlieBracket JM (fun y ↦ N y (X y)) (fun y ↦ N y (Y y)) x -
        N x (mlieBracket JM (fun y ↦ N y (X y)) Y x +
          mlieBracket JM X (fun y ↦ N y (Y y)) x -
          N x (mlieBracket JM X Y x)) := by rfl

end NijenhuisTorsion

section NonNijenhuisWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev I2 := 𝓘(ℝ, E2)
private abbrev F2 := E2 →L[ℝ] ℝ
private abbrev I2c := I2.prod 𝓘(ℝ, F2)

private def e2 (i : Fin 2) : E2 := EuclideanSpace.single i 1
private def p2 (i : Fin 2) : F2 := EuclideanSpace.proj i

private theorem e2_apply (i j : Fin 2) : p2 i (e2 j) = if j = i then 1 else 0 := by
  simp [p2, e2, PiLp.single_apply, eq_comm]

private def witnessF (z : E2 × F2) : F2 :=
  (z.1 0 * z.2 (e2 1)) • p2 1

private theorem contDiff_witnessF : ContDiff ℝ ∞ witnessF := by
  have hq0 : ContDiff ℝ ∞ (fun z : E2 × F2 ↦ z.1 0) :=
    (p2 0).contDiff.comp contDiff_fst
  have hp1 : ContDiff ℝ ∞ (fun z : E2 × F2 ↦ z.2 (e2 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e2 1)).contDiff.comp contDiff_snd
  exact (hq0.mul hp1).smul contDiff_const

private theorem cotangentBundle_extChartAt_e2 (z₀ z : CotangentBundle I2 E2) :
    extChartAt I2c z₀ z = (z.proj, (z.2 : F2)) := by
  rw [CotangentBundle.extChartAt_apply]
  apply Prod.ext
  · rfl
  · ext v
    change z.2 ((trivializationAt E2 (TangentSpace I2) z₀.proj).symmL ℝ z.proj v) = z.2 v
    rw [TangentBundle.symmL_model_space]; rfl

private theorem contMDiff_mk_e2 {f : CotangentBundle I2 E2 → F2}
    (hf : ContMDiff I2c 𝓘(ℝ, F2) ∞ f) :
    ContMDiff I2c I2c ∞
      (fun α : CotangentBundle I2 E2 ↦
        TotalSpace.mk' F2 (E := fun q : E2 ↦ TangentSpace I2 q →L[ℝ] ℝ) α.proj (f α)) := by
  intro α₀
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨Bundle.contMDiff_proj _ α₀, ?_⟩
  refine (hf α₀).congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
  have h := congrArg Prod.snd (cotangentBundle_extChartAt_e2 α₀ ⟨α.proj, f α⟩)
  exact h

/-- Explicit smooth bundle map `Ψ(q, p) = (q, (0, q₀ p₁))` over the identity on `T*ℝ²`. -/
private def nonNijenhuisPsi : BundleMapOverId I2 E2 where
  fiberMap α := witnessF (α.proj, (α.2 : F2))
  contMDiff_toMap := by
    apply contMDiff_mk_e2
    intro α₀
    have hchart : ContMDiffAt I2c 𝓘(ℝ, E2 × F2) ∞ (extChartAt I2c α₀) α₀ :=
      contMDiffAt_extChartAt
    refine (contDiff_witnessF.contMDiff.contMDiffAt.comp α₀ hchart).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Function.comp_apply, cotangentBundle_extChartAt_e2]; rfl

private def toProdE2 (α : CotangentBundle I2 E2) : E2 × F2 := (α.proj, (α.2 : F2))
private def ofProdE2 (z : E2 × F2) : CotangentBundle I2 E2 :=
  TotalSpace.mk' F2 (E := fun q : E2 ↦ TangentSpace I2 q →L[ℝ] ℝ) z.1 z.2

private theorem toProdE2_ofProdE2 (z : E2 × F2) : toProdE2 (ofProdE2 z) = z := rfl
private theorem ofProdE2_toProdE2 (α : CotangentBundle I2 E2) : ofProdE2 (toProdE2 α) = α := by
  cases α; rfl

private theorem extChartAt_symm_e2 (α : CotangentBundle I2 E2) :
    (extChartAt I2c α).symm = ofProdE2 := by
  funext w
  rw [CotangentBundle.extChartAt_symm_apply α w.2 (by simp)]
  apply TotalSpace.ext
  · rfl
  · refine heq_of_eq ?_
    ext v
    change w.2 ((trivializationAt E2 (TangentSpace I2) α.proj).continuousLinearMapAt ℝ w.1 v) =
      w.2 v
    have hsymm : (trivializationAt E2 (TangentSpace I2) α.proj).symmL ℝ w.1 v = v := by
      rw [TangentBundle.symmL_model_space]; rfl
    have hv := (trivializationAt E2 (TangentSpace I2) α.proj).continuousLinearMapAt_symmL
      (R := ℝ) (mem_univ w.1) v
    rw [hsymm] at hv
    exact congrArg w.2 hv

private theorem hasMFDerivAt_toProdE2 (α : CotangentBundle I2 E2) :
    HasMFDerivAt I2c 𝓘(ℝ, E2 × F2) toProdE2 α (ContinuousLinearMap.id ℝ (E2 × F2)) := by
  have heq : toProdE2 = extChartAt I2c α := funext fun z ↦ (cotangentBundle_extChartAt_e2 α z).symm
  rw [heq]
  have hd := ((contMDiffAt_extChartAt' (I := I2c) (n := ∞)
    (mem_chart_source _ α)).mdifferentiableAt (by simp)).hasMFDerivAt
  rwa [TauCeti.mfderiv_extChartAt_eq_id] at hd

private theorem contMDiff_toProdE2 : ContMDiff I2c 𝓘(ℝ, E2 × F2) ∞ toProdE2 := fun α ↦ by
  have heq : toProdE2 = extChartAt I2c α := funext fun z ↦ (cotangentBundle_extChartAt_e2 α z).symm
  rw [heq]; exact contMDiffAt_extChartAt

private theorem hasMFDerivAt_ofProdE2 (z : E2 × F2) :
    HasMFDerivAt 𝓘(ℝ, E2 × F2) I2c ofProdE2 z (ContinuousLinearMap.id ℝ (E2 × F2)) := by
  let α := ofProdE2 z
  have h1 := TauCeti.hasMFDerivAt_extChartAt_symm_self (I := I2c) α
  have h2 : extChartAt I2c α α = z := cotangentBundle_extChartAt_e2 α α
  rw [extChartAt_symm_e2 α, h2] at h1
  exact h1

private def fderivWitnessF (z : E2 × F2) : (E2 × F2) →L[ℝ] F2 :=
  ((z.2 (e2 1)) • ((p2 0).comp (ContinuousLinearMap.fst ℝ E2 F2)) +
    (z.1 0) • ((ContinuousLinearMap.apply ℝ ℝ (e2 1)).comp
      (ContinuousLinearMap.snd ℝ E2 F2))).smulRight (p2 1)

private theorem hasFDerivAt_witnessF (z : E2 × F2) :
    HasFDerivAt witnessF (fderivWitnessF z) z := by
  have hq0 : HasFDerivAt (fun w : E2 × F2 ↦ w.1 0)
      ((p2 0).comp (ContinuousLinearMap.fst ℝ E2 F2)) z :=
    (p2 0).hasFDerivAt.comp z hasFDerivAt_fst
  have hp1 : HasFDerivAt (fun w : E2 × F2 ↦ w.2 (e2 1))
      ((ContinuousLinearMap.apply ℝ ℝ (e2 1)).comp (ContinuousLinearMap.snd ℝ E2 F2)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (e2 1)).hasFDerivAt.comp z hasFDerivAt_snd
  have hmul : HasFDerivAt (fun w : E2 × F2 ↦ w.1 0 * w.2 (e2 1))
      ((z.2 (e2 1)) • ((p2 0).comp (ContinuousLinearMap.fst ℝ E2 F2)) +
        (z.1 0) • ((ContinuousLinearMap.apply ℝ ℝ (e2 1)).comp
          (ContinuousLinearMap.snd ℝ E2 F2))) z := by
    rw [add_comm]
    exact hq0.mul hp1
  exact hmul.smul_const (p2 1)

private def dualModelOp (z : E2 × F2) (v : E2 × F2) : E2 × F2 :=
  ((z.1 0 * v.1 1) • e2 1,
    (-z.2 (e2 1) * v.1 1) • p2 0 + (z.2 (e2 1) * v.1 0 + z.1 0 * v.2 (e2 1)) • p2 1)

private theorem dualFoulingOperator_nonNijenhuisPsi_eq (α : CotangentBundle I2 E2)
    (v : TangentSpace I2c α) :
    (dualFoulingOperator nonNijenhuisPsi α v : E2 × F2) =
      dualModelOp (toProdE2 α) (v : E2 × F2) := by
  let z := toProdE2 α
  have hnd := (CotangentBundle.isSymplectic_symplecticForm (I := I2) (M := E2)).isNondegenerate
  let rhs : TangentSpace I2c α := dualModelOp z (v : E2 × F2)
  change dualFoulingOperator nonNijenhuisPsi α v = rhs
  apply (hnd.isInvertible_flat α).injective
  rw [flat_symplecticForm_dualFoulingOperator]
  have hD : ∀ u : TangentSpace I2c α,
      (mfderiv I2c I2c nonNijenhuisPsi α u : E2 × F2) =
        ((u : E2 × F2).1, fderivWitnessF z (u : E2 × F2)) := by
    have hcomp_eq : (nonNijenhuisPsi : CotangentBundle I2 E2 → CotangentBundle I2 E2) =
        (ofProdE2 ∘ fun w : E2 × F2 ↦ (w.1, witnessF w)) ∘ toProdE2 := by
      funext β; cases β; rfl
    have hmid : HasMFDerivAt 𝓘(ℝ, E2 × F2) 𝓘(ℝ, E2 × F2) (fun w : E2 × F2 ↦ (w.1, witnessF w)) z
        ((ContinuousLinearMap.fst ℝ E2 F2).prod (fderivWitnessF z)) :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_witnessF z)).hasMFDerivAt
    have htot := ((hasMFDerivAt_ofProdE2 (z.1, witnessF z)).comp z hmid).comp α
      (hasMFDerivAt_toProdE2 α)
    rw [← hcomp_eq] at htot
    intro u
    exact DFunLike.congr_fun htot.mfderiv u
  ext w
  rw [SmoothTwoForm.flat_apply, SmoothTwoForm.flat_apply, pulledBackSymplecticForm_def,
    SmoothForm.eval₂_mpullback, CotangentBundle.eval₂_symplecticForm,
    CotangentBundle.eval₂_symplecticForm]
  let dv : E2 × StrongDual ℝ E2 := mfderiv I2c I2c nonNijenhuisPsi α v
  let dw : E2 × StrongDual ℝ E2 := mfderiv I2c I2c nonNijenhuisPsi α w
  let vE : E2 × StrongDual ℝ E2 := v
  let wE : E2 × StrongDual ℝ E2 := w
  let rhsE : E2 × StrongDual ℝ E2 := dualModelOp z vE
  change (fun x y : E2 × StrongDual ℝ E2 ↦ strongDualCotangentSymplecticForm.toBilinForm x y)
      dv dw =
    (fun x y : E2 × StrongDual ℝ E2 ↦ strongDualCotangentSymplecticForm.toBilinForm x y)
      rhsE wE
  rw [strongDualCotangentSymplecticForm_apply, strongDualCotangentSymplecticForm_apply]
  have hdv : dv = (vE.1, fderivWitnessF z vE) := hD v
  have hdw : dw = (wE.1, fderivWitnessF z wE) := hD w
  rw [hdv, hdw]
  simp only [fderivWitnessF, rhsE, dualModelOp, ContinuousLinearMap.smulRight_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply, map_smul, smul_eq_mul,
    p2, PiLp.proj_apply]
  ring

private theorem trivializationAt_tangentSpace_e2_snd (β₀ β : CotangentBundle I2 E2)
    (u : TangentSpace I2c β) :
    (trivializationAt (E2 × F2) (TangentSpace I2c) β₀ ⟨β, u⟩).2 = (u : E2 × F2) := by
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
      (by simp [FiberBundle.chartedSpace_chartAt]) u,
    TangentBundle.continuousLinearMapAt_trivializationAt (I := I2c)
      (by simp [FiberBundle.chartedSpace_chartAt])]
  have heq : (extChartAt I2c β₀ : CotangentBundle I2 E2 → E2 × F2) = toProdE2 :=
    funext fun z ↦ cotangentBundle_extChartAt_e2 β₀ z
  rw [heq, (hasMFDerivAt_toProdE2 β).mfderiv]
  rfl

private def constSectionE2 (v : E2 × F2) :
    Cₛ^∞⟮I2c; E2 × F2, (TangentSpace I2c : CotangentBundle I2 E2 → Type _)⟯ :=
  ⟨fun _ ↦ v, by
    intro β₀
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩
    exact (contMDiffAt_const (c := v)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun β ↦ trivializationAt_tangentSpace_e2_snd β₀ β v)⟩

private theorem mlieBracket_const_pull_e2 (X Y : (E2 × F2) → E2 × F2)
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (α : CotangentBundle I2 E2) :
    (mlieBracket I2c (fun β : CotangentBundle I2 E2 ↦ (X (toProdE2 β) : TangentSpace I2c β))
      (fun β : CotangentBundle I2 E2 ↦ (Y (toProdE2 β) : TangentSpace I2c β)) α : E2 × F2) =
      fderiv ℝ Y (toProdE2 α) (X (toProdE2 α)) - fderiv ℝ X (toProdE2 α) (Y (toProdE2 α)) := by
  have htriv_model (z x : E2 × F2) (v : TangentSpace 𝓘(ℝ, E2 × F2) x) :
      (trivializationAt (E2 × F2) (TangentSpace 𝓘(ℝ, E2 × F2)) z ⟨x, v⟩).2 = (v : E2 × F2) := by
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by simp) v,
      TangentBundle.continuousLinearMapAt_model_space]
    rfl
  have hrel := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (f := toProdE2) (J := I2c) (I := 𝓘(ℝ, E2 × F2)) (n := ∞)
    (V := fun β : CotangentBundle I2 E2 ↦ (X (toProdE2 β) : TangentSpace I2c β))
    (W := fun β : CotangentBundle I2 E2 ↦ (Y (toProdE2 β) : TangentSpace I2c β))
    (V' := X) (W' := Y) (y := α)
    (contMDiff_toProdE2 α) (by simp)
    (by
      have h : ContMDiff I2c I2c.tangent ∞
          (fun β : CotangentBundle I2 E2 ↦
            (⟨β, (X (toProdE2 β) : TangentSpace I2c β)⟩ :
              TangentBundle I2c (CotangentBundle I2 E2))) := by
        intro β₀
        refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩
        refine ((hX.contMDiff.comp contMDiff_toProdE2) β₀).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun β ↦
            trivializationAt_tangentSpace_e2_snd β₀ β (X (toProdE2 β)))
      exact (h α).mdifferentiableAt (by simp))
    (by
      have h : ContMDiff I2c I2c.tangent ∞
          (fun β : CotangentBundle I2 E2 ↦
            (⟨β, (Y (toProdE2 β) : TangentSpace I2c β)⟩ :
              TangentBundle I2c (CotangentBundle I2 E2))) := by
        intro β₀
        refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩
        refine ((hY.contMDiff.comp contMDiff_toProdE2) β₀).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun β ↦
            trivializationAt_tangentSpace_e2_snd β₀ β (Y (toProdE2 β)))
      exact (h α).mdifferentiableAt (by simp))
    (by
      have h : ContMDiff 𝓘(ℝ, E2 × F2) 𝓘(ℝ, E2 × F2).tangent ∞
          (fun z : E2 × F2 ↦
            (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, E2 × F2) (E2 × F2))) := by
        intro z
        refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩
        exact (hX.contMDiff z).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ htriv_model z x (X x))
      exact (h (toProdE2 α)).mdifferentiableAt (by simp))
    (by
      have h : ContMDiff 𝓘(ℝ, E2 × F2) 𝓘(ℝ, E2 × F2).tangent ∞
          (fun z : E2 × F2 ↦
            (⟨z, Y z⟩ : TangentBundle 𝓘(ℝ, E2 × F2) (E2 × F2))) := by
        intro z
        refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id, ?_⟩
        exact (hY.contMDiff z).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ htriv_model z x (Y x))
      exact (h (toProdE2 α)).mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall fun β ↦ by rw [(hasMFDerivAt_toProdE2 β).mfderiv]; rfl)
    (Filter.Eventually.of_forall fun β ↦ by rw [(hasMFDerivAt_toProdE2 β).mfderiv]; rfl)
  rw [(hasMFDerivAt_toProdE2 α).mfderiv] at hrel
  change (mlieBracket I2c (fun β : CotangentBundle I2 E2 ↦ (X (toProdE2 β) : TangentSpace I2c β))
      (fun β : CotangentBundle I2 E2 ↦ (Y (toProdE2 β) : TangentSpace I2c β)) α : E2 × F2) =
    (mlieBracket 𝓘(ℝ, E2 × F2) X Y (toProdE2 α) : E2 × F2) at hrel
  exact hrel.trans (congrFun
    (VectorField.mlieBracket_eq_lieBracket
      (V := fun z : E2 × F2 ↦ (X z : TangentSpace 𝓘(ℝ, E2 × F2) z))
      (W := fun z : E2 × F2 ↦ (Y z : TangentSpace 𝓘(ℝ, E2 × F2) z)))
    (toProdE2 α))

/-- **Remark 3.5 (non-Nijenhuisness)** (`ReebCosy.tex:412`): the dual
`(1, 1)`-tensor field `\mathcal{N}` of a bundle map over the identity on `T*Q` is not, in general,
Nijenhuis. Concretely, for `Q = EuclideanSpace ℝ (Fin 2)` and `Ψ(q, p) = (q, (0, q₀ p₁))`, the
Nijenhuis torsion `N_{\mathcal{N}}(∂_{q₁}, ∂_{p₁})` of the smooth coordinate vector fields is
nonzero at `α = ((1, 0), (0, 0))`. -/
theorem exists_dualFoulingOperator_not_nijenhuis :
    ∃ (Ψ : BundleMapOverId 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (α : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (X Y : Cₛ^∞⟮(𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ));
        EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
        (TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :
          CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (EuclideanSpace ℝ (Fin 2)) → Type _)⟯),
      nijenhuisTorsion (dualFoulingOperator Ψ) X Y α ≠ 0 := by
  let vX : E2 × F2 := (e2 1, 0)
  let vY : E2 × F2 := (0, p2 1)
  let Xs : Cₛ^∞⟮I2c; E2 × F2, (TangentSpace I2c : CotangentBundle I2 E2 → Type _)⟯ :=
    constSectionE2 vX
  let Ys : Cₛ^∞⟮I2c; E2 × F2, (TangentSpace I2c : CotangentBundle I2 E2 → Type _)⟯ :=
    constSectionE2 vY
  let X : (β : CotangentBundle I2 E2) → TangentSpace I2c β := fun _ ↦ vX
  let Y : (β : CotangentBundle I2 E2) → TangentSpace I2c β := fun _ ↦ vY
  let z₀ : E2 × F2 := (e2 0, 0)
  let α₀ : CotangentBundle I2 E2 := ofProdE2 z₀
  refine ⟨nonNijenhuisPsi, α₀, Xs, Ys, ?_⟩
  let NX : (E2 × F2) → E2 × F2 := fun z ↦ dualModelOp z vX
  let NY : (E2 × F2) → E2 × F2 := fun z ↦ dualModelOp z vY
  have hNX_eq : ∀ z : E2 × F2, NX z =
      ((z.1 0) • e2 1, (-z.2 (e2 1)) • p2 0) := fun z ↦ by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [NX, dualModelOp, vX, e2]
    · ext u; simp [NX, dualModelOp, vX, e2, p2]
  have hNY_eq : ∀ z : E2 × F2, NY z =
      (0, (z.1 0) • p2 1) := fun z ↦ by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [NY, dualModelOp, vY, e2]
    · ext u; simp [NY, dualModelOp, vY, e2, p2]
  have hNX_cd : ContDiff ℝ ∞ NX := by
    have hfun : NX = fun z : E2 × F2 ↦ ((z.1 0) • e2 1, (-z.2 (e2 1)) • p2 0) :=
      funext hNX_eq
    rw [hfun]
    have hq0 : ContDiff ℝ ∞ (fun z : E2 × F2 ↦ z.1 0) :=
      (p2 0).contDiff.comp contDiff_fst
    have hp1 : ContDiff ℝ ∞ (fun z : E2 × F2 ↦ z.2 (e2 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e2 1)).contDiff.comp contDiff_snd
    exact (hq0.smul contDiff_const).prodMk ((hp1.neg).smul contDiff_const)
  have hNY_cd : ContDiff ℝ ∞ NY := by
    have hfun : NY = fun z : E2 × F2 ↦ ((0 : E2), (z.1 0) • p2 1) :=
      funext hNY_eq
    rw [hfun]
    have hq0 : ContDiff ℝ ∞ (fun z : E2 × F2 ↦ z.1 0) :=
      (p2 0).contDiff.comp contDiff_fst
    exact contDiff_const.prodMk (hq0.smul contDiff_const)
  have hNX_fd : HasFDerivAt NX
      ((((p2 0).comp (ContinuousLinearMap.fst ℝ E2 F2)).smulRight (e2 1)).prod
        ((-((ContinuousLinearMap.apply ℝ ℝ (e2 1)).comp
          (ContinuousLinearMap.snd ℝ E2 F2))).smulRight (p2 0))) z₀ := by
    have hq0 : HasFDerivAt (fun z : E2 × F2 ↦ z.1 0)
        ((p2 0).comp (ContinuousLinearMap.fst ℝ E2 F2)) z₀ :=
      (p2 0).hasFDerivAt.comp z₀ hasFDerivAt_fst
    have hp1 : HasFDerivAt (fun z : E2 × F2 ↦ z.2 (e2 1))
        ((ContinuousLinearMap.apply ℝ ℝ (e2 1)).comp (ContinuousLinearMap.snd ℝ E2 F2)) z₀ :=
      (ContinuousLinearMap.apply ℝ ℝ (e2 1)).hasFDerivAt.comp z₀ hasFDerivAt_snd
    exact ((hq0.smul_const (e2 1)).prodMk ((hp1.neg).smul_const (p2 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hNX_eq)
  have hNY_fd : HasFDerivAt NY
      ((0 : (E2 × F2) →L[ℝ] E2).prod
        (((p2 0).comp (ContinuousLinearMap.fst ℝ E2 F2)).smulRight (p2 1))) z₀ := by
    have hq0 : HasFDerivAt (fun z : E2 × F2 ↦ z.1 0)
        ((p2 0).comp (ContinuousLinearMap.fst ℝ E2 F2)) z₀ :=
      (p2 0).hasFDerivAt.comp z₀ hasFDerivAt_fst
    exact ((hasFDerivAt_const (0 : E2) z₀).prodMk (hq0.smul_const (p2 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hNY_eq)
  have hfunX : (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (X β)) =
      fun β ↦ (NX (toProdE2 β) : TangentSpace I2c β) :=
    funext fun β ↦ dualFoulingOperator_nonNijenhuisPsi_eq β (X β)
  have hfunY : (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (Y β)) =
      fun β ↦ (NY (toProdE2 β) : TangentSpace I2c β) :=
    funext fun β ↦ dualFoulingOperator_nonNijenhuisPsi_eq β (Y β)
  have hbr_XY : (mlieBracket I2c X Y α₀ : E2 × F2) = (0 : E2 × F2) := by
    refine (mlieBracket_const_pull_e2 (fun _ ↦ vX) (fun _ ↦ vY)
      contDiff_const contDiff_const α₀).trans ?_
    change fderiv ℝ (fun _ ↦ vY) (toProdE2 α₀) vX -
      fderiv ℝ (fun _ ↦ vX) (toProdE2 α₀) vY = (0 : E2 × F2)
    simp
  have hbr_NXY : (mlieBracket I2c (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (X β)) Y α₀ :
      E2 × F2) = ((0, p2 0) : E2 × F2) := by
    rw [hfunX]
    refine (mlieBracket_const_pull_e2 NX (fun _ ↦ vY) hNX_cd contDiff_const α₀).trans ?_
    change fderiv ℝ (fun _ ↦ vY) (toProdE2 α₀) (NX (toProdE2 α₀)) -
      fderiv ℝ NX (toProdE2 α₀) vY = ((0, p2 0) : E2 × F2)
    rw [fderiv_const_apply, zero_apply, zero_sub, toProdE2_ofProdE2,
      hNX_fd.fderiv]
    apply Prod.ext
    · ext i; fin_cases i <;> simp [vY, p2, e2]
    · ext u; simp [vY, p2, e2]
  have hbr_XNY : (mlieBracket I2c X (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (Y β)) α₀ :
      E2 × F2) = (0 : E2 × F2) := by
    rw [hfunY]
    refine (mlieBracket_const_pull_e2 (fun _ ↦ vX) NY contDiff_const hNY_cd α₀).trans ?_
    change fderiv ℝ NY (toProdE2 α₀) vX -
      fderiv ℝ (fun _ ↦ vX) (toProdE2 α₀) (NY (toProdE2 α₀)) = (0 : E2 × F2)
    rw [fderiv_const_apply, zero_apply, sub_zero, toProdE2_ofProdE2,
      hNY_fd.fderiv]
    apply Prod.ext
    · ext i; fin_cases i <;> simp [vX, p2, e2]
    · ext u; simp [vX, p2, e2]
  have hbr_NXNY : (mlieBracket I2c (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (X β))
      (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (Y β)) α₀ : E2 × F2) =
      ((0, p2 0) : E2 × F2) := by
    rw [hfunX, hfunY]
    refine (mlieBracket_const_pull_e2 NX NY hNX_cd hNY_cd α₀).trans ?_
    rw [toProdE2_ofProdE2, hNX_fd.fderiv, hNY_fd.fderiv, hNX_eq, hNY_eq]
    apply Prod.ext
    · ext i; fin_cases i <;> simp [z₀, p2, e2]
    · ext u; simp [z₀, p2, e2]
  intro hzero
  have hval : (nijenhuisTorsion (dualFoulingOperator nonNijenhuisPsi) X Y α₀ : E2 × F2) =
      (0 : E2 × F2) := hzero
  rw [nijenhuisTorsion_def] at hval
  change (mlieBracket I2c (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (X β))
      (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (Y β)) α₀ : E2 × F2) -
    (dualFoulingOperator nonNijenhuisPsi α₀
      (mlieBracket I2c (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (X β)) Y α₀ +
        mlieBracket I2c X (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (Y β)) α₀ -
        dualFoulingOperator nonNijenhuisPsi α₀ (mlieBracket I2c X Y α₀)) : E2 × F2) =
      (0 : E2 × F2) at hval
  have hinner : (mlieBracket I2c (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (X β)) Y α₀ +
        mlieBracket I2c X (fun β ↦ dualFoulingOperator nonNijenhuisPsi β (Y β)) α₀ -
        dualFoulingOperator nonNijenhuisPsi α₀ (mlieBracket I2c X Y α₀) : E2 × F2) =
      ((0, p2 0) : E2 × F2) := by
    rw [hbr_NXY, hbr_XNY, dualFoulingOperator_nonNijenhuisPsi_eq, hbr_XY]
    change ((0, p2 0) : E2 × F2) + (0 : E2 × F2) -
      dualModelOp (toProdE2 α₀) (0 : E2 × F2) = ((0, p2 0) : E2 × F2)
    apply Prod.ext
    · ext i; fin_cases i <;> simp [dualModelOp]
    · ext u; simp [dualModelOp]
  rw [dualFoulingOperator_nonNijenhuisPsi_eq, hbr_NXNY, hinner, toProdE2_ofProdE2] at hval
  change ((0, p2 0) : E2 × F2) - dualModelOp z₀ (0, p2 0) = (0 : E2 × F2) at hval
  have hcomp := congrArg (fun w : E2 × F2 ↦ w.2 (e2 0)) hval
  simp [dualModelOp, z₀, p2, e2] at hcomp

end NonNijenhuisWitness

end Papers.arxiv_2607_17407
