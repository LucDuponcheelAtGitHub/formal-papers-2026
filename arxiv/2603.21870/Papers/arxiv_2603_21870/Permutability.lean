module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Mason Pember, Wayne Rossman,
   "Special cases of the discretization principle via permutability", arXiv:2603.21870,
   https://arxiv.org/abs/2603.21870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21870.SmoothIsothermic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permutability of Isotropic and Finite Darboux Transformations

Formalization of Theorem 2.3 of Section 2.1.1 of Cho, Pember, and Rossman
(`arXiv:2603.21870`): permutability between `(SPlus, SHatPlus)` (`μ ≠ 0`) and `(SPlus, SNeg)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_21870

open Module Projectivization TauCeti
open scoped ContDiff Manifold

section AlgebraicHelpers

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem mem_span_of_mem {L : Projectivization ℝ V} {u v : V} (hu : u ∈ L.submodule)
    (hu0 : u ≠ 0) (hv : v ∈ L.submodule) : ∃ c : ℝ, c • u = v :=
  Submodule.mem_span_singleton.mp ((line_submodule_eq_span hu hu0) ▸ hv)

private theorem rep_eq_smul_of_mem {L : Projectivization ℝ V} {u : V} (hu : u ∈ L.submodule)
    (hu0 : u ≠ 0) : ∃ α : ℝ, α ≠ 0 ∧ L.rep = α • u := by
  rcases mem_span_of_mem hu hu0 (rep_mem_line L) with ⟨α, hα⟩
  exact ⟨α, fun h0 ↦ L.rep_ne_zero (by simp [← hα, h0]), hα.symm⟩

private theorem ortho_of_ortho_reps {B : LinearMap.BilinForm ℝ V} {L₁ L₂ : Projectivization ℝ V}
    (hortho : B L₁.rep L₂.rep = 0) {v₁ v₂ : V} (hv₁ : v₁ ∈ L₁.submodule)
    (hv₂ : v₂ ∈ L₂.submodule) : B v₁ v₂ = 0 := by
  rcases mem_span_of_mem (rep_mem_line L₁) L₁.rep_ne_zero hv₁ with ⟨_, rfl⟩
  rcases mem_span_of_mem (rep_mem_line L₂) L₂.rep_ne_zero hv₂ with ⟨_, rfl⟩; simp [hortho]

private theorem proj_eq_of_smul {L₁ L₂ : Projectivization ℝ V} {u v : V} (hu : u ∈ L₁.submodule)
    (hu0 : u ≠ 0) (hv : v ∈ L₂.submodule) (hv0 : v ≠ 0) {a b : ℝ} (ha : a ≠ 0)
    (heq : a • u = b • v) : L₁ = L₂ := by
  have mk_eq (L : Projectivization ℝ V) {w : V} (hw : w ∈ L.submodule) (hw0 : w ≠ 0) :
      Projectivization.mk ℝ w hw0 = L := by
    rw [← L.mk_rep, Projectivization.mk_eq_mk_iff']
    exact mem_span_of_mem (rep_mem_line L) L.rep_ne_zero hw
  have hmk : Projectivization.mk ℝ u hu0 = Projectivization.mk ℝ v hv0 := by
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨a⁻¹ * b, by rw [mul_smul, ← heq, inv_smul_smul₀ ha]⟩
  rwa [mk_eq L₁ hu hu0, mk_eq L₂ hv hv0] at hmk

private theorem inWedgeTwoLines_sq_zero {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {L₁ L₂ : Projectivization ℝ V} (hL₁ : B.IsNullLine L₁) (hL₂ : B.IsNullLine L₂)
    (hortho : B L₁.rep L₂.rep = 0) {biv : ExteriorAlgebra ℝ V}
    (hbiv : InWedgeTwoLines L₁ L₂ biv) : B.wedgeSkewEndo biv ∘ₗ B.wedgeSkewEndo biv = 0 := by
  rcases Submodule.mem_span_singleton.mp hbiv with ⟨c, rfl⟩
  rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
    B.wedgeSkewEndo_sq_eq_zero_of_totallyIsotropic hB (isNullLine_apply hL₁ (rep_mem_line L₁))
      (isNullLine_apply hL₂ (rep_mem_line L₂)) hortho, smul_zero, smul_zero]

private theorem eta_apply_lift_eq_zero {B : LinearMap.BilinForm ℝ V} {L : Projectivization ℝ V}
    (hL : B.IsNullLine L) {u : V} (hu : u ∈ L.submodule) {ξ : ExteriorAlgebra ℝ V}
    (hξ : InWedgePerp B L ξ) : B.wedgeSkewEndo ξ u = 0 := by
  induction hξ using Submodule.span_induction with
  | mem _ hζ =>
    rcases hζ with ⟨p, hp, q, hq, rfl⟩
    rcases mem_span_of_mem (rep_mem_line L) L.rep_ne_zero hp with ⟨_, rfl⟩
    rcases mem_span_of_mem (rep_mem_line L) L.rep_ne_zero hu with ⟨_, rfl⟩
    simp [B.wedgeSkewEndo_ι_mul_ι, isNullLine_apply hL (rep_mem_line L), hq L.rep (rep_mem_line L)]
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [map_add, h1, h2]
  | smul _ _ _ ih => simp [map_smul, ih]

private theorem notOrtho_ne_zero {B : LinearMap.BilinForm ℝ V} {L₁ L₂ : Projectivization ℝ V}
    (hno : B.NotOrthoLines L₁ L₂) {v₁ v₂ : V} (hv₁ : v₁ ∈ L₁.submodule) (hv₁0 : v₁ ≠ 0)
    (hv₂ : v₂ ∈ L₂.submodule) (hv₂0 : v₂ ≠ 0) : B v₁ v₂ ≠ 0 :=
  (B.notOrthoLines_iff_of_mem hv₁ hv₁0 hv₂ hv₂0).mp hno

end AlgebraicHelpers

section ManifoldHelpers

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem mdifferentiable_bilin_apply {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] (Φ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : M → F₁} {g : M → F₂}
    (hf : MDifferentiable I 𝓘(ℝ, F₁) f) (hg : MDifferentiable I 𝓘(ℝ, F₂) g) :
    MDifferentiable I 𝓘(ℝ, F₃) (fun y ↦ Φ (f y) (g y)) :=
  fun x ↦ (Φ.mdifferentiableAt.comp x (hf x)).clm_apply (hg x)

private theorem contMDiff_bilin_apply {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] (Φ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : M → F₁} {g : M → F₂}
    (hf : ContMDiff I 𝓘(ℝ, F₁) ∞ f) (hg : ContMDiff I 𝓘(ℝ, F₂) ∞ g) :
    ContMDiff I 𝓘(ℝ, F₃) ∞ (fun y ↦ Φ (f y) (g y)) := (Φ.contMDiff.comp hf).clm_apply hg

private theorem mvfderiv_bilin_apply {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] (Φ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {f : M → F₁} {g : M → F₂} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F₁) f x) (hg : MDifferentiableAt I 𝓘(ℝ, F₂) g x)
    (v : TangentSpace I x) : mvfderiv I (fun y ↦ Φ (f y) (g y)) x v =
      Φ (mvfderiv I f x v) (g x) + Φ (f x) (mvfderiv I g x v) := by
  have hc := Φ.mdifferentiableAt.comp x hf
  have hux : UniqueDiffWithinAt ℝ (Set.range I) (extChartAt I x x) := I.uniqueDiffWithinAt_image
  have hc_d := hc.differentiableWithinAt_writtenInExtChartAt
  have hg_d := hg.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id] at hc_d hg_d
  let vE : E := v
  have h1 := congrArg (fun L : E →L[ℝ] F₃ ↦ L vE) (fderivWithin_clm_apply hux hc_d hg_d)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    (extChartAt I x).left_inv (mem_extChartAt_source x)] at h1
  have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] F₃ ↦ L v) (hc.clm_apply hg).mvfderiv
  have h2 := congrArg (fun L : TangentSpace I x →L[ℝ] F₂ ↦ L v) hg.mvfderiv
  have h3 := congrArg (fun L : TangentSpace I x →L[ℝ] (F₂ →L[ℝ] F₃) ↦ L v) hc.mvfderiv
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_def, id] at h0 h2 h3
  have h0' : mvfderiv I (fun y ↦ Φ (f y) (g y)) x v = fderivWithin ℝ (fun y ↦ Φ
      (f ((extChartAt I x).symm y)) (g ((extChartAt I x).symm y))) (Set.range I)
      (extChartAt I x x) vE := h0
  have h2' : fderivWithin ℝ (fun y ↦ g ((extChartAt I x).symm y)) (Set.range I)
      (extChartAt I x x) vE = mvfderiv I g x v := h2.symm
  have h3' : fderivWithin ℝ (fun y ↦ Φ (f ((extChartAt I x).symm y))) (Set.range I)
      (extChartAt I x x) vE = mvfderiv I (fun y ↦ Φ (f y)) x v := h3.symm
  rw [h0', h1, h2', h3', add_comm]; congr 1
  exact congrFun (congrArg DFunLike.coe (Φ.mvfderiv_comp_apply hf v)) (g x)

private theorem mextDeriv_zero_eval [IsManifold I 2 M] (φ : SmoothForm I M (V →L[ℝ] V) 0)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun w ↦ φ.1 w ![]) x v = (mextDerivₗ I 0 φ).1 x ![v] := by
  rw [show (fun w ↦ φ.1 w ![]) = fun w ↦ φ.1 w 0 from
    funext fun w ↦ congrArg (φ.1 w) (Subsingleton.elim _ _), mextDerivₗ_zero_apply]

private theorem cam1_add {G F : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (φ : G [⋀^Fin 1]→L[ℝ] F) (v₁ v₂ : G) :
    φ ![v₁ + v₂] = φ ![v₁] + φ ![v₂] := by
  rw [show (![v₁ + v₂] : Fin 1 → G) = Function.update ![v₁] 0 (v₁ + v₂) from by
    ext i; fin_cases i; rfl, ContinuousAlternatingMap.map_update_add]
  simp [show Function.update ![v₁] 0 v₁ = ![v₁] from by ext i; fin_cases i; simp,
    show Function.update ![v₁] 0 v₂ = ![v₂] from by ext i; fin_cases i; simp]

private theorem cam1_smul {G F : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (φ : G [⋀^Fin 1]→L[ℝ] F) (r : ℝ)
    (v : G) : φ ![r • v] = r • φ ![v] := by
  rw [show (![r • v] : Fin 1 → G) = Function.update ![v] 0 (r • v) from by
    ext i; fin_cases i; rfl, ContinuousAlternatingMap.map_update_smul]
  simp [show Function.update ![v] 0 v = ![v] from by ext i; fin_cases i; simp]

variable [FiniteDimensional ℝ V]

private def bilinToCont (B : LinearMap.BilinForm ℝ V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.comp B).toContinuousLinearMap

private theorem bilinToCont_apply (B : LinearMap.BilinForm ℝ V) (u w : V) :
    bilinToCont B u w = B u w := by simp [bilinToCont, LinearMap.coe_toContinuousLinearMap']

private def wedgeCLM (B : LinearMap.BilinForm ℝ V) : V →L[ℝ] V →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ (B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ u *
            ExteriorAlgebra.ι ℝ w)).toContinuousLinearMap
          map_add' := fun _ _ ↦ by ext y; simp [mul_add, map_add]
          map_smul' := fun _ _ ↦ by ext y; simp [Algebra.mul_smul_comm, map_smul] }
      map_add' := fun _ _ ↦ by ext w y; simp [add_mul, map_add,
        LinearMap.coe_toContinuousLinearMap']
      map_smul' := fun _ _ ↦ by
        ext w y; simp [Algebra.smul_mul_assoc, map_smul, LinearMap.coe_toContinuousLinearMap'] }

private theorem wedgeCLM_apply (B : LinearMap.BilinForm ℝ V) (u w y : V) :
    wedgeCLM B u w y = B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ w) y := by
  simp [wedgeCLM, LinearMap.coe_toContinuousLinearMap']

private theorem mextDeriv_zero_skew_of_pt [IsManifold I 2 M] (B : LinearMap.BilinForm ℝ V)
    (φ : SmoothForm I M (V →L[ℝ] V) 0)
    (hskew_pt : ∀ w y z, B (φ.1 w ![] y) z + B y (φ.1 w ![] z) = 0)
    (x : M) (v : TangentSpace I x) (y z : V) :
    B ((mextDerivₗ I 0 φ).1 x ![v] y) z + B y ((mextDerivₗ I 0 φ).1 x ![v] z) = 0 := by
  let Bc := bilinToCont B; have hΦ := smoothFormZero_mdifferentiable φ
  have h1 : MDifferentiable I 𝓘(ℝ, V) (fun w ↦ φ.1 w ![] y) := fun w ↦
    (ContinuousLinearMap.apply ℝ V y).mdifferentiableAt.comp w (hΦ w)
  have h2 : MDifferentiable I 𝓘(ℝ, V) (fun w ↦ φ.1 w ![] z) := fun w ↦
    (ContinuousLinearMap.apply ℝ V z).mdifferentiableAt.comp w (hΦ w)
  have ha1 : mvfderiv I (fun w ↦ φ.1 w ![] y) x v = (mvfderiv I (fun w ↦ φ.1 w ![]) x v) y :=
    (ContinuousLinearMap.apply ℝ V y).mvfderiv_comp_apply (hΦ x) v
  have ha2 : mvfderiv I (fun w ↦ φ.1 w ![] z) x v = (mvfderiv I (fun w ↦ φ.1 w ![]) x v) z :=
    (ContinuousLinearMap.apply ℝ V z).mvfderiv_comp_apply (hΦ x) v
  have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x v) (show (fun w ↦ Bc (φ.1 w ![] y) z) +
    (fun w ↦ Bc y (φ.1 w ![] z)) = 0 from funext fun w ↦ by
      simp [Bc, bilinToCont_apply, hskew_pt w y z])
  rw [mvfderiv_add (mdifferentiable_bilin_apply Bc h1 mdifferentiable_const x)
      (mdifferentiable_bilin_apply Bc mdifferentiable_const h2 x), mvfderiv_zero, add_apply,
    zero_apply, mvfderiv_bilin_apply Bc (h1 x) (mdifferentiable_const (c := z) x) v,
    mvfderiv_bilin_apply Bc (mdifferentiable_const (c := y) x) (h2 x) v, ha1, ha2] at hd
  simpa only [mvfderiv_const, zero_apply, map_zero, zero_add, add_zero, Bc, bilinToCont_apply,
    mextDeriv_zero_eval] using hd

private theorem deriv_bilin_eq_zero (B : LinearMap.BilinForm ℝ V) {a b : M → V}
    (ha : MDifferentiable I 𝓘(ℝ, V) a) (hb : MDifferentiable I 𝓘(ℝ, V) b)
    (hab : ∀ w : M, B (a w) (b w) = 0) (x : M) (v : TangentSpace I x) :
    B (mvfderiv I a x v) (b x) + B (a x) (mvfderiv I b x v) = 0 := by
  let Bc := bilinToCont B
  have hd := congrArg (fun f : M → ℝ ↦ mvfderiv I f x v) (show (fun w ↦ Bc (a w) (b w)) = 0 from
    funext fun w ↦ by simp [Bc, bilinToCont_apply, hab w])
  rw [mvfderiv_bilin_apply Bc (ha x) (hb x) v, mvfderiv_zero, zero_apply] at hd
  simpa only [Bc, bilinToCont_apply] using hd

end ManifoldHelpers

section UnipotentGaugeConnection

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem unipotentGauge_alg_step {W : Type*} [AddCommGroup W] [Module ℝ W] (t : ℝ)
    (ξx ηx dξx : W →ₗ[ℝ] W) (ds sx : W) (hsq : ∀ y, ξx (ξx y) = 0)
    (hcomm : ∀ y, ξx (ηx y) = ηx (ξx y)) (hd : ∀ y, ξx (dξx y) = 0) :
    (ds - t • (ξx ds + dξx sx) + t • ηx (sx - t • ξx sx)) +
      t • ξx (ds - t • (ξx ds + dξx sx) + t • ηx (sx - t • ξx sx)) = ds + t • (ηx sx - dξx sx) := by
  simp [hsq, hcomm, hd]; module

omit [IsManifold I 2 M] in
private theorem bilinear_eval_sub_deriv (Φ : M → (V →L[ℝ] V))
    (hΦ : MDifferentiable I 𝓘(ℝ, V →L[ℝ] V) Φ) (t : ℝ) {s : M → V}
    (hs : MDifferentiable I 𝓘(ℝ, V) s) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ s y - t • (Φ y (s y))) x v =
      mvfderiv I s x v - t • (Φ x (mvfderiv I s x v) + (mvfderiv I Φ x v) (s x)) := by
  have hf_diff := mdifferentiable_bilin_apply (ContinuousLinearMap.apply ℝ V) hs hΦ
  have hcomp := mvfderiv_bilin_apply (ContinuousLinearMap.apply ℝ V) (hs x) (hΦ x) v
  have hsub : (fun y ↦ s y - t • (Φ y (s y))) =
      s - t • (fun y ↦ ContinuousLinearMap.apply ℝ V (s y) (Φ y)) := rfl
  have hsm : (t • fun y ↦ ContinuousLinearMap.apply ℝ V (s y) (Φ y)) =
      fun y ↦ t • ContinuousLinearMap.apply ℝ V (s y) (Φ y) := rfl
  have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] V ↦ L v)
    (mvfderiv_sub (hs x) ((hf_diff x).const_smul t))
  have h2 := congrArg (fun L : TangentSpace I x →L[ℝ] V ↦ L v) (mvfderiv_const_smul (hf_diff x) t)
  simp only [sub_apply, smul_apply] at h1 h2
  rw [hsub, h1, hsm, h2]; simp only [ContinuousLinearMap.apply_apply] at hcomp ⊢; rw [hcomp]

/-- **Unipotent gauge transformation of an associated connection**: for any smooth bivector section
`ξ ∈ Γ(f ∧ f⊥)` inducing `ξForm = Φ_B(ξ)` and satisfying `ξForm(d ξForm) = 0`, the left gauge
action of `exp(t Φ_B(ξ))` carries `d + t η` to `d + t (η - d(Φ_B(ξ)))`. -/
theorem unipotentGauge_assocConn {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {L : M → Projectivization ℝ V} (hL : ∀ x : M, B.IsNullLine (L x))
    {u w : M → V} (hu : ∀ x : M, u x ∈ (L x).submodule) (hw : ∀ x : M, B (u x) (w x) = 0)
    {ξ : M → ExteriorAlgebra ℝ V}
    (hξ : ∀ x : M, ξ x ∈ ℝ ∙ (ExteriorAlgebra.ι ℝ (u x) * ExteriorAlgebra.ι ℝ (w x)))
    (ξForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hξForm : ∀ (x : M) (y : V), ξForm.1 x ![] y = B.wedgeSkewEndo (ξ x) y)
    (hΦ_dΦ : ∀ (x : M) (v : TangentSpace I x) (y : V),
      ξForm.1 x ![] ((mextDerivₗ I 0 ξForm).1 x ![v] y) = 0)
    {eta : SmoothForm I M (V →L[ℝ] V) 1}
    {etaWedge : ∀ x : M, TangentSpace I x →ₗ[ℝ] ExteriorAlgebra ℝ V}
    (hetaWedge : ∀ (x : M) (v : TangentSpace I x), InWedgePerp B (L x) (etaWedge x v))
    (heta : ∀ (x : M) (v : TangentSpace I x) (y : V),
      eta.1 x ![v] y = B.wedgeSkewEndo (etaWedge x v) y)
    (hsq : ∀ x : M, B.wedgeSkewEndo (ξ x) ∘ₗ B.wedgeSkewEndo (ξ x) = 0)
    (t : ℝ) {s : M → V} (hs : MDifferentiable I 𝓘(ℝ, V) s) :
    gaugeAct (fun x ↦ unipotentGaugeEquiv B (hsq x) t) (assocConn eta t) s =
      assocConn (eta - mextDerivₗ I 0 ξForm) t s := by
  have hΦ_comm (x : M) (v : TangentSpace I x) (y : V) :
      ξForm.1 x ![] (eta.1 x ![v] y) = eta.1 x ![v] (ξForm.1 x ![] y) := by
    have hξ_perp : InWedgePerp B (L x) (ξ x) := by
      rcases Submodule.mem_span_singleton.mp (hξ x) with ⟨c, hcx⟩; rw [← hcx]
      by_cases hu0 : u x = 0
      · rw [hu0, map_zero, zero_mul, smul_zero]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ c (Submodule.subset_span ⟨u x, hu x, w x, fun z hz ↦ ?_, rfl⟩)
        rcases mem_span_of_mem (rep_mem_line (L x)) (L x).rep_ne_zero hz with ⟨_, rfl⟩
        rcases mem_span_of_mem (rep_mem_line (L x)) (L x).rep_ne_zero (hu x) with ⟨b, hb⟩
        have hb0 : b ≠ 0 := fun h0 ↦ hu0 (by rw [← hb, h0, zero_smul])
        have h1 := hw x; rw [← hb, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
        simp [(mul_eq_zero.mp h1).resolve_left hb0]
    have hc := LinearMap.congr_fun
      (inWedgePerp_wedgeSkewEndo_comm hB (hL x) hξ_perp (hetaWedge x v)) y
    simp only [LinearMap.comp_apply] at hc; rw [hξForm, heta x v, heta x v, hξForm, hc]
  funext x v
  have hinv_fn : (fun y ↦ (unipotentGaugeEquiv B (hsq y) t).symm (s y)) =
      fun y ↦ s y - t • (ξForm.1 y ![] (s y)) := funext fun y ↦ by
    simp [unipotentGaugeEquiv_symm_apply, B.unipotentGauge_apply, hξForm, neg_smul, sub_eq_add_neg]
  have hderiv_inv : mvfderiv I (fun y ↦ (unipotentGaugeEquiv B (hsq y) t).symm (s y)) x v =
      mvfderiv I s x v - t • (ξForm.1 x ![] (mvfderiv I s x v) +
        (mextDerivₗ I 0 ξForm).1 x ![v] (s x)) := by
    rw [hinv_fn, bilinear_eval_sub_deriv (fun y ↦ ξForm.1 y ![])
      (smoothFormZero_mdifferentiable ξForm) t hs x v, mextDeriv_zero_eval]
  simp only [gaugeAct_apply, assocConn_apply, unipotentGaugeEquiv_apply, B.unipotentGauge_apply,
    ← hξForm, AddSubgroupClass.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.coe_sub, sub_apply]
  rw [hderiv_inv, congrFun hinv_fn x]
  exact unipotentGauge_alg_step t (ξForm.1 x ![]).toLinearMap (eta.1 x ![v]).toLinearMap
    ((mextDerivₗ I 0 ξForm).1 x ![v]).toLinearMap (mvfderiv I s x v) (s x)
    (fun y ↦ by
      change ξForm.1 x ![] (ξForm.1 x ![] y) = 0; rw [hξForm, hξForm]
      exact LinearMap.congr_fun (hsq x) y) (hΦ_comm x v) (hΦ_dΦ x v)

private theorem exists_inWedgePerp_of_skew_maps_perp_to_line {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {L : Projectivization ℝ V} {w z₀ : V} (hw_mem : w ∈ L.submodule)
    (hz0 : B w z₀ ≠ 0) (A : V →ₗ[ℝ] V) (hAskew : ∀ x y : V, B (A x) y + B x (A y) = 0)
    (hAw : A w = 0) (hAperp : ∀ y : V, B y w = 0 → A y ∈ ℝ ∙ w) :
    InWedgePerp B L (ExteriorAlgebra.ι ℝ w * ExteriorAlgebra.ι ℝ ((B w z₀)⁻¹ • A z₀)) ∧
      B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ w * ExteriorAlgebra.ι ℝ ((B w z₀)⁻¹ • A z₀)) = A := by
  have hspan := line_submodule_eq_span hw_mem (fun h0 ↦ hz0 (by simp [h0]))
  refine ⟨Submodule.subset_span ⟨w, hw_mem, (B w z₀)⁻¹ • A z₀, fun u hu ↦ ?_, rfl⟩, ?_⟩
  · rcases Submodule.mem_span_singleton.mp (hspan ▸ hu) with ⟨_, rfl⟩
    have hwAz0 := hAskew w z₀; rw [hAw, map_zero, LinearMap.zero_apply, zero_add] at hwAz0
    simp [hwAz0]
  · ext y; rw [B.wedgeSkewEndo_ι_mul_ι]; simp only [map_smul, smul_eq_mul]
    set y' : V := y - (B y w / B w z₀) • z₀
    have hy'w : B y' w = 0 := by
      simp only [y', map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hB.eq z₀ w]; field_simp [hz0]; ring
    rcases Submodule.mem_span_singleton.mp (hAperp y' hy'w) with ⟨c', hc'⟩
    have hz0Az0 : B z₀ (A z₀) = 0 := by have h := hAskew z₀ z₀; rw [hB.eq (A z₀) z₀] at h; linarith
    have h1 : B (A y') z₀ = -B y (A z₀) := by
      rw [eq_neg_of_add_eq_zero_left (hAskew y' z₀)]; simp [y', map_sub, map_smul, hz0Az0]
    have hc'_val : c' = -(B y (A z₀) * (B w z₀)⁻¹) := by
      have h2 : c' * B w z₀ = -B y (A z₀) := by
        rw [← h1, ← hc', map_smul, LinearMap.smul_apply, smul_eq_mul]
      calc c' = (c' * B w z₀) * (B w z₀)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz0, mul_one]
        _ = -(B y (A z₀) * (B w z₀)⁻¹) := by rw [h2]; ring
    calc B y w • ((B w z₀)⁻¹ • A z₀) - ((B w z₀)⁻¹ * B y (A z₀)) • w
        = c' • w + (B y w / B w z₀) • A z₀ := by
          rw [hc'_val, div_eq_mul_inv, mul_comm (B y w) (B w z₀)⁻¹]; module
      _ = A (y' + (B y w / B w z₀) • z₀) := by rw [hc', map_add, map_smul]
      _ = A y := by simp [y']

end UnipotentGaugeConnection

section PointwisePermutability

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem permiso_pointwise_algebra {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {LPos LNeg LhatPos : Projectivization ℝ V} (hne_pm : LPos ≠ LNeg)
    (hnull_p : B.IsNullLine LPos) (hnull_n : B.IsNullLine LNeg) (hnull_hp : B.IsNullLine LhatPos)
    {vPos vNeg vhatPos : V} (hmem_p : vPos ∈ LPos.submodule) (hvPos0 : vPos ≠ 0)
    (hmem_n : vNeg ∈ LNeg.submodule) (hvNeg0 : vNeg ≠ 0) (hmem_hp : vhatPos ∈ LhatPos.submodule)
    (hvhatPos0 : vhatPos ≠ 0) (hortho_pn : B vPos vNeg = 0) (hno_p : B.NotOrthoLines LPos LhatPos)
    (hno_n : B.NotOrthoLines LNeg LhatPos) {μ : ℝ} (hμ : μ ≠ 0) {τx : ExteriorAlgebra ℝ V}
    (htau : InWedgeTwoLines LPos LNeg τx) (hτ_ne : τx ≠ 0) :
    let vhatNeg := B.unipotentGauge τx μ vhatPos
    ∃ (hvhatNeg0 : vhatNeg ≠ 0),
      let LhatNeg := Projectivization.mk ℝ vhatNeg hvhatNeg0
      let tauHatx := (μ * B vhatPos vPos * B vhatPos vNeg)⁻¹ • (ExteriorAlgebra.ι ℝ vhatPos *
        ExteriorAlgebra.ι ℝ (B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ vPos *
          ExteriorAlgebra.ι ℝ vNeg) vhatPos))
      B.IsNullLine LhatNeg ∧ LhatPos ≠ LhatNeg ∧ B vhatPos vhatNeg = 0 ∧
      B.NotOrthoLines LNeg LhatNeg ∧ B.NotOrthoLines LPos LhatNeg ∧
      InWedgeTwoLines LhatPos LhatNeg tauHatx ∧
      B.wedgeSkewEndo tauHatx ∘ₗ B.wedgeSkewEndo tauHatx = 0 ∧
      ∀ t : ℝ, t ≠ μ → B.lorentzBoost LNeg LhatNeg (1 - t / μ) ∘ₗ B.unipotentGauge τx t =
          B.unipotentGauge tauHatx t ∘ₗ B.lorentzBoost LPos LhatPos (1 - t / μ) := by
  intro vhatNeg
  rcases rep_eq_smul_of_mem hmem_p hvPos0 with ⟨α, _, hrep_p⟩
  rcases rep_eq_smul_of_mem hmem_n hvNeg0 with ⟨β, _, hrep_n⟩
  rcases Submodule.mem_span_singleton.mp htau with ⟨c₀, hc₀⟩; set c : ℝ := c₀ * (α * β)
  have hτ_eq : τx = c • (ExteriorAlgebra.ι ℝ vPos * ExteriorAlgebra.ι ℝ vNeg) := by
    rw [← hc₀, hrep_p, hrep_n]
    simp only [c, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    congr 1; ring
  have hc : c ≠ 0 := fun h0 ↦ hτ_ne (by simp [hτ_eq, h0])
  have hgauge_τ (t : ℝ) (y : V) : B.unipotentGauge τx t y =
      B.unipotentGauge (ExteriorAlgebra.ι ℝ vPos * ExteriorAlgebra.ι ℝ vNeg) (c * t) y := by
    simp [B.unipotentGauge_apply, hτ_eq, smul_smul, mul_comm c]
  set vhatNeg₀ :=
    B.unipotentGauge (ExteriorAlgebra.ι ℝ vPos * ExteriorAlgebra.ι ℝ vNeg) (c * μ) vhatPos
  have hvhatNeg_eq : vhatNeg = vhatNeg₀ := hgauge_τ μ vhatPos
  have hhol := B.isotropicFinite_holonomy hB hne_pm hnull_p hnull_n hnull_hp hmem_p hvPos0 hmem_n
    hvNeg0 hmem_hp hvhatPos0 hortho_pn hno_p hno_n (mul_ne_zero hc hμ)
  have hvhatNeg0 : vhatNeg ≠ 0 := fun h0 ↦ by
    rw [hvhatNeg_eq] at h0
    have hiso := B.unipotentGauge_isometry hB (B.wedgeSkewEndo_sq_eq_zero_of_totallyIsotropic hB
      (isNullLine_apply hnull_p hmem_p) (isNullLine_apply hnull_n hmem_n) hortho_pn)
      (c * μ) vhatPos vPos
    change B vhatNeg₀ _ = _ at hiso; rw [h0, map_zero] at hiso
    exact notOrtho_ne_zero hno_p hmem_p hvPos0 hmem_hp hvhatPos0 (hB.eq vPos vhatPos ▸ hiso.symm)
  refine ⟨hvhatNeg0, ?_⟩
  set LhatNeg := Projectivization.mk ℝ vhatNeg hvhatNeg0
  set tauHatx := (μ * B vhatPos vPos * B vhatPos vNeg)⁻¹ • (ExteriorAlgebra.ι ℝ vhatPos *
    ExteriorAlgebra.ι ℝ (B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ vPos * ExteriorAlgebra.ι ℝ vNeg)
      vhatPos))
  set tauHat_hol := ((c * μ) ^ 2 * B vhatPos vPos * B vhatPos vNeg)⁻¹ •
    (ExteriorAlgebra.ι ℝ vhatPos * ExteriorAlgebra.ι ℝ vhatNeg₀)
  have htauHat_eq : tauHatx = c • tauHat_hol := by
    have hwedge_ι : ExteriorAlgebra.ι ℝ vhatPos * ExteriorAlgebra.ι ℝ vhatNeg₀ = (c * μ) •
        (ExteriorAlgebra.ι ℝ vhatPos * ExteriorAlgebra.ι ℝ (B.wedgeSkewEndo
          (ExteriorAlgebra.ι ℝ vPos * ExteriorAlgebra.ι ℝ vNeg) vhatPos)) := by
      simp [vhatNeg₀, B.unipotentGauge_apply, mul_add, Algebra.mul_smul_comm]
    simp only [tauHatx, tauHat_hol, hwedge_ι, smul_smul]; congr 1; field_simp [hc, hμ]
  have hgauge_tauHat (t : ℝ) (y : V) :
      B.unipotentGauge tauHatx t y = B.unipotentGauge tauHat_hol (c * t) y := by
    simp [B.unipotentGauge_apply, htauHat_eq, smul_smul, mul_comm c]
  rcases hhol with ⟨hnull_hn, hne_hp_hn, hortho_hp_hn, hno_n_hn, hno_p_hn, hcompat_hol⟩
  rw [show Projectivization.mk ℝ vhatNeg₀ (hvhatNeg_eq ▸ hvhatNeg0) = LhatNeg by
    simp only [LhatNeg, hvhatNeg_eq]] at hnull_hn hne_hp_hn hno_n_hn hno_p_hn hcompat_hol
  change B vhatPos vhatNeg₀ = 0 at hortho_hp_hn; rw [← hvhatNeg_eq] at hortho_hp_hn
  rcases rep_eq_smul_of_mem hmem_hp hvhatPos0 with ⟨γ, hγ0, hrep_hp⟩
  rcases rep_eq_smul_of_mem (L := LhatNeg) (by simp [LhatNeg, Projectivization.submodule_mk])
    hvhatNeg0 with ⟨δ, hδ0, hrep_hn⟩
  have hin_two : InWedgeTwoLines LhatPos LhatNeg tauHatx := by
    rw [inWedgeTwoLines_iff, Submodule.mem_span_singleton]
    refine ⟨c * ((c * μ) ^ 2 * B vhatPos vPos * B vhatPos vNeg)⁻¹ * (γ * δ)⁻¹, ?_⟩
    rw [htauHat_eq]; simp [tauHat_hol, hrep_hp, hrep_hn, hvhatNeg_eq, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]; congr 1; field_simp [hγ0, hδ0]
  refine ⟨hnull_hn, hne_hp_hn, hortho_hp_hn, hno_n_hn, hno_p_hn, hin_two,
    inWedgeTwoLines_sq_zero hB hnull_hp hnull_hn (by rw [hrep_hp, hrep_hn]; simp [hortho_hp_hn])
      hin_two, fun t htμ ↦ ?_⟩
  ext z; have h1 :=
    LinearMap.congr_fun (hcompat_hol (c * t) (fun h ↦ htμ (mul_left_cancel₀ hc h))) z
  simp only [LinearMap.comp_apply, show 1 - (c * t) / (c * μ) = 1 - t / μ by
    congr 1; field_simp [hc, hμ]] at h1
  rwa [← hgauge_τ t z, ← hgauge_tauHat t] at h1

/-- Any null line `LhatNeg` orthogonal to `LhatPos` and non-orthogonal to `LNeg` whose Lorentz
boost intertwines `U_τ(t)` with some unipotent gauge `U_{tauHat}(t)` along `LhatPos ∧ LhatNeg`
at some `t ∉ {0, μ}` forces `LNeg` and `LhatPos` to be non-orthogonal and `U_τ(μ) vhatPos` to
lie in `LhatNeg`. -/
theorem intertwine_implies_lift_mem {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {LPos LNeg LhatPos LhatNeg : Projectivization ℝ V}
    (hnull_n : B.IsNullLine LNeg)
    (hnull_hp : B.IsNullLine LhatPos) (hnull_hn : B.IsNullLine LhatNeg)
    (hno_p : B.NotOrthoLines LPos LhatPos) (hno_n_hn : B.NotOrthoLines LNeg LhatNeg)
    (hortho_hat : B LhatPos.rep LhatNeg.rep = 0)
    {μ t : ℝ} (hμ : μ ≠ 0) (ht0 : t ≠ 0) (htμ : t ≠ μ)
    {τx tauHatx : ExteriorAlgebra ℝ V}
    (hsq_τ : B.wedgeSkewEndo τx ∘ₗ B.wedgeSkewEndo τx = 0)
    (htauHat : InWedgeTwoLines LhatPos LhatNeg tauHatx)
    (hcompat : B.lorentzBoost LNeg LhatNeg (1 - t / μ) ∘ₗ B.unipotentGauge τx t =
      B.unipotentGauge tauHatx t ∘ₗ B.lorentzBoost LPos LhatPos (1 - t / μ))
    {vhatPos : V} (hvhatPos : vhatPos ∈ LhatPos.submodule) (hvhatPos0 : vhatPos ≠ 0) :
    B.NotOrthoLines LNeg LhatPos ∧
      B.unipotentGauge τx μ vhatPos ∈ LhatNeg.submodule := by
  set lam : ℝ := 1 - t / μ
  have hlam : lam ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ htμ ((div_eq_one_iff_eq hμ).mp heq.symm))
  have hB_vhp_hn : B vhatPos LhatNeg.rep = 0 :=
    ortho_of_ortho_reps hortho_hat hvhatPos (rep_mem_line LhatNeg)
  have hB_vhp_hp : B vhatPos LhatPos.rep = 0 :=
    ortho_of_ortho_reps (isNullLine_apply hnull_hp (rep_mem_line LhatPos)) hvhatPos
      (rep_mem_line LhatPos)
  have htauHat_zero : B.wedgeSkewEndo tauHatx vhatPos = 0 := by
    rcases Submodule.mem_span_singleton.mp htauHat with ⟨c, hc⟩
    rw [← hc]
    simp only [map_smul, LinearMap.smul_apply, B.wedgeSkewEndo_ι_mul_ι, hB_vhp_hp, hB_vhp_hn,
      zero_smul, sub_self, smul_zero]
  have h1 : B.lorentzBoost LNeg LhatNeg lam (B.unipotentGauge τx t vhatPos) = lam • vhatPos := by
    have h := LinearMap.congr_fun hcompat vhatPos
    simp only [LinearMap.comp_apply,
      B.lorentzBoost_apply_right hB hnull_hp hno_p hvhatPos lam,
      B.unipotentGauge_apply, map_smul, htauHat_zero, smul_zero, add_zero] at h
    exact h
  have h2 : B.unipotentGauge τx t vhatPos = B.lorentzBoost LNeg LhatNeg lam⁻¹ (lam • vhatPos) := by
    have h := congrArg (B.lorentzBoost LNeg LhatNeg lam⁻¹) h1
    change (B.lorentzBoost LNeg LhatNeg lam⁻¹ ∘ₗ B.lorentzBoost LNeg LhatNeg lam)
      (B.unipotentGauge τx t vhatPos) = _ at h
    rwa [B.lorentzBoost_comp hB hnull_n hnull_hn hno_n_hn (inv_ne_zero hlam) hlam,
      inv_mul_cancel₀ hlam, B.lorentzBoost_one, LinearMap.id_apply] at h
  rw [B.lorentzBoost_apply_of_reps (rep_mem_line LNeg) LNeg.rep_ne_zero (rep_mem_line LhatNeg)
    LhatNeg.rep_ne_zero lam⁻¹ (lam • vhatPos), B.smul_left, B.smul_left, hB_vhp_hn, mul_zero,
    zero_div, mul_zero, zero_smul, add_zero, B.unipotentGauge_apply] at h2
  set s : ℝ := B vhatPos LNeg.rep / B LNeg.rep LhatNeg.rep
  have htw : t • B.wedgeSkewEndo τx vhatPos =
      (-(t / μ)) • vhatPos + ((t / μ) * s) • LhatNeg.rep := by
    have hcoeff : (lam⁻¹ - 1) * (lam * B vhatPos LNeg.rep / B LNeg.rep LhatNeg.rep) =
        (t / μ) * s := by
      rw [mul_div_assoc, ← mul_assoc, sub_mul, inv_mul_cancel₀ hlam, one_mul]
      simp only [s, lam, sub_sub_cancel]
    have hsub := congrArg (· - vhatPos) h2
    simp only [add_sub_cancel_left, hcoeff] at hsub
    rw [hsub]; simp only [lam]; module
  have hμ_eq : B.unipotentGauge τx μ vhatPos = s • LhatNeg.rep := by
    have hμw : μ • B.wedgeSkewEndo τx vhatPos = (-1 : ℝ) • vhatPos + s • LhatNeg.rep := by
      have h := congrArg (fun v : V ↦ (μ / t) • v) htw
      simp only [smul_add, smul_smul] at h
      rw [div_mul_cancel₀ μ ht0,
        show μ / t * -(t / μ) = -1 by rw [mul_neg, div_mul_div_cancel₀ ht0, div_self hμ],
        show μ / t * (t / μ * s) = s by
          rw [← mul_assoc, div_mul_div_cancel₀ ht0, div_self hμ, one_mul]] at h
      exact h
    rw [B.unipotentGauge_apply, hμw]; module
  have hμ_ne0 : B.unipotentGauge τx μ vhatPos ≠ 0 := fun h0 ↦ hvhatPos0 <| by
    have hid := LinearMap.congr_fun (B.unipotentGauge_comp hsq_τ (-μ) μ) vhatPos
    simp only [LinearMap.comp_apply, neg_add_cancel, B.unipotentGauge_zero, LinearMap.id_apply,
      h0, map_zero] at hid
    exact hid.symm
  have hs0 : s ≠ 0 := fun h0 ↦ hμ_ne0 (by rw [hμ_eq, h0, zero_smul])
  have hBne : B vhatPos LNeg.rep ≠ 0 := fun h0 ↦ hs0 (by simp [s, h0])
  refine ⟨(B.notOrthoLines_iff_of_mem (rep_mem_line LNeg) LNeg.rep_ne_zero hvhatPos hvhatPos0).mpr
    (hB.eq LNeg.rep vhatPos ▸ hBne), ?_⟩
  rw [hμ_eq]
  exact LhatNeg.submodule.smul_mem s (rep_mem_line LhatNeg)

/-- Any fourth null line `LhatNeg` distinct from `LhatPos`, orthogonal to `LhatPos`, and
non-orthogonal to `LNeg` whose Lorentz boost intertwines `U_τ(t)` with `U_{tauHat}(t)` along
`LhatPos ∧ LhatNeg` at some `t ∉ {0, μ}` forces `τ ≠ 0` (mathematical necessity of `hτ_ne` in
Theorem 2.3, `discPrinciple-new.tex:394-397`). -/
theorem permiso_tau_ne_zero_necessary {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {LPos LNeg LhatPos LhatNeg : Projectivization ℝ V}
    (hne_hat : LhatPos ≠ LhatNeg)
    (hnull_n : B.IsNullLine LNeg)
    (hnull_hp : B.IsNullLine LhatPos) (hnull_hn : B.IsNullLine LhatNeg)
    (hno_p : B.NotOrthoLines LPos LhatPos) (hno_n_hn : B.NotOrthoLines LNeg LhatNeg)
    (hortho_hat : B LhatPos.rep LhatNeg.rep = 0)
    {μ t : ℝ} (hμ : μ ≠ 0) (ht0 : t ≠ 0) (htμ : t ≠ μ)
    {τx tauHatx : ExteriorAlgebra ℝ V}
    (htauHat : InWedgeTwoLines LhatPos LhatNeg tauHatx)
    (hcompat : B.lorentzBoost LNeg LhatNeg (1 - t / μ) ∘ₗ B.unipotentGauge τx t =
      B.unipotentGauge tauHatx t ∘ₗ B.lorentzBoost LPos LhatPos (1 - t / μ))
    {vhatPos : V} (hvhatPos : vhatPos ∈ LhatPos.submodule) (hvhatPos0 : vhatPos ≠ 0) :
    τx ≠ 0 := by
  intro hτ0
  subst hτ0
  have hsq0 : B.wedgeSkewEndo (0 : ExteriorAlgebra ℝ V) ∘ₗ B.wedgeSkewEndo 0 = 0 := by simp
  have hmem := (intertwine_implies_lift_mem hB hnull_n hnull_hp hnull_hn hno_p hno_n_hn hortho_hat
    hμ ht0 htμ hsq0 htauHat hcompat hvhatPos hvhatPos0).2
  simp only [LinearMap.BilinForm.unipotentGauge_apply, map_zero, LinearMap.zero_apply, smul_zero,
    add_zero] at hmem
  exact hne_hat (proj_eq_of_smul hvhatPos hvhatPos0 hmem hvhatPos0 one_ne_zero rfl)

private theorem permiso_uniqueness_pointwise {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {LPos LNeg LhatPos LhatNeg LhatNeg' : Projectivization ℝ V}
    (hnull_n : B.IsNullLine LNeg) (hnull_hp : B.IsNullLine LhatPos)
    (hnull_hn' : B.IsNullLine LhatNeg') (hno_p : B.NotOrthoLines LPos LhatPos)
    (hno_n_hn' : B.NotOrthoLines LNeg LhatNeg') (hortho_hat' : B LhatPos.rep LhatNeg'.rep = 0)
    {μ t : ℝ} (hμ : μ ≠ 0) (ht0 : t ≠ 0) (htμ : t ≠ μ)
    {τx tauHatx' : ExteriorAlgebra ℝ V}
    (hsq_τ : B.wedgeSkewEndo τx ∘ₗ B.wedgeSkewEndo τx = 0)
    (htauHat' : InWedgeTwoLines LhatPos LhatNeg' tauHatx')
    (hcompat' : B.lorentzBoost LNeg LhatNeg' (1 - t / μ) ∘ₗ B.unipotentGauge τx t =
      B.unipotentGauge tauHatx' t ∘ₗ B.lorentzBoost LPos LhatPos (1 - t / μ))
    {vhatPos : V} (hvhatPos : vhatPos ∈ LhatPos.submodule) (hvhatPos0 : vhatPos ≠ 0)
    (hmem_hn : B.unipotentGauge τx μ vhatPos ∈ LhatNeg.submodule) :
    LhatNeg' = LhatNeg := by
  have hmem' := (intertwine_implies_lift_mem hB hnull_n hnull_hp hnull_hn' hno_p hno_n_hn'
    hortho_hat' hμ ht0 htμ hsq_τ htauHat' hcompat' hvhatPos hvhatPos0).2
  have hne0 : B.unipotentGauge τx μ vhatPos ≠ 0 := fun h0 ↦ hvhatPos0 <| by
    have hid := LinearMap.congr_fun (B.unipotentGauge_comp hsq_τ (-μ) μ) vhatPos
    simp only [LinearMap.comp_apply, neg_add_cancel, B.unipotentGauge_zero, LinearMap.id_apply,
      h0, map_zero] at hid
    exact hid.symm
  exact proj_eq_of_smul hmem' hne0 hmem_hn hne0 one_ne_zero rfl

end PointwisePermutability

section PermutabilityTheorem

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [IsManifold I 2 M] in
private theorem boost_inv_mdiff {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {L₁ L₂ : M → Projectivization ℝ V} (hL₁ : ∀ x, B.IsNullLine (L₁ x))
    (hL₂ : ∀ x, B.IsNullLine (L₂ x)) (hno : ∀ x, B.NotOrthoLines (L₁ x) (L₂ x))
    {v₁ v₂ : M → V} (hv₁m : ∀ x, v₁ x ∈ (L₁ x).submodule) (hv₁0 : ∀ x, v₁ x ≠ 0)
    (hv₁d : MDifferentiable I 𝓘(ℝ, V) v₁) (hv₂m : ∀ x, v₂ x ∈ (L₂ x).submodule)
    (hv₂0 : ∀ x, v₂ x ≠ 0) (hv₂d : MDifferentiable I 𝓘(ℝ, V) v₂) {lam : ℝ} (hlam : lam ≠ 0)
    {s : M → V} (hs : MDifferentiable I 𝓘(ℝ, V) s) : MDifferentiable I 𝓘(ℝ, V)
      (fun y ↦ (lorentzBoostEquiv B hB (hL₁ y) (hL₂ y) (hno y) lam hlam).symm (s y)) := by
  let Bc := bilinToCont B
  have hdn (y : M) : Bc (v₁ y) (v₂ y) ≠ 0 := by
    simpa [Bc, bilinToCont_apply] using notOrtho_ne_zero (hno y) (hv₁m y) (hv₁0 y) (hv₂m y) (hv₂0 y)
  have hfn : (fun y ↦ (lorentzBoostEquiv B hB (hL₁ y) (hL₂ y) (hno y) lam hlam).symm (s y)) =
      fun y ↦ s y + ((lam⁻¹⁻¹ - 1) * (Bc (s y) (v₂ y) / Bc (v₁ y) (v₂ y))) • v₁ y +
        ((lam⁻¹ - 1) * (Bc (s y) (v₁ y) / Bc (v₁ y) (v₂ y))) • v₂ y := funext fun y ↦ by
    simp only [lorentzBoostEquiv_symm_apply, Bc, bilinToCont_apply]
    exact B.lorentzBoost_apply_of_reps (hv₁m y) (hv₁0 y) (hv₂m y) (hv₂0 y) lam⁻¹ (s y)
  rw [hfn]; exact fun y ↦ ((hs y).add ((((mdifferentiable_bilin_apply Bc hs hv₂d y).div
    (mdifferentiable_bilin_apply Bc hv₁d hv₂d y) (hdn y)).const_smul (lam⁻¹⁻¹ - 1)).smul
      (hv₁d y))).add ((((mdifferentiable_bilin_apply Bc hs hv₁d y).div
        (mdifferentiable_bilin_apply Bc hv₁d hv₂d y) (hdn y)).const_smul (lam⁻¹ - 1)).smul (hv₂d y))

omit [IsManifold I 2 M] in
private theorem boost_inv_const_deriv {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {L₁ L₂ : M → Projectivization ℝ V} (hL₁ : ∀ x, B.IsNullLine (L₁ x))
    (hL₂ : ∀ x, B.IsNullLine (L₂ x)) (hno : ∀ x, B.NotOrthoLines (L₁ x) (L₂ x))
    {v₁ v₂ : M → V} (hv₁m : ∀ x, v₁ x ∈ (L₁ x).submodule) (hv₁0 : ∀ x, v₁ x ≠ 0)
    (hv₁d : MDifferentiable I 𝓘(ℝ, V) v₁) (hv₂m : ∀ x, v₂ x ∈ (L₂ x).submodule)
    (hv₂0 : ∀ x, v₂ x ≠ 0) (hv₂d : MDifferentiable I 𝓘(ℝ, V) v₂) {lam : ℝ} (hlam : lam ≠ 0)
    (x : M) (v : TangentSpace I x) {y₀ : V} (hy₁ : B y₀ (v₁ x) = 0) (hy₂ : B y₀ (v₂ x) = 0) :
    (lorentzBoostEquiv B hB (hL₁ x) (hL₂ x) (hno x) lam hlam).symm y₀ = y₀ ∧ ∃ r₁ r₂ : ℝ,
      mvfderiv I (fun z ↦ (lorentzBoostEquiv B hB (hL₁ z) (hL₂ z) (hno z) lam hlam).symm y₀)
        x v = r₁ • v₁ x + r₂ • v₂ x := by
  let Bc := bilinToCont B
  let f₁ z := (lam⁻¹⁻¹ - 1) * (Bc y₀ (v₂ z) / Bc (v₁ z) (v₂ z))
  let f₂ z := (lam⁻¹ - 1) * (Bc y₀ (v₁ z) / Bc (v₁ z) (v₂ z))
  have hdn (z : M) : Bc (v₁ z) (v₂ z) ≠ 0 := by
    simpa [Bc, bilinToCont_apply] using notOrtho_ne_zero (hno z) (hv₁m z) (hv₁0 z) (hv₂m z) (hv₂0 z)
  have hfn : (fun z ↦ (lorentzBoostEquiv B hB (hL₁ z) (hL₂ z) (hno z) lam hlam).symm y₀) =
      ((fun _ ↦ y₀) + f₁ • v₁) + f₂ • v₂ := funext fun z ↦ by
    simp only [Pi.add_apply, f₁, f₂, lorentzBoostEquiv_symm_apply, Bc, bilinToCont_apply]
    exact B.lorentzBoost_apply_of_reps (hv₁m z) (hv₁0 z) (hv₂m z) (hv₂0 z) lam⁻¹ y₀
  have hf₁ : MDifferentiable I 𝓘(ℝ, ℝ) f₁ := fun z ↦ ((mdifferentiable_bilin_apply Bc
    (mdifferentiable_const (c := y₀)) hv₂d z).div (mdifferentiable_bilin_apply Bc hv₁d hv₂d z)
      (hdn z)).const_smul _
  have hf₂ : MDifferentiable I 𝓘(ℝ, ℝ) f₂ := fun z ↦ ((mdifferentiable_bilin_apply Bc
    (mdifferentiable_const (c := y₀)) hv₁d z).div (mdifferentiable_bilin_apply Bc hv₁d hv₂d z)
      (hdn z)).const_smul _
  have hf₁0 : f₁ x = 0 := by simp [f₁, Bc, bilinToCont_apply, hy₂]
  have hf₂0 : f₂ x = 0 := by simp [f₂, Bc, bilinToCont_apply, hy₁]
  refine ⟨by rw [congrFun hfn x]; simp [hf₁0, hf₂0], mvfderiv I f₁ x v, mvfderiv I f₂ x v, ?_⟩
  rw [hfn, mvfderiv_add ((mdifferentiable_const x).add ((hf₁ x).smul (hv₁d x)))
      ((hf₂ x).smul (hv₂d x)), mvfderiv_add (mdifferentiable_const x) ((hf₁ x).smul (hv₁d x)),
    mvfderiv_smul (hf₁ x) (hv₁d x), mvfderiv_smul (hf₂ x) (hv₂d x), mvfderiv_const, hf₁0, hf₂0]
  simp [ContinuousLinearMap.smulRight_apply]

omit [FiniteDimensional ℝ V] in
private theorem eta_perp_span_lift {B : LinearMap.BilinForm ℝ V} (S : SmoothIsothermicSurface B I M)
    (x : M) (v : TangentSpace I x) {y₀ : V} (hy₀ : B y₀ (S.lift x) = 0) :
    ∃ a₃ : ℝ, S.eta.1 x ![v] y₀ = a₃ • S.lift x := by
  rw [S.eta_eq_wedgeSkewEndo x v y₀]
  have hspan_ind : ∀ ξ : ExteriorAlgebra ℝ V, InWedgePerp B (S.f x) ξ →
      ∃ a₃ : ℝ, B.wedgeSkewEndo ξ y₀ = a₃ • S.lift x := fun ξ hξ ↦ by
    induction hξ using Submodule.span_induction with
    | mem _ hζ =>
      rcases hζ with ⟨p, hp, q, _, rfl⟩
      rcases mem_span_of_mem (S.lift_mem x) (S.lift_ne_zero x) hp with ⟨d, hd⟩
      exact ⟨-(d * B y₀ q), by rw [← hd]; simp [B.wedgeSkewEndo_ι_mul_ι, hy₀, smul_smul]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨c₁, hc₁⟩; rcases ih2 with ⟨c₂, hc₂⟩; exact ⟨c₁ +
        c₂, by simp [hc₁, hc₂, add_smul]⟩
    | smul r _ _ ih => rcases ih with ⟨c₁, hc₁⟩; exact ⟨r * c₁, by simp [hc₁, mul_smul]⟩
  exact hspan_ind _ (S.etaWedge_mem x v)

private theorem permiso_build_hatNeg {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {SPlus SHatPlus SNeg : SmoothIsothermicSurface B I M} {μ : ℝ}
    (hDarboux : IsDarbouxPair hB SPlus SHatPlus μ) {fHatNeg : M → Projectivization ℝ V}
    (hnhn : ∀ x, B.IsNullLine (fHatNeg x)) {vHatNeg : M → V}
    (hvhm : ∀ x, vHatNeg x ∈ (fHatNeg x).submodule) (hvh0 : ∀ x, vHatNeg x ≠ 0)
    (hvh_sm : ContMDiff I 𝓘(ℝ, V) ∞ vHatNeg) (hvhp : ∀ x (v : TangentSpace I x),
      ∃ r : ℝ, assocConn SNeg.eta μ vHatNeg x v = r • vHatNeg x)
    (hne : ∀ x, SHatPlus.f x ≠ fHatNeg x) (hor : ∀ x, B (SHatPlus.f x).rep (fHatNeg x).rep = 0)
    (hno_nhn : ∀ x, B.NotOrthoLines (SNeg.f x) (fHatNeg x)) {τ tauHat : M → ExteriorAlgebra ℝ V}
    (hsq_τ : ∀ x, B.wedgeSkewEndo (τ x) ∘ₗ B.wedgeSkewEndo (τ x) = 0)
    (hgt : ∀ t s, MDifferentiable I 𝓘(ℝ, V) s → gaugeAct (fun x ↦ unipotentGaugeEquiv B
      (hsq_τ x) t) (assocConn SPlus.eta t) s = assocConn SNeg.eta t s)
    (hin_two : ∀ x, InWedgeTwoLines (SHatPlus.f x) (fHatNeg x) (tauHat x))
    (hsq_th : ∀ x, B.wedgeSkewEndo (tauHat x) ∘ₗ B.wedgeSkewEndo (tauHat x) = 0)
    (tauHatForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hthf : ∀ x y, tauHatForm.1 x ![] y = B.wedgeSkewEndo (tauHat x) y)
    (hgh : ∀ t s, MDifferentiable I 𝓘(ℝ, V) s → gaugeAct (fun x ↦ unipotentGaugeEquiv B
      (hsq_th x) t) (assocConn SHatPlus.eta t) s =
        assocConn (SHatPlus.eta - mextDerivₗ I 0 tauHatForm) t s)
    (hcompat : ∀ x t, t ≠ μ → B.lorentzBoost (SNeg.f x) (fHatNeg x) (1 - t / μ) ∘ₗ
      B.unipotentGauge (τ x) t = B.unipotentGauge (tauHat x) t ∘ₗ B.lorentzBoost (SPlus.f x)
        (SHatPlus.f x) (1 - t / μ))
    (heta_pt_ne0 : ∀ x : M, (SHatPlus.eta - mextDerivₗ I 0 tauHatForm).1 x ≠ 0) :
    ∃ SHatNeg : SmoothIsothermicSurface B I M, SHatNeg.f = fHatNeg ∧ SHatNeg.lift = vHatNeg ∧
      SHatNeg.eta = SHatPlus.eta - mextDerivₗ I 0 tauHatForm ∧
      IsDarbouxPair hB SNeg SHatNeg μ ∧
      IsIsotropicDarbouxWith hB SHatPlus SHatNeg tauHat tauHatForm ∧
      IsIsotropicDarbouxPair hB SHatPlus SHatNeg := by
  have hvhd := hvh_sm.mdifferentiable (by simp)
  set ηHN : SmoothForm I M (V →L[ℝ] V) 1 := SHatPlus.eta - mextDerivₗ I 0 tauHatForm
  have hchain {t : ℝ} (ht : t ≠ μ) {s : M → V} (hs : MDifferentiable I 𝓘(ℝ, V) s) :
      let hlam : 1 - t / μ ≠ 0 := sub_ne_zero.mpr (fun heq ↦
        ht ((div_eq_one_iff_eq hDarboux.μ_ne_zero).mp heq.symm))
      gaugeAct (fun x ↦ lorentzBoostEquiv B hB (SNeg.null_line x) (hnhn x) (hno_nhn x)
        (1 - t / μ) hlam) (assocConn SNeg.eta t) s = assocConn ηHN t s := by
    intro hlam
    let H₂' : M → (V ≃ₗ[ℝ] V) := fun x ↦
      lorentzBoostEquiv B hB (SNeg.null_line x) (hnhn x) (hno_nhn x) (1 - t / μ) hlam
    let G₁ : M → (V ≃ₗ[ℝ] V) := fun x ↦ lorentzBoostEquiv B hB (SPlus.null_line x)
      (SHatPlus.null_line x) (hDarboux.not_ortho x) (1 - t / μ) hlam
    let G₂ : M → (V ≃ₗ[ℝ] V) := fun x ↦ unipotentGaugeEquiv B (hsq_th x) t
    let H₁ : M → (V ≃ₗ[ℝ] V) := fun x ↦ unipotentGaugeEquiv B (hsq_τ x) t
    have htrans : (fun x ↦ (H₁ x).trans (H₂' x)) = fun x ↦ (G₁ x).trans (G₂ x) := by
      funext x; ext y; simpa only [LinearEquiv.trans_apply, H₁, H₂', G₁, G₂,
        lorentzBoostEquiv_apply, unipotentGaugeEquiv_apply, ← LinearMap.comp_apply] using
        LinearMap.congr_fun (hcompat x t ht) y
    have hH₂d := boost_inv_mdiff hB SNeg.null_line hnhn hno_nhn SNeg.lift_mem SNeg.lift_ne_zero
      SNeg.lift_mdifferentiable hvhm hvh0 hvhd hlam hs
    have hG₂d : MDifferentiable I 𝓘(ℝ, V) (fun y ↦ (G₂ y).symm (s y)) := by
      rw [show (fun y ↦ (G₂ y).symm (s y)) = fun y ↦ s y - t • (tauHatForm.1 y ![] (s y)) from
        funext fun y ↦ by simp [G₂, unipotentGaugeEquiv_symm_apply, B.unipotentGauge_apply, hthf,
          neg_smul, sub_eq_add_neg]]
      exact fun y ↦ (hs y).sub ((mdifferentiable_bilin_apply (ContinuousLinearMap.apply ℝ V) hs
        (smoothFormZero_mdifferentiable tauHatForm) y).const_smul t)
    have hs1 : gaugeAct H₂' (gaugeAct H₁ (assocConn SPlus.eta t)) s =
        gaugeAct H₂' (assocConn SNeg.eta t) s := by
      funext x v; change H₂' x (gaugeAct H₁ (assocConn SPlus.eta t) (fun y ↦ (H₂' y).symm (s y))
        x v) = _; rw [hgt t _ hH₂d]; rfl
    have hs2 : gaugeAct G₂ (gaugeAct G₁ (assocConn SPlus.eta t)) s =
        gaugeAct G₂ (assocConn SHatPlus.eta t) s := by
      funext x v; change G₂ x (gaugeAct G₁ (assocConn SPlus.eta t) (fun y ↦ (G₂ y).symm (s y))
        x v) = _; rw [hDarboux.gauge_compat t ht _ hG₂d]; rfl
    have hc := congrFun (gaugeAct_comp H₁ H₂' (assocConn SPlus.eta t)) s
    rwa [htrans, ← gaugeAct_comp G₁ G₂ (assocConn SPlus.eta t), hs1, hs2, hgh t s hs] at hc
  have hη_sk (x : M) (v : TangentSpace I x) (y z : V) :
      B (ηHN.1 x ![v] y) z + B y (ηHN.1 x ![v] z) = 0 := by
    have hsp := SHatPlus.eta_skew hB x v y z
    have hdt := mextDeriv_zero_skew_of_pt B tauHatForm (fun w y' z' ↦ by
      rw [hthf, hthf]; exact B.wedgeSkewEndo_skew hB (tauHat w) y' z') x v y z
    simp only [ηHN, AddSubgroupClass.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.coe_sub,
      sub_apply, map_sub, LinearMap.sub_apply]; linarith
  have ht_ne : -μ ≠ μ := fun h ↦ hDarboux.μ_ne_zero (by linarith)
  have hlam2 : 1 - (-μ) / μ ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ ht_ne ((div_eq_one_iff_eq hDarboux.μ_ne_zero).mp heq.symm))
  have h2eq : 1 - (-μ) / μ = 2 := by field_simp [hDarboux.μ_ne_zero]; ring
  let H₂ : M → (V ≃ₗ[ℝ] V) := fun y ↦
    lorentzBoostEquiv B hB (SNeg.null_line y) (hnhn y) (hno_nhn y) (1 - (-μ) / μ) hlam2
  have hη_ann (x : M) (v : TangentSpace I x) : ηHN.1 x ![v] (vHatNeg x) = 0 := by
    have hch := congrFun (congrFun (hchain ht_ne hvhd) x) v
    have hinv_fn : (fun y ↦ (H₂ y).symm (vHatNeg y)) = fun y ↦ (2 : ℝ)⁻¹ • vHatNeg y :=
      funext fun y ↦ by simp only [H₂, lorentzBoostEquiv_symm_apply, h2eq]
                        exact B.lorentzBoost_apply_right hB (hnhn y) (hno_nhn y) (hvhm y) 2⁻¹
    have hH2_r : H₂ x (vHatNeg x) = (2 : ℝ) • vHatNeg x := by
      rw [lorentzBoostEquiv_apply, h2eq]
      exact B.lorentzBoost_apply_right hB (hnhn x) (hno_nhn x) (hvhm x) 2
    have hH2_e : H₂ x (SNeg.eta.1 x ![v] (vHatNeg x)) = SNeg.eta.1 x ![v] (vHatNeg x) := by
      rw [lorentzBoostEquiv_apply]
      refine B.lorentzBoost_apply_perp (fun _ hu ↦ ?_) (fun _ hu' ↦ ?_) _
      · rcases mem_span_of_mem (SNeg.lift_mem x) (SNeg.lift_ne_zero x) hu with ⟨_, rfl⟩
        have hann := (SNeg.eta_eq_wedgeSkewEndo x v (SNeg.lift x)).trans
          (eta_apply_lift_eq_zero (SNeg.null_line x) (SNeg.lift_mem x) (SNeg.etaWedge_mem x v))
        have hsk := SNeg.eta_skew hB x v (vHatNeg x) (SNeg.lift x)
        rw [hann, map_zero, add_zero] at hsk; simp [hsk]
      · rcases mem_span_of_mem (hvhm x) (hvh0 x) hu' with ⟨_, rfl⟩
        have hsk := SNeg.eta_skew hB x v (vHatNeg x) (vHatNeg x); rw [hB.eq (vHatNeg x)] at hsk
        simp [show B (SNeg.eta.1 x ![v] (vHatNeg x)) (vHatNeg x) = 0 by linarith]
    rcases hvhp x v with ⟨r, hr⟩
    have hmv := eq_sub_of_add_eq hr
    simp only [gaugeAct_apply, assocConn_apply] at hch
    rw [hinv_fn, mvfderiv_const_smul (hvhd x) (2 : ℝ)⁻¹, congrFun hinv_fn x] at hch
    simp only [smul_apply] at hch
    change H₂ x ((2 : ℝ)⁻¹ • mvfderiv I vHatNeg x v + (-μ) • SNeg.eta.1 x ![v]
        ((2 : ℝ)⁻¹ • vHatNeg x)) = mvfderiv I vHatNeg x v + (-μ) • ηHN.1 x ![v] (vHatNeg x) at hch
    have hinner : (2 : ℝ)⁻¹ • (r • vHatNeg x - μ • SNeg.eta.1 x ![v] (vHatNeg x)) + (-μ) •
        SNeg.eta.1 x ![v] ((2 : ℝ)⁻¹ • vHatNeg x) = ((2 : ℝ)⁻¹ * r) • vHatNeg x -
          μ • SNeg.eta.1 x ![v] (vHatNeg x) := by simp only [map_smul]; module
    rw [hmv, hinner, map_sub, map_smul, map_smul, hH2_r, hH2_e, smul_smul,
      show (2 : ℝ)⁻¹ * r * 2 = r by ring, ← hmv] at hch
    have hdiff := congrArg (· - mvfderiv I vHatNeg x v) hch
    simp only [sub_self, add_sub_cancel_left] at hdiff
    exact (smul_eq_zero.mp hdiff.symm).resolve_left (neg_ne_zero.mpr hDarboux.μ_ne_zero)
  have hB_hn_n (x : M) : B (vHatNeg x) (SNeg.lift x) ≠ 0 :=
    notOrtho_ne_zero ((hno_nhn x).symm hB) (hvhm x) (hvh0 x) (SNeg.lift_mem x) (SNeg.lift_ne_zero x)
  have hη_perp (x : M) (v : TangentSpace I x) (y : V) (hyw : B y (vHatNeg x) = 0) :
      ηHN.1 x ![v] y ∈ ℝ ∙ vHatNeg x := by
    set y₀ : V := y - (B y (SNeg.lift x) / B (vHatNeg x) (SNeg.lift x)) • vHatNeg x
    have hy₀_w : B y₀ (vHatNeg x) = 0 := by
      simp [y₀, map_sub, map_smul, hyw, isNullLine_apply (hnhn x) (hvhm x)]
    have hy₀_n : B y₀ (SNeg.lift x) = 0 := by
      simp only [y₀, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp [hB_hn_n x]; ring
    rw [show ηHN.1 x ![v] y = ηHN.1 x ![v] y₀ by
      have : y = y₀ + (B y (SNeg.lift x) / B (vHatNeg x) (SNeg.lift x)) • vHatNeg x := by simp [y₀]
      rw [this, map_add, map_smul, hη_ann x v, smul_zero, add_zero]]
    have hch := congrFun (congrFun (hchain ht_ne (mdifferentiable_const (c := y₀))) x) v
    obtain ⟨hH2_x, r₁, r₂, hderiv_eq⟩ := boost_inv_const_deriv hB SNeg.null_line hnhn hno_nhn
      SNeg.lift_mem SNeg.lift_ne_zero SNeg.lift_mdifferentiable hvhm hvh0 hvhd hlam2 x v hy₀_n hy₀_w
    rcases eta_perp_span_lift SNeg x v hy₀_n with ⟨a₃, hηNeg_eq⟩
    simp only [gaugeAct_apply, assocConn_apply, mvfderiv_const, zero_apply, zero_add] at hch
    rw [hH2_x, hderiv_eq, hηNeg_eq] at hch
    set c₁ : ℝ := (-μ)⁻¹ * ((r₁ + (-μ) * a₃) * (1 - (-μ) / μ)⁻¹)
    set c₂ : ℝ := (-μ)⁻¹ * (r₂ * (1 - (-μ) / μ))
    have hη_span : ηHN.1 x ![v] y₀ = c₁ • SNeg.lift x + c₂ • vHatNeg x := by
      have hH₂_n : H₂ x (SNeg.lift x) = (1 - (-μ) / μ)⁻¹ • SNeg.lift x := by
        rw [lorentzBoostEquiv_apply]; exact B.lorentzBoost_apply_left (SNeg.null_line x)
          (hno_nhn x) (SNeg.lift_mem x) _
      have hH₂_hn : H₂ x (vHatNeg x) = (1 - (-μ) / μ) • vHatNeg x := by
        rw [lorentzBoostEquiv_apply]; exact B.lorentzBoost_apply_right hB (hnhn x) (hno_nhn x)
          (hvhm x) _
      have hvec : (-μ) • ηHN.1 x ![v] y₀ = ((r₁ + (-μ) * a₃) * (1 - (-μ) / μ)⁻¹) • SNeg.lift x +
          (r₂ * (1 - (-μ) / μ)) • vHatNeg x := by
        change H₂ x ((r₁ • SNeg.lift x + r₂ • vHatNeg x) + (-μ) • (a₃ • SNeg.lift x)) =
          (-μ) • ηHN.1 x ![v] y₀ at hch
        rw [← hch]; simp only [map_add, map_smul, smul_smul, hH₂_n, hH₂_hn]; module
      rw [show ηHN.1 x ![v] y₀ = (-μ)⁻¹ • ((-μ) • ηHN.1 x ![v] y₀) by
        rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hDarboux.μ_ne_zero), one_smul], hvec]
      simp only [smul_add, smul_smul, c₁, c₂]
    have hpair_w : B (vHatNeg x) (ηHN.1 x ![v] y₀) = 0 := by
      have h := hη_sk x v (vHatNeg x) y₀; rwa [hη_ann x v, map_zero, LinearMap.zero_apply,
        zero_add] at h
    rw [hη_span, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      isNullLine_apply (hnhn x) (hvhm x), mul_zero, add_zero] at hpair_w
    rw [hη_span, (mul_eq_zero.mp hpair_w).resolve_right (hB_hn_n x), zero_smul, zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩
  have hlift_biv (x : M) (v : TangentSpace I x) := exists_inWedgePerp_of_skew_maps_perp_to_line hB
    (hvhm x) (hB_hn_n x) (ηHN.1 x ![v]).toLinearMap (hη_sk x v) (hη_ann x v) (hη_perp x v)
  have heta_ne0 : ηHN ≠ 0 := by
    intro h0
    apply SHatPlus.eta_ne_zero
    apply Subtype.ext
    funext x
    exact False.elim (heta_pt_ne0 x (by rw [h0]; rfl))
  let SHatNeg : SmoothIsothermicSurface B I M :=
    { f := fHatNeg, null_line := hnhn, lift := vHatNeg, lift_mem := hvhm, lift_ne_zero := hvh0
      lift_smooth := hvh_sm, etaWedge := fun x ↦
        { toFun := fun v ↦ ExteriorAlgebra.ι ℝ (vHatNeg x) * ExteriorAlgebra.ι ℝ
            ((B (vHatNeg x) (SNeg.lift x))⁻¹ • ηHN.1 x ![v] (SNeg.lift x))
          map_add' := fun _ _ ↦ by simp [cam1_add (ηHN.1 x), smul_add, map_add, mul_add]
          map_smul' := fun r _ ↦ by
            simp [cam1_smul (ηHN.1 x), smul_comm r, map_smul, Algebra.mul_smul_comm] }
      etaWedge_mem := fun x v ↦ (hlift_biv x v).1, eta := ηHN
      eta_eq_wedgeSkewEndo := fun x v y ↦ LinearMap.congr_fun (hlift_biv x v).2.symm y
      eta_ne_zero := heta_ne0, eta_pt_ne_zero := heta_pt_ne0
      eta_closed := SHatPlus.eta_closed.sub (by
        rw [SmoothForm.isClosed_def, mextDerivₗ_apply]; exact SmoothForm.mextDeriv_mextDeriv _) }
  have hIsoWith : IsIsotropicDarbouxWith hB SHatPlus SHatNeg tauHat tauHatForm :=
    ⟨hne, hor, hin_two, hthf,
      fun x v y ↦ by simp [SHatNeg, ηHN, AddSubgroupClass.coe_sub, mextDerivₗ_apply], hgh⟩
  refine ⟨SHatNeg, rfl, rfl, rfl, ⟨hDarboux.μ_ne_zero, hno_nhn, fun x v ↦ ?_, fun t ht s hs ↦
    hchain ht hs⟩, hIsoWith, hIsoWith.toIsIsotropicDarbouxPair⟩
  rcases hvhp x v with ⟨r, hr⟩
  change assocConn SNeg.eta μ vHatNeg x v ∈ (fHatNeg x).submodule; rw [hr]
  exact (fHatNeg x).submodule.smul_mem r (hvhm x)

private theorem permiso_vHatNeg_contact_ortho {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {SPlus SHatPlus SNeg : SmoothIsothermicSurface B I M} {μ : ℝ}
    {τ : M → ExteriorAlgebra ℝ V}
    (τForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hIso : IsIsotropicDarbouxWith hB SPlus SNeg τ τForm) (hτ_ne : ∀ x, τ x ≠ 0)
    {vHatNeg : M → V}
    (hvHatNeg_def : vHatNeg = fun x ↦ B.unipotentGauge (τ x) μ (SHatPlus.lift x))
    (hortho_pt : ∀ x, B (SHatPlus.lift x) (vHatNeg x) = 0)
    (hvhp : ∀ x (v : TangentSpace I x), ∃ r : ℝ, assocConn SNeg.eta μ vHatNeg x v = r • vHatNeg x)
    (x : M) (v : TangentSpace I x) :
    B (mvfderiv I vHatNeg x v) (SHatPlus.lift x) = 0 := by
  have hsq_τ y := inWedgeTwoLines_sq_zero hB (SPlus.null_line y) (SNeg.null_line y)
    (hIso.ortho_congruence y) (hIso.tau_mem y)
  obtain ⟨hSNeg_eta, hτ_dτ⟩ := IsIsotropicDarbouxPair.gauge_implies_eta_sub_and_legendre hB SPlus
    SNeg τ τForm hIso.tauForm_eq
    (fun y ↦ inWedgePerp_of_inWedgeTwoLines (hIso.ortho_congruence y) (hIso.tau_mem y))
    hsq_τ hIso.gauge_compat
  obtain ⟨aₚ, _, haₚ⟩ := rep_eq_smul_of_mem (SPlus.lift_mem x) (SPlus.lift_ne_zero x)
  obtain ⟨aₙ, _, haₙ⟩ := rep_eq_smul_of_mem (SNeg.lift_mem x) (SNeg.lift_ne_zero x)
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hIso.tau_mem x)
  set c : ℝ := c₀ * (aₚ * aₙ)
  have hτ_eq : τ x = c • (ExteriorAlgebra.ι ℝ (SPlus.lift x) * ExteriorAlgebra.ι ℝ
      (SNeg.lift x)) := by
    rw [← hc₀, haₚ, haₙ]; simp only [c, map_smul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]; congr 1; ring
  have hc : c ≠ 0 := fun h0 ↦ hτ_ne x (by simp [hτ_eq, h0])
  have hker_p : B ((mextDerivₗ I 0 τForm).1 x ![v] (SHatPlus.lift x)) (SPlus.lift x) = 0 := by
    have hz := hτ_dτ x v (SHatPlus.lift x)
    rw [hIso.tauForm_eq, hτ_eq, map_smul, LinearMap.smul_apply, B.wedgeSkewEndo_ι_mul_ι] at hz
    by_contra hne; exact hIso.ne_congruence x (proj_eq_of_smul (SNeg.lift_mem x)
      (SNeg.lift_ne_zero x) (SPlus.lift_mem x) (SPlus.lift_ne_zero x) hne
      (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hc))).symm
  have hdτ_p_hp : B ((mextDerivₗ I 0 τForm).1 x ![v] (SPlus.lift x)) (SHatPlus.lift x) = 0 := by
    have hsk := mextDeriv_zero_skew_of_pt B τForm (fun w u₁ u₂ ↦ by
      rw [hIso.tauForm_eq, hIso.tauForm_eq]; exact B.wedgeSkewEndo_skew hB (τ w) u₁ u₂) x v
      (SPlus.lift x) (SHatPlus.lift x)
    rwa [hB.eq (SPlus.lift x), hker_p, add_zero] at hsk
  set ux := B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ (SPlus.lift x) *
    ExteriorAlgebra.ι ℝ (SNeg.lift x)) (SHatPlus.lift x)
  have hvHatNeg_exp : vHatNeg x = SHatPlus.lift x + (μ * c) • ux := by
    rw [hvHatNeg_def]; simp only [ux, B.unipotentGauge_apply, hτ_eq, map_smul,
      LinearMap.smul_apply, smul_smul, mul_comm μ c]
  have hB_SNeg_hn_hp : B (SNeg.eta.1 x ![v] (vHatNeg x)) (SHatPlus.lift x) = 0 := by
    have hSp := (SPlus.eta_eq_wedgeSkewEndo x v (SPlus.lift x)).trans
      (eta_apply_lift_eq_zero (SPlus.null_line x) (SPlus.lift_mem x) (SPlus.etaWedge_mem x v))
    have hNn := (SNeg.eta_eq_wedgeSkewEndo x v (SNeg.lift x)).trans
      (eta_apply_lift_eq_zero (SNeg.null_line x) (SNeg.lift_mem x) (SNeg.etaWedge_mem x v))
    have h1 : B (SNeg.eta.1 x ![v] (SPlus.lift x)) (SHatPlus.lift x) = 0 := by
      rw [hSNeg_eta x v (SPlus.lift x), hSp, zero_sub, map_neg, LinearMap.neg_apply, hdτ_p_hp,
        neg_zero]
    have h2 : B (SNeg.eta.1 x ![v] (SHatPlus.lift x)) (SHatPlus.lift x) = 0 := by
      linarith [SNeg.eta_skew hB x v (SHatPlus.lift x) (SHatPlus.lift x),
        hB.eq (SHatPlus.lift x) (SNeg.eta.1 x ![v] (SHatPlus.lift x))]
    rw [hvHatNeg_exp]; simp only [ux, B.wedgeSkewEndo_ι_mul_ι, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hNn, h1, h2,
      map_zero, LinearMap.zero_apply, mul_zero, sub_zero, add_zero]
  rcases hvhp x v with ⟨r, hr⟩; rw [assocConn_apply] at hr
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB_SNeg_hn_hp, mul_zero, add_zero, hB.eq (vHatNeg x) (SHatPlus.lift x), hortho_pt x] using
    congrArg (fun z ↦ B z (SHatPlus.lift x)) hr

private theorem permiso_tauHat_legendre {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {SPlus SHatPlus SNeg : SmoothIsothermicSurface B I M} {μ : ℝ}
    (hDarboux : IsDarbouxPair hB SPlus SHatPlus μ) {τ : M → ExteriorAlgebra ℝ V}
    (τForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hIso : IsIsotropicDarbouxWith hB SPlus SNeg τ τForm)
    (hno_neg : ∀ x, B.NotOrthoLines (SNeg.f x) (SHatPlus.f x))
    (hτ_ne : ∀ x, τ x ≠ 0) {vHatNeg : M → V}
    (hvHatNeg_def : vHatNeg = fun x ↦ B.unipotentGauge (τ x) μ (SHatPlus.lift x))
    (hvhd : MDifferentiable I 𝓘(ℝ, V) vHatNeg) (hortho_pt : ∀ x, B (SHatPlus.lift x)
      (vHatNeg x) = 0) (hvhp : ∀ x (v : TangentSpace I x), ∃ r : ℝ,
      assocConn SNeg.eta μ vHatNeg x v = r • vHatNeg x) (tauHatForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hthf : ∀ x y, tauHatForm.1 x ![] y = B.wedgeSkewEndo ((μ * B (SHatPlus.lift x) (SPlus.lift x)
      * B (SHatPlus.lift x) (SNeg.lift x))⁻¹ • (ExteriorAlgebra.ι ℝ (SHatPlus.lift x) *
        ExteriorAlgebra.ι ℝ (B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ (SPlus.lift x) *
          ExteriorAlgebra.ι ℝ (SNeg.lift x)) (SHatPlus.lift x)))) y) :
    ∀ x (v : TangentSpace I x) (y : V),
      tauHatForm.1 x ![] ((mextDerivₗ I 0 tauHatForm).1 x ![v] y) = 0 := by
  let Bc := bilinToCont B
  let u w := Bc (SHatPlus.lift w) (SPlus.lift w) • SNeg.lift w -
    Bc (SHatPlus.lift w) (SNeg.lift w) • SPlus.lift w
  have hu_eq w : u w = B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ (SPlus.lift w) *
      ExteriorAlgebra.ι ℝ (SNeg.lift w)) (SHatPlus.lift w) := by
    simp [u, Bc, bilinToCont_apply, B.wedgeSkewEndo_ι_mul_ι]
  have hu_diff : MDifferentiable I 𝓘(ℝ, V) u := fun w ↦
    ((mdifferentiable_bilin_apply Bc SHatPlus.lift_mdifferentiable SPlus.lift_mdifferentiable
      w).smul (SNeg.lift_mdifferentiable w)).sub ((mdifferentiable_bilin_apply Bc
      SHatPlus.lift_mdifferentiable SNeg.lift_mdifferentiable w).smul
      (SPlus.lift_mdifferentiable w))
  have hB_uu w : B (u w) (u w) = 0 := by
    have hpn := ortho_of_ortho_reps (hIso.ortho_congruence w) (SPlus.lift_mem w) (SNeg.lift_mem w)
    simp only [u, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      isNullLine_apply (SPlus.null_line w) (SPlus.lift_mem w), isNullLine_apply (SNeg.null_line w)
        (SNeg.lift_mem w), hpn, hB.eq (SNeg.lift w) (SPlus.lift w)]; ring
  have hB_u_hp w : B (u w) (SHatPlus.lift w) = 0 := by
    simp only [u, Bc, bilinToCont_apply, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hB.eq (SNeg.lift w), hB.eq (SPlus.lift w)]; ring
  set α : M → ℝ := fun w ↦
    (μ * Bc (SHatPlus.lift w) (SPlus.lift w) * Bc (SHatPlus.lift w) (SNeg.lift w))⁻¹
  have hα_diff : MDifferentiable I 𝓘(ℝ, ℝ) α := fun w ↦ by
    refine (((mdifferentiable_bilin_apply Bc SHatPlus.lift_mdifferentiable
      SPlus.lift_mdifferentiable w).const_smul μ).mul (mdifferentiable_bilin_apply Bc
        SHatPlus.lift_mdifferentiable SNeg.lift_mdifferentiable w)).inv ?_
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Bc, bilinToCont_apply]
    exact mul_ne_zero (mul_ne_zero hDarboux.μ_ne_zero (notOrtho_ne_zero ((hDarboux.not_ortho
      w).symm hB) (SHatPlus.lift_mem w) (SHatPlus.lift_ne_zero w) (SPlus.lift_mem w)
      (SPlus.lift_ne_zero w))) (notOrtho_ne_zero ((hno_neg w).symm hB) (SHatPlus.lift_mem w)
      (SHatPlus.lift_ne_zero w) (SNeg.lift_mem w) (SNeg.lift_ne_zero w))
  let Φ : M → (V →L[ℝ] V) := fun w ↦ wedgeCLM B (SHatPlus.lift w) (u w)
  have htauHat_fn : (fun w ↦ tauHatForm.1 w ![]) = fun w ↦ α w • Φ w := funext fun w ↦ by
    ext z; rw [hthf, ← hu_eq w]; simp only [smul_apply, Φ, wedgeCLM_apply, α, Bc,
      bilinToCont_apply, map_smul, LinearMap.smul_apply]
  intro x v y
  obtain ⟨aₚ, _, haₚ⟩ := rep_eq_smul_of_mem (SPlus.lift_mem x) (SPlus.lift_ne_zero x)
  obtain ⟨aₙ, _, haₙ⟩ := rep_eq_smul_of_mem (SNeg.lift_mem x) (SNeg.lift_ne_zero x)
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hIso.tau_mem x)
  set c : ℝ := c₀ * (aₚ * aₙ)
  have hτ_eq : τ x = c • (ExteriorAlgebra.ι ℝ (SPlus.lift x) * ExteriorAlgebra.ι ℝ
      (SNeg.lift x)) := by
    rw [← hc₀, haₚ, haₙ]; simp only [c, map_smul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]; congr 1; ring
  have hc : c ≠ 0 := fun h0 ↦ hτ_ne x (by simp [hτ_eq, h0])
  have hvHatNeg_exp : vHatNeg x = SHatPlus.lift x + (μ * c) • u x := by
    rw [hvHatNeg_def, hu_eq]; simp only [B.unipotentGauge_apply, hτ_eq, map_smul,
      LinearMap.smul_apply, smul_smul, mul_comm μ c]
  have hmv_hn_hp : B (mvfderiv I vHatNeg x v) (SHatPlus.lift x) = 0 :=
    permiso_vHatNeg_contact_ortho hB τForm hIso hτ_ne hvHatNeg_def hortho_pt hvhp x v
  have dself {a : M → V} (ha : MDifferentiable I 𝓘(ℝ, V) a) (haa : ∀ w, B (a w) (a w) = 0) :
      B (mvfderiv I a x v) (a x) = 0 := by
    linarith [deriv_bilin_eq_zero B ha ha haa x v, hB.eq (a x) (mvfderiv I a x v)]
  have hmv_hp_hp := dself SHatPlus.lift_mdifferentiable
    (fun w ↦ isNullLine_apply (SHatPlus.null_line w) (SHatPlus.lift_mem w))
  have hmv_hp_u : B (mvfderiv I SHatPlus.lift x v) (u x) = 0 := by
    have h1 := deriv_bilin_eq_zero B SHatPlus.lift_mdifferentiable hvhd hortho_pt x v
    rw [hB.eq (SHatPlus.lift x), hmv_hn_hp, add_zero] at h1
    rw [show u x = (μ * c)⁻¹ • (vHatNeg x - SHatPlus.lift x) from by
      rw [hvHatNeg_exp, add_sub_cancel_left, inv_smul_smul₀ (mul_ne_zero hDarboux.μ_ne_zero hc)],
      B.smul_right, B.sub_right, h1, hmv_hp_hp, sub_zero, mul_zero]
  have hmv_u_hp : B (mvfderiv I u x v) (SHatPlus.lift x) = 0 := by
    have h1 := deriv_bilin_eq_zero B hu_diff SHatPlus.lift_mdifferentiable hB_u_hp x v
    rwa [hB.eq (u x), hmv_hp_u, add_zero] at h1
  have hmv_u_u := dself hu_diff hB_uu
  have hkill z (hz1 : B z (SHatPlus.lift x) = 0) (hz2 : B z (u x) = 0) :
      tauHatForm.1 x ![] z = 0 := by
    rw [congrFun htauHat_fn x]; simp only [smul_apply, Φ, wedgeCLM_apply,
      B.wedgeSkewEndo_ι_mul_ι, hz1, hz2, zero_smul, sub_self, smul_zero]
  have hd_eq : (mextDerivₗ I 0 tauHatForm).1 x ![v] = mvfderiv I α x v • Φ x + α x •
      (wedgeCLM B (mvfderiv I SHatPlus.lift x v) (u x) +
        wedgeCLM B (SHatPlus.lift x) (mvfderiv I u x v)) := by
    rw [← mextDeriv_zero_eval tauHatForm x v, htauHat_fn, show (fun w ↦ α w • Φ w) = α • Φ from
      rfl, mvfderiv_smul (hα_diff x) (mdifferentiable_bilin_apply (wedgeCLM B)
        SHatPlus.lift_mdifferentiable hu_diff x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [mvfderiv_bilin_apply (wedgeCLM B) (SHatPlus.lift_mdifferentiable x) (hu_diff x) v,
      add_comm (α x • _)]
  have hw_kill a b (ha1 : B a (SHatPlus.lift x) = 0) (ha2 : B a (u x) = 0)
      (hb1 : B b (SHatPlus.lift x) = 0) (hb2 : B b (u x) = 0) :
      tauHatForm.1 x ![] (wedgeCLM B a b y) = 0 := by
    rw [wedgeCLM_apply, B.wedgeSkewEndo_ι_mul_ι, map_sub, map_smul, map_smul, hkill b hb1 hb2,
      hkill a ha1 ha2]; simp only [smul_zero, sub_self]
  rw [hd_eq]; simp only [add_apply, smul_apply, map_add, map_smul]
  rw [hw_kill (SHatPlus.lift x) (u x)
    (isNullLine_apply (SHatPlus.null_line x) (SHatPlus.lift_mem x))
      (hB.eq (SHatPlus.lift x) (u x) ▸ hB_u_hp x) (hB_u_hp x) (hB_uu x),
    hw_kill (mvfderiv I SHatPlus.lift x v) (u x) hmv_hp_hp hmv_hp_u (hB_u_hp x) (hB_uu x),
    hw_kill (SHatPlus.lift x) (mvfderiv I u x v) (isNullLine_apply (SHatPlus.null_line x)
      (SHatPlus.lift_mem x)) (hB.eq (SHatPlus.lift x) (u x) ▸ hB_u_hp x) hmv_u_hp hmv_u_u]
  simp only [smul_zero, add_zero]

private theorem permiso_mk_tauHatForm {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (SPlus SHatPlus SNeg : SmoothIsothermicSurface B I M) {μ : ℝ}
    (hDarboux : IsDarbouxPair hB SPlus SHatPlus μ)
    (hno_neg : ∀ x : M, B.NotOrthoLines (SNeg.f x) (SHatPlus.f x)) :
    ∃ tauHatForm : SmoothForm I M (V →L[ℝ] V) 0, ∀ x y, tauHatForm.1 x ![] y = B.wedgeSkewEndo
      ((μ * B (SHatPlus.lift x) (SPlus.lift x) * B (SHatPlus.lift x) (SNeg.lift x))⁻¹ •
        (ExteriorAlgebra.ι ℝ (SHatPlus.lift x) * ExteriorAlgebra.ι ℝ (B.wedgeSkewEndo
          (ExteriorAlgebra.ι ℝ (SPlus.lift x) * ExteriorAlgebra.ι ℝ (SNeg.lift x))
            (SHatPlus.lift x)))) y := by
  let Bc := bilinToCont B
  let den x := μ * Bc (SHatPlus.lift x) (SPlus.lift x) * Bc (SHatPlus.lift x) (SNeg.lift x)
  have hden : ContMDiff I 𝓘(ℝ, ℝ) ∞ den := contMDiff_bilin_apply (ContinuousLinearMap.mul ℝ ℝ)
    (contMDiff_bilin_apply (ContinuousLinearMap.mul ℝ ℝ) contMDiff_const (contMDiff_bilin_apply Bc
      SHatPlus.lift_smooth SPlus.lift_smooth)) (contMDiff_bilin_apply Bc SHatPlus.lift_smooth
        SNeg.lift_smooth)
  have hinv : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (den x)⁻¹) := fun x ↦ (contDiffAt_inv ℝ (by
    simp only [den, Bc, bilinToCont_apply]; exact mul_ne_zero (mul_ne_zero hDarboux.μ_ne_zero
      (notOrtho_ne_zero ((hDarboux.not_ortho x).symm hB) (SHatPlus.lift_mem x)
        (SHatPlus.lift_ne_zero x) (SPlus.lift_mem x) (SPlus.lift_ne_zero x))) (notOrtho_ne_zero
      ((hno_neg x).symm hB) (SHatPlus.lift_mem x) (SHatPlus.lift_ne_zero x) (SNeg.lift_mem x)
      (SNeg.lift_ne_zero x)))).contMDiffAt.comp x (hden x)
  let g z := (den z)⁻¹ • wedgeCLM B (SHatPlus.lift z)
    (wedgeCLM B (SPlus.lift z) (SNeg.lift z) (SHatPlus.lift z))
  have hg : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ g := contMDiff_bilin_apply (ContinuousLinearMap.lsmul ℝ ℝ)
    hinv (contMDiff_bilin_apply (wedgeCLM B) SHatPlus.lift_smooth (contMDiff_bilin_apply
      (ContinuousLinearMap.apply ℝ V) SHatPlus.lift_smooth (contMDiff_bilin_apply (wedgeCLM B)
        SPlus.lift_smooth SNeg.lift_smooth)))
  refine ⟨⟨RoughForm.ofFunction I g, (isSmoothForm_ofFunction_iff.mpr hg).mem_smoothBundleForms⟩,
    fun x y ↦ ?_⟩
  rw [show (RoughForm.ofFunction I g x) ![] = g x from by
    rw [Subsingleton.elim (![] : Fin 0 →
      TangentSpace I x) 0]; exact RoughForm.ofFunction_apply g x 0]
  simp only [g, smul_apply, wedgeCLM_apply, den, Bc, bilinToCont_apply, map_smul,
    LinearMap.smul_apply]

/-- **Theorem 2.3**: Permutability of isotropic Darboux transformations
and Darboux transformations with finite spectral parameter `μ ≠ 0`. Given `SPlus`, a finite
Darboux transform `SHatPlus` with parameter `μ`, and a nontrivial isotropic Darboux transform
`SNeg` (`τ ≠ 0`) non-orthogonal to `SHatPlus`, there uniquely exists a fourth null congruence
`fHatNeg : M → ℙ(ℒ)` with smooth lift `v̂⁻ = U_τ(μ) v̂⁺` and smooth bivector form `tauHatForm`
realizing `Φ_B(τ̂)` satisfying `Γ_{f⁻}^{f̂⁻}(1 - t/μ) ∘ U_τ(t) = U_{τ̂}(t) ∘ Γ_{f⁺}^{f̂⁺}(1 - t/μ)`
for `t ≠ μ`, forming a `μ`-Darboux pair with `SNeg` and an isotropic Darboux pair with
`SHatPlus`. -/
theorem permiso_isotropic_darboux {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (SPlus SHatPlus SNeg : SmoothIsothermicSurface B I M) {μ : ℝ}
    (hDarboux : IsDarbouxPair hB SPlus SHatPlus μ)
    (τ : M → ExteriorAlgebra ℝ V) (τForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hIso : IsIsotropicDarbouxWith hB SPlus SNeg τ τForm)
    (hno_neg : ∀ x : M, B.NotOrthoLines (SNeg.f x) (SHatPlus.f x))
    (hτ_ne : ∀ x : M, τ x ≠ 0) :
    let vHatNeg : M → V := fun x ↦ B.unipotentGauge (τ x) μ (SHatPlus.lift x)
    have hvHatNeg0 : ∀ x : M, vHatNeg x ≠ 0 := fun x ↦ by
      exact (permiso_pointwise_algebra hB (hIso.ne_congruence x) (SPlus.null_line x)
        (SNeg.null_line x) (SHatPlus.null_line x) (SPlus.lift_mem x) (SPlus.lift_ne_zero x)
        (SNeg.lift_mem x) (SNeg.lift_ne_zero x) (SHatPlus.lift_mem x) (SHatPlus.lift_ne_zero x)
        (ortho_of_ortho_reps (hIso.ortho_congruence x) (SPlus.lift_mem x) (SNeg.lift_mem x))
        (hDarboux.not_ortho x) (hno_neg x) hDarboux.μ_ne_zero (hIso.tau_mem x) (hτ_ne x)).1
    let fHatNeg : M → Projectivization ℝ V := fun x ↦
      Projectivization.mk ℝ (vHatNeg x) (hvHatNeg0 x)
    let tauHat : M → ExteriorAlgebra ℝ V := fun x ↦
      (μ * B (SHatPlus.lift x) (SPlus.lift x) * B (SHatPlus.lift x) (SNeg.lift x))⁻¹ •
        (ExteriorAlgebra.ι ℝ (SHatPlus.lift x) * ExteriorAlgebra.ι ℝ (B.wedgeSkewEndo
          (ExteriorAlgebra.ι ℝ (SPlus.lift x) * ExteriorAlgebra.ι ℝ (SNeg.lift x))
            (SHatPlus.lift x)))
    (∀ x : M, B.IsNullLine (fHatNeg x) ∧ SHatPlus.f x ≠ fHatNeg x ∧
      B (SHatPlus.lift x) (vHatNeg x) = 0 ∧
      B.NotOrthoLines (SNeg.f x) (fHatNeg x) ∧ B.NotOrthoLines (SPlus.f x) (fHatNeg x) ∧
      ∀ t : ℝ, t ≠ μ →
        B.lorentzBoost (SNeg.f x) (fHatNeg x) (1 - t / μ) ∘ₗ B.unipotentGauge (τ x) t =
        B.unipotentGauge (tauHat x) t ∘ₗ B.lorentzBoost (SPlus.f x) (SHatPlus.f x) (1 - t / μ)) ∧
    (∃ tauHatForm : SmoothForm I M (V →L[ℝ] V) 0,
      (∀ (x : M) (y : V), tauHatForm.1 x ![] y = B.wedgeSkewEndo (tauHat x) y) ∧
      ((∀ x : M, (SHatPlus.eta - mextDerivₗ I 0 tauHatForm).1 x ≠ 0) →
        ∃ SHatNeg : SmoothIsothermicSurface B I M,
          SHatNeg.f = fHatNeg ∧ SHatNeg.lift = vHatNeg ∧
          SHatNeg.eta = SHatPlus.eta - mextDerivₗ I 0 tauHatForm ∧
          IsDarbouxPair hB SNeg SHatNeg μ ∧
          IsIsotropicDarbouxWith hB SHatPlus SHatNeg tauHat tauHatForm ∧
          IsIsotropicDarbouxPair hB SHatPlus SHatNeg)) ∧
    ∀ fHatNeg' : M → Projectivization ℝ V,
      (∀ x : M, B.IsNullLine (fHatNeg' x) ∧ B.NotOrthoLines (SNeg.f x) (fHatNeg' x) ∧
        B (SHatPlus.f x).rep (fHatNeg' x).rep = 0 ∧
        ∃ tauHat' : ExteriorAlgebra ℝ V, InWedgeTwoLines (SHatPlus.f x) (fHatNeg' x) tauHat' ∧
          ∃ t : ℝ, t ≠ 0 ∧ t ≠ μ ∧
            B.lorentzBoost (SNeg.f x) (fHatNeg' x) (1 - t / μ) ∘ₗ B.unipotentGauge (τ x) t =
              B.unipotentGauge tauHat' t ∘ₗ
                B.lorentzBoost (SPlus.f x) (SHatPlus.f x) (1 - t / μ)) →
      fHatNeg' = fHatNeg := by
  intro vHatNeg hvHatNeg0 fHatNeg tauHat
  have hpt := fun x : M ↦ (permiso_pointwise_algebra hB (hIso.ne_congruence x) (SPlus.null_line x)
    (SNeg.null_line x) (SHatPlus.null_line x) (SPlus.lift_mem x) (SPlus.lift_ne_zero x)
    (SNeg.lift_mem x) (SNeg.lift_ne_zero x) (SHatPlus.lift_mem x) (SHatPlus.lift_ne_zero x)
    (ortho_of_ortho_reps (hIso.ortho_congruence x) (SPlus.lift_mem x) (SNeg.lift_mem x))
    (hDarboux.not_ortho x) (hno_neg x) hDarboux.μ_ne_zero (hIso.tau_mem x) (hτ_ne x)).choose_spec
  have hmain (x : M) : B.IsNullLine (fHatNeg x) ∧ SHatPlus.f x ≠ fHatNeg x ∧
      B (SHatPlus.lift x) (vHatNeg x) = 0 ∧ B.NotOrthoLines (SNeg.f x) (fHatNeg x) ∧
      B.NotOrthoLines (SPlus.f x) (fHatNeg x) ∧ ∀ t : ℝ, t ≠ μ → B.lorentzBoost (SNeg.f x)
        (fHatNeg x) (1 - t / μ) ∘ₗ B.unipotentGauge (τ x) t = B.unipotentGauge (tauHat x) t ∘ₗ
          B.lorentzBoost (SPlus.f x) (SHatPlus.f x) (1 - t / μ) := by
    rcases hpt x with ⟨h1, h2, h3, h4, h5, _, _, h8⟩; exact ⟨h1, h2, h3, h4, h5, h8⟩
  have hsq_τ x := inWedgeTwoLines_sq_zero hB (SPlus.null_line x) (SNeg.null_line x)
    (hIso.ortho_congruence x) (hIso.tau_mem x)
  have hvHatNeg_mem x : vHatNeg x ∈ (fHatNeg x).submodule := by
    simp [fHatNeg, Projectivization.submodule_mk]
  have hvHatNeg_smooth : ContMDiff I 𝓘(ℝ, V) ∞ vHatNeg := by
    rw [show vHatNeg = fun x ↦ SHatPlus.lift x + (μ • ContinuousLinearMap.apply ℝ V)
        (SHatPlus.lift x) (τForm.1 x ![]) from funext fun x ↦ by
      change SHatPlus.lift x + μ • B.wedgeSkewEndo (τ x) (SHatPlus.lift x) = _
      rw [← hIso.tauForm_eq x (SHatPlus.lift x)]; rfl]
    exact SHatPlus.lift_smooth.add (contMDiff_bilin_apply (μ • ContinuousLinearMap.apply ℝ V)
      SHatPlus.lift_smooth (smoothFormZero_contMDiff τForm))
  have hvHatNeg_diff := hvHatNeg_smooth.mdifferentiable (by simp)
  have hortho_reps x : B (SHatPlus.f x).rep (fHatNeg x).rep = 0 := by
    obtain ⟨_, _, ha⟩ := rep_eq_smul_of_mem (SHatPlus.lift_mem x) (SHatPlus.lift_ne_zero x)
    obtain ⟨_, _, hb⟩ := rep_eq_smul_of_mem (hvHatNeg_mem x) (hvHatNeg0 x)
    rw [ha, hb, B.smul_left, B.smul_right, (hpt x).2.2.1, mul_zero, mul_zero]
  obtain ⟨tauHatForm, htauHatForm⟩ := permiso_mk_tauHatForm hB SPlus SHatPlus SNeg hDarboux hno_neg
  have hsq_tauHat := fun x : M ↦ (hpt x).2.2.2.2.2.2.1
  have hvHatNeg_par x (v : TangentSpace I x) :
      ∃ r : ℝ, assocConn SNeg.eta μ vHatNeg x v = r • vHatNeg x := by
    have hgauge_μ := congrFun (congrFun (hIso.gauge_compat μ vHatNeg hvHatNeg_diff) x) v
    rw [gaugeAct_apply, show (fun y ↦ (unipotentGaugeEquiv B (hsq_τ y) μ).symm (vHatNeg y)) =
      SHatPlus.lift from funext fun y ↦ (unipotentGaugeEquiv B (hsq_τ y) μ).symm_apply_apply _]
      at hgauge_μ
    obtain ⟨r, hr⟩ := mem_span_of_mem (SHatPlus.lift_mem x) (SHatPlus.lift_ne_zero x)
      (hDarboux.parallel x v)
    exact ⟨r, by rw [← hgauge_μ, ← hr, map_smul]; rfl⟩
  have hΦ_dΦ := permiso_tauHat_legendre hB hDarboux τForm hIso hno_neg hτ_ne rfl hvHatNeg_diff
    (fun x ↦ (hpt x).2.2.1) hvHatNeg_par tauHatForm htauHatForm
  have hgauge_hat t s (hs : MDifferentiable I 𝓘(ℝ, V) s) :
      gaugeAct (fun x ↦ unipotentGaugeEquiv B (hsq_tauHat x) t) (assocConn SHatPlus.eta t) s =
        assocConn (SHatPlus.eta - mextDerivₗ I 0 tauHatForm) t s :=
    unipotentGauge_assocConn hB SHatPlus.null_line SHatPlus.lift_mem (fun x ↦ by
      linarith [B.wedgeSkewEndo_skew hB (ExteriorAlgebra.ι ℝ (SPlus.lift x) *
        ExteriorAlgebra.ι ℝ (SNeg.lift x)) (SHatPlus.lift x) (SHatPlus.lift x),
        hB.eq (SHatPlus.lift x) (B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ (SPlus.lift x) *
          ExteriorAlgebra.ι ℝ (SNeg.lift x)) (SHatPlus.lift x))])
      (fun x ↦ Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) tauHatForm htauHatForm hΦ_dΦ
      SHatPlus.etaWedge_mem SHatPlus.eta_eq_wedgeSkewEndo hsq_tauHat t hs
  refine ⟨hmain, ⟨tauHatForm, htauHatForm, fun heta_pt_ne0 ↦ permiso_build_hatNeg hB hDarboux
    (fun x ↦ (hpt x).1) hvHatNeg_mem hvHatNeg0 hvHatNeg_smooth hvHatNeg_par (fun x ↦ (hpt x).2.1)
    hortho_reps (fun x ↦ (hpt x).2.2.2.1) hsq_τ hIso.gauge_compat (fun x ↦ (hpt x).2.2.2.2.2.1)
    hsq_tauHat tauHatForm htauHatForm hgauge_hat (fun x ↦ (hpt x).2.2.2.2.2.2.2) heta_pt_ne0⟩,
    fun fHatNeg' h' ↦ funext fun x ↦ ?_⟩
  rcases h' x with ⟨hnull', hno1', hortho', tauHat', htauHat', t, ht0, htμ, hcompat'⟩
  exact permiso_uniqueness_pointwise hB (SNeg.null_line x) (SHatPlus.null_line x) hnull'
    (hDarboux.not_ortho x) hno1' hortho' hDarboux.μ_ne_zero ht0 htμ (hsq_τ x) htauHat' hcompat'
    (SHatPlus.lift_mem x) (SHatPlus.lift_ne_zero x) (hvHatNeg_mem x)

/-- Under the hypotheses of `permiso_isotropic_darboux`, the constructed fourth congruence
`SHatNeg` automatically satisfies the Legendre cross-contact condition
`⟨d SHatPlus.lift, SHatNeg.lift⟩ = 0` with `SHatPlus`. -/
theorem permiso_hat_contact_ortho {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (SHatPlus SNeg SHatNeg : SmoothIsothermicSurface B I M) {μ : ℝ}
    {SPlus : SmoothIsothermicSurface B I M}
    (τ : M → ExteriorAlgebra ℝ V) (τForm : SmoothForm I M (V →L[ℝ] V) 0)
    (hIso : IsIsotropicDarbouxWith hB SPlus SNeg τ τForm) (hτ_ne : ∀ x : M, τ x ≠ 0)
    (hD_neg : IsDarbouxPair hB SNeg SHatNeg μ)
    (hhat_lift : SHatNeg.lift = fun x ↦ B.unipotentGauge (τ x) μ (SHatPlus.lift x))
    (hortho_pt : ∀ x : M, B (SHatPlus.lift x) (SHatNeg.lift x) = 0)
    (x : M) (v : TangentSpace I x) :
    B (mvfderiv I SHatPlus.lift x v) (SHatNeg.lift x) = 0 := by
  have hvhp (y : M) (w : TangentSpace I y) :
      ∃ r : ℝ, assocConn SNeg.eta μ SHatNeg.lift y w = r • SHatNeg.lift y := by
    obtain ⟨c, hc⟩ := mem_span_of_mem (SHatNeg.lift_mem y) (SHatNeg.lift_ne_zero y)
      (hD_neg.parallel y w)
    exact ⟨c, hc.symm⟩
  have hmv_hn := permiso_vHatNeg_contact_ortho hB τForm hIso hτ_ne hhat_lift
    hortho_pt hvhp x v
  have hd := deriv_bilin_eq_zero B SHatPlus.lift_mdifferentiable SHatNeg.lift_mdifferentiable
    hortho_pt x v
  rwa [hB.eq (SHatPlus.lift x), hmv_hn, add_zero] at hd

omit [FiniteDimensional ℝ V] in
/-- Symmetry of witnessed isotropic Darboux pairs `(S, SHat) ↦ (SHat, S)` by negating `τ`. -/
theorem IsIsotropicDarbouxWith.symm {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {S SHat : SmoothIsothermicSurface B I M}
    {τ : M → ExteriorAlgebra ℝ V} {τForm : SmoothForm I M (V →L[ℝ] V) 0}
    (h : IsIsotropicDarbouxWith hB S SHat τ τForm) :
    IsIsotropicDarbouxWith hB SHat S (fun x ↦ -τ x) (-τForm) where
  ne_congruence x := (h.ne_congruence x).symm
  ortho_congruence x := (hB.eq _ _).trans (h.ortho_congruence x)
  tau_mem x := by
    rcases Submodule.mem_span_singleton.mp (h.tau_mem x) with ⟨c, hc⟩
    rw [inWedgeTwoLines_iff, Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    have hanti : ExteriorAlgebra.ι ℝ (S.f x).rep * ExteriorAlgebra.ι ℝ (SHat.f x).rep =
        -(ExteriorAlgebra.ι ℝ (SHat.f x).rep * ExteriorAlgebra.ι ℝ (S.f x).rep) := by
      have hs := ExteriorAlgebra.ι_sq_zero (R := ℝ) ((S.f x).rep + (SHat.f x).rep)
      simp only [map_add, add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hs
      exact eq_neg_of_add_eq_zero_right hs
    rw [← hc, hanti, smul_neg, neg_neg]
  tauForm_eq x y := by
    change -(τForm.1 x ![] y) = B.wedgeSkewEndo (-τ x) y
    rw [h.tauForm_eq x y, map_neg, LinearMap.neg_apply]
  eta_sub x v y := by
    have hm : mextDeriv (-τForm).1 x ![v] y = -mextDeriv τForm.1 x ![v] y := by
      simp
    rw [hm, h.eta_sub x v y]
    abel
  gauge_compat t s hs := by
    intro hsq_neg
    have hsq (x : M) : B.wedgeSkewEndo (τ x) ∘ₗ B.wedgeSkewEndo (τ x) = 0 := by
      ext y
      have h0 := LinearMap.congr_fun (hsq_neg x) y
      simp only [LinearMap.comp_apply, map_neg, LinearMap.neg_apply, neg_neg,
        LinearMap.zero_apply] at h0
      exact h0
    let G : M → (V ≃ₗ[ℝ] V) := fun x ↦ unipotentGaugeEquiv B (hsq x) t
    let G_neg : M → (V ≃ₗ[ℝ] V) := fun x ↦ unipotentGaugeEquiv B (hsq_neg x) t
    have hG_eq (x : M) (y : V) : G x y = (G_neg x).symm y := by
      simp only [G, G_neg, unipotentGaugeEquiv_apply, unipotentGaugeEquiv_symm_apply,
        B.unipotentGauge_apply, map_neg, LinearMap.neg_apply, smul_neg, neg_smul, neg_neg]
    have hG_inv (x : M) (y : V) : G_neg x y = (G x).symm y := by
      simp only [G, G_neg, unipotentGaugeEquiv_apply, unipotentGaugeEquiv_symm_apply,
        B.unipotentGauge_apply, map_neg, LinearMap.neg_apply, smul_neg, neg_smul]
    have hs' : MDifferentiable I 𝓘(ℝ, V) (fun y ↦ G y (s y)) := by
      rw [show (fun y ↦ G y (s y)) = fun y ↦ s y + t • (τForm.1 y ![] (s y)) from funext fun y ↦ by
        simp [G, unipotentGaugeEquiv_apply, B.unipotentGauge_apply, h.tauForm_eq]]
      exact fun y ↦ (hs y).add ((mdifferentiable_bilin_apply (ContinuousLinearMap.apply ℝ V) hs
        (smoothFormZero_mdifferentiable τForm) y).const_smul t)
    funext x v
    have hcompat : G x (assocConn S.eta t s x v) =
        assocConn SHat.eta t (fun y ↦ G y (s y)) x v := by
      have h0 := congrFun (congrFun (h.gauge_compat t (fun y ↦ G y (s y)) hs') x) v
      simp only [gaugeAct_apply, unipotentGaugeEquiv_apply, unipotentGaugeEquiv_symm_apply] at h0
      have hinv : (fun y ↦ B.unipotentGauge (τ y) (-t) (G y (s y))) = s := funext fun y ↦ by
        change (B.unipotentGauge (τ y) (-t) ∘ₗ B.unipotentGauge (τ y) t) (s y) = s y
        rw [B.unipotentGauge_comp (hsq y) (-t) t, neg_add_cancel, B.unipotentGauge_zero,
          LinearMap.id_apply]
      rw [hinv] at h0
      exact h0
    have hsym_s : (fun y ↦ (unipotentGaugeEquiv B (hsq_neg y) t).symm (s y)) =
        fun y ↦ G y (s y) := funext fun y ↦ (hG_eq y (s y)).symm
    change G_neg x (assocConn SHat.eta t
      (fun y ↦ (unipotentGaugeEquiv B (hsq_neg y) t).symm (s y)) x v) = assocConn S.eta t s x v
    rw [hsym_s, ← hcompat, hG_inv, LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ V] in
/-- Symmetry of `IsIsotropicDarbouxPair`. -/
theorem IsIsotropicDarbouxPair.symm {B : LinearMap.BilinForm ℝ V} {hB : B.IsSymm}
    {S SHat : SmoothIsothermicSurface B I M} (h : IsIsotropicDarbouxPair hB S SHat) :
    IsIsotropicDarbouxPair hB SHat S := by
  rcases h.exists_bivector with ⟨τ, τForm, htau, hτForm, heta, hgauge⟩
  let hw : IsIsotropicDarbouxWith hB S SHat τ τForm :=
    ⟨h.ne_congruence, h.ortho_congruence, htau, hτForm, heta, hgauge⟩
  exact hw.symm.toIsIsotropicDarbouxPair

end PermutabilityTheorem

section PointwisePermutabilityIntertwine

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pointwise permutability intertwining identity given an explicit `LhatNeg` containing
`U_τ(μ) vhatPos`. -/
theorem permiso_intertwine_of_lift {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {LPos LNeg LhatPos LhatNeg : Projectivization ℝ V} (hne_pm : LPos ≠ LNeg)
    (hnull_p : B.IsNullLine LPos) (hnull_n : B.IsNullLine LNeg) (hnull_hp : B.IsNullLine LhatPos)
    {vPos vNeg vhatPos : V} (hmem_p : vPos ∈ LPos.submodule) (hvPos0 : vPos ≠ 0)
    (hmem_n : vNeg ∈ LNeg.submodule) (hvNeg0 : vNeg ≠ 0) (hmem_hp : vhatPos ∈ LhatPos.submodule)
    (hvhatPos0 : vhatPos ≠ 0) (hortho_pn : B vPos vNeg = 0) (hno_p : B.NotOrthoLines LPos LhatPos)
    (hno_n : B.NotOrthoLines LNeg LhatPos) {μ : ℝ} (hμ : μ ≠ 0) {τx : ExteriorAlgebra ℝ V}
    (htau : InWedgeTwoLines LPos LNeg τx) (hτ_ne : τx ≠ 0)
    (hmem_hn : B.unipotentGauge τx μ vhatPos ∈ LhatNeg.submodule) :
    let tauHatx := (μ * B vhatPos vPos * B vhatPos vNeg)⁻¹ • (ExteriorAlgebra.ι ℝ vhatPos *
      ExteriorAlgebra.ι ℝ (B.wedgeSkewEndo (ExteriorAlgebra.ι ℝ vPos *
        ExteriorAlgebra.ι ℝ vNeg) vhatPos))
    ∀ t : ℝ, t ≠ μ → B.lorentzBoost LNeg LhatNeg (1 - t / μ) ∘ₗ B.unipotentGauge τx t =
      B.unipotentGauge tauHatx t ∘ₗ B.lorentzBoost LPos LhatPos (1 - t / μ) := by
  intro tauHatx t ht
  obtain ⟨hvhatNeg0, hpt⟩ := permiso_pointwise_algebra hB hne_pm hnull_p hnull_n hnull_hp hmem_p
    hvPos0 hmem_n hvNeg0 hmem_hp hvhatPos0 hortho_pn hno_p hno_n hμ htau hτ_ne
  have hmk_mem : B.unipotentGauge τx μ vhatPos ∈
      (Projectivization.mk ℝ (B.unipotentGauge τx μ vhatPos) hvhatNeg0).submodule := by
    rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have hL_eq : LhatNeg = Projectivization.mk ℝ (B.unipotentGauge τx μ vhatPos) hvhatNeg0 :=
    proj_eq_of_smul hmem_hn hvhatNeg0 hmk_mem hvhatNeg0 one_ne_zero rfl
  rw [hL_eq]
  exact hpt.2.2.2.2.2.2.2 t ht

end PointwisePermutabilityIntertwine

end Papers.arxiv_2603_21870
