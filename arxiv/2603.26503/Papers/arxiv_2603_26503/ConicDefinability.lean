module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness or
   uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26503.Defs

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Papers.arxiv_2603_26503.ConicRegularity
import Papers.arxiv_2603_26503.DefinableConservative
import Papers.arxiv_2603_26503.DefinableToolkit

/-!
# O-Minimal Definability of Conic Optimization Maps and Lemma 9 Castaing Representation

Establishes o-minimal definability of the feasible set, optimal value function, primal solution
map, partial conservative field projection, polar cone, conic KKT multiplier map, primal-dual
solution map, and adjoint state method (ASM) output set, together with the definable Castaing
representation of the primal-dual solution map (Lemma A.5, `paper.tex:1103–1110`,
`[Pauwels 2023, Lemma 9]`) for `arXiv:2603.26503` (2026-04-22 snapshot) under standard Lean axioms.

## Main declarations

- `isDefinableSetValuedIn_feasibleSet`: definability of `P.feasibleSet`.
- `isDefinableFunIn_valueFun`: definability of `P.valueFun`.
- `isDefinableSetValuedIn_primalSol`: definability of `P.primalSol`.
- `isDefinableSetValuedIn_partialField`: definability of `partialField D_F`.
- `isDefinableIn_polarCone`: definability of the polar cone `K.polar`.
- `isDefinableSetValuedIn_multMap`: definability of `P.multMap D_F`.
- `isDefinableSetValuedIn_primalDualSol`: definability of `P.primalDualSol D_F`.
- `isDefinableSetValuedIn_asmOutputSet`: definability of `P.asmOutputSet D_F`.
- `exists_definable_castaing_primalDualSol`: definable Castaing representation of primal-dual
  solutions recovering the ASM output set (Lemma A.5, `paper.tex:1103–1110`).

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Definition 3.4 (`paper.tex:639–643`), Theorem 4.9 (`paper.tex:833–845`, first-order
    definability of `Sol_p`, `Sol_{pd}`, `Mult`, and `D_f`).
  - Lemma A.5 (`paper.tex:1103–1110`, `[Pauwels 2023, Lemma 9]`).
-/

public section

open Filter Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal

namespace Papers.arxiv_2603_26503

section DefinabilityHelpers

private noncomputable def splitLeftCLM (d₁ d₂ : ℕ) :
    (Fin (d₁ + d₂) → ℝ) →L[ℝ] (Fin d₁ → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.castAdd d₂ i)

private noncomputable def splitRightCLM (d₁ d₂ : ℕ) :
    (Fin (d₁ + d₂) → ℝ) →L[ℝ] (Fin d₂ → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (Fin.natAdd d₁ j)

private noncomputable def initCLM (d : ℕ) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.castSucc

private noncomputable def fstJointCLM (n q : ℕ) :
    JointSpace n q →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin q))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin q))).toContinuousLinearMap

private noncomputable def sndJointCLM (n q : ℕ) :
    JointSpace n q →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin q))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin q))).toContinuousLinearMap

private noncomputable def toJointCLM {d n q : ℕ}
    (L₁ : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (L₂ : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q)) :
    (Fin d → ℝ) →L[ℝ] JointSpace n q :=
  (inlJoint n q).comp L₁ + (inrJoint n q).comp L₂

private lemma splitLeftCLM_apply {d₁ d₂ : ℕ} (z : Fin (d₁ + d₂) → ℝ) :
    splitLeftCLM d₁ d₂ z = Real.OMinimalStructure.splitLeft z := by
  ext i
  rfl

private lemma splitRightCLM_apply {d₁ d₂ : ℕ} (z : Fin (d₁ + d₂) → ℝ) :
    splitRightCLM d₁ d₂ z = Real.OMinimalStructure.splitRight z := by
  ext j
  rfl

private lemma splitLeftCLM_eq {d₁ d₂ : ℕ} (z : Fin (d₁ + d₂) → ℝ) :
    splitLeftCLM d₁ d₂ z = fun i ↦ z (Fin.castAdd d₂ i) := by
  ext i
  rw [splitLeftCLM_apply]
  rfl

private lemma splitRightCLM_eq {d₁ d₂ : ℕ} (z : Fin (d₁ + d₂) → ℝ) :
    splitRightCLM d₁ d₂ z = fun j ↦ z (Fin.natAdd d₁ j) := by
  ext j
  rw [splitRightCLM_apply]
  rfl

private lemma initCLM_apply {d : ℕ} (z : Fin (d + 1) → ℝ) :
    initCLM d z = Fin.init z := rfl

private lemma toJointCLM_apply {d n q : ℕ}
    (L₁ : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (L₂ : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q)) (z : Fin d → ℝ) :
    toJointCLM L₁ L₂ z = toJoint (L₁ z) (L₂ z) := by
  dsimp only [toJointCLM]
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    inlJoint_apply, inrJoint_apply, ← toJoint_add, add_zero, zero_add]

private noncomputable def leftCoordCLM {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {d₁ : ℕ} (d₂ : ℕ) (e : E ≃L[ℝ] (Fin d₁ → ℝ)) :
    (Fin (d₁ + d₂) → ℝ) →L[ℝ] E :=
  e.symm.toContinuousLinearMap.comp (splitLeftCLM d₁ d₂)

private noncomputable def rightCoordCLM {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] (d₁ : ℕ) {d₂ : ℕ} (e : E ≃L[ℝ] (Fin d₂ → ℝ)) :
    (Fin (d₁ + d₂) → ℝ) →L[ℝ] E :=
  e.symm.toContinuousLinearMap.comp (splitRightCLM d₁ d₂)

private lemma leftCoordCLM_eq {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {d₁ : ℕ} (d₂ : ℕ) (e : E ≃L[ℝ] (Fin d₁ → ℝ)) (z : Fin (d₁ + d₂) → ℝ) :
    leftCoordCLM d₂ e z = e.symm (fun i ↦ z (Fin.castAdd d₂ i)) := by
  simp [leftCoordCLM, splitLeftCLM_eq]

private lemma rightCoordCLM_eq {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (d₁ : ℕ) {d₂ : ℕ} (e : E ≃L[ℝ] (Fin d₂ → ℝ)) (z : Fin (d₁ + d₂) → ℝ) :
    rightCoordCLM d₁ e z = e.symm (fun j ↦ z (Fin.natAdd d₁ j)) := by
  simp [rightCoordCLM, splitRightCLM_eq]

private lemma leftCoordCLM_append {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {d₁ : ℕ} (d₂ : ℕ) (e : E ≃L[ℝ] (Fin d₁ → ℝ))
    (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) :
    leftCoordCLM d₂ e (Fin.append u v) = e.symm u := by
  simp [leftCoordCLM, splitLeftCLM_apply]

private lemma rightCoordCLM_append {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] (d₁ : ℕ) {d₂ : ℕ} (e : E ≃L[ℝ] (Fin d₂ → ℝ))
    (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) :
    rightCoordCLM d₁ e (Fin.append u v) = e.symm v := by
  simp [rightCoordCLM, splitRightCLM_apply]

private lemma isDefinableMapIn_id_clm {F : Type*} [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] (O : Real.OMinimalStructure) {d₁ d₂ : ℕ} (e : F ≃L[ℝ] (Fin d₂ → ℝ))
    (L : (Fin d₁ → ℝ) →L[ℝ] F) :
    IsDefinableMapIn O (ContinuousLinearEquiv.refl ℝ (Fin d₁ → ℝ)) e L :=
  isDefinableMapIn_continuousLinearMap O (ContinuousLinearEquiv.refl ℝ (Fin d₁ → ℝ)) e L

private lemma isDefinableFunIn_zero (O : Real.OMinimalStructure) (d : ℕ) :
    IsDefinableFunIn O (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))
      (fun _ : Fin d → ℝ ↦ (0 : ℝ)) := by
  rw [isDefinableFunIn_iff]
  exact Real.OMinimalStructure.IsDefinableFun.const
    (Real.OMinimalStructure.IsDefinable.univ O d) 0

private lemma isDefinableMapIn_sub {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    {O : Real.OMinimalStructure} {d₁ d₂ : ℕ}
    {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)} {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)} {f g : E → F}
    (hf : IsDefinableMapIn O e₁ e₂ f) (hg : IsDefinableMapIn O e₁ e₂ g) :
    IsDefinableMapIn O e₁ e₂ (fun x ↦ f x - g x) := by
  rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff] at hf hg ⊢
  refine ⟨Real.OMinimalStructure.IsDefinable.univ O d₁, fun j ↦ ?_⟩
  refine ((hf.2 j).sub (hg.2 j)).congr fun v _ ↦ ?_
  dsimp only
  rw [map_sub, Pi.sub_apply]

private lemma isDefinable_mem_of_definableIn {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {O : Real.OMinimalStructure} {d d₁ : ℕ} {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)}
    {S : Set E} (hS : IsDefinableIn O e₁ S) {g : (Fin d → ℝ) → E}
    (hg : IsDefinableMapIn O (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) e₁ g) :
    O.IsDefinable {z : Fin d → ℝ | g z ∈ S} := by
  rw [isDefinableIn_iff] at hS
  rw [isDefinableMapIn_iff] at hg
  refine (Real.OMinimalStructure.IsDefinable.preimage_map hg hS).of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_univ, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, true_and, Set.mem_image]
  exact ⟨fun ⟨w, hw, hwg⟩ ↦ by rwa [← e₁.injective hwg], fun hz ↦ ⟨g z, hz, rfl⟩⟩

private lemma isDefinable_mem_of_setValued {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {O : Real.OMinimalStructure} {d d₁ d₂ : ℕ}
    {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)} {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)}
    {S : E → Set F} (hS : IsDefinableSetValuedIn O e₁ e₂ S)
    {g₁ : (Fin d → ℝ) → E} {g₂ : (Fin d → ℝ) → F}
    (hg₁ : IsDefinableMapIn O (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) e₁ g₁)
    (hg₂ : IsDefinableMapIn O (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) e₂ g₂) :
    O.IsDefinable {z : Fin d → ℝ | g₂ z ∈ S (g₁ z)} := by
  rw [isDefinableSetValuedIn_iff] at hS
  rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff] at hg₁ hg₂
  let h : (Fin d → ℝ) → (Fin (d₁ + d₂) → ℝ) := fun z ↦ Fin.append (e₁ (g₁ z)) (e₂ (g₂ z))
  have hh_map : O.IsDefinableMap Set.univ h := by
    refine ⟨Real.OMinimalStructure.IsDefinable.univ O d, fun k ↦ ?_⟩
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · exact (hg₁.2 i).congr fun z _ ↦ by simp [h, Fin.append_left]
    · exact (hg₂.2 j).congr fun z _ ↦ by simp [h, Fin.append_right]
  refine (Real.OMinimalStructure.IsDefinable.preimage_map hh_map hS).of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, h]
  have hL : (fun i : Fin d₁ ↦ Fin.append (e₁ (g₁ z)) (e₂ (g₂ z)) (Fin.castAdd d₂ i)) =
      e₁ (g₁ z) := funext fun i ↦ Fin.append_left _ _ i
  have hR : (fun j : Fin d₂ ↦ Fin.append (e₁ (g₁ z)) (e₂ (g₂ z)) (Fin.natAdd d₁ j)) =
      e₂ (g₂ z) := funext fun j ↦ Fin.append_right _ _ j
  rw [hL, hR, e₁.symm_apply_apply, e₂.symm_apply_apply]

private lemma isDefinable_eq_funIn {O : Real.OMinimalStructure} {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : IsDefinableFunIn O (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) f)
    (hg : IsDefinableFunIn O (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) g) :
    O.IsDefinable {z : Fin d → ℝ | f z = g z} := by
  rw [isDefinableFunIn_iff] at hf hg
  exact (Real.OMinimalStructure.IsDefinable.eq_fun hf hg).of_eq (by ext z; simp)

private lemma isDefinable_le_funIn {O : Real.OMinimalStructure} {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : IsDefinableFunIn O (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) f)
    (hg : IsDefinableFunIn O (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)) g) :
    O.IsDefinable {z : Fin d → ℝ | f z ≤ g z} := by
  rw [isDefinableFunIn_iff] at hf hg
  exact (Real.OMinimalStructure.IsDefinable.le_fun hf hg).of_eq (by ext z; simp)

private lemma mem_add_singleton_iff {E : Type*} [AddCommGroup E] {S : Set E} {v w : E} :
    w ∈ S + ({v} : Set E) ↔ w - v ∈ S := by
  rw [Set.mem_add]
  exact ⟨fun ⟨s, hs, t, ht, hst⟩ ↦ by
      rw [Set.mem_singleton_iff.mp ht] at hst
      rwa [← hst, add_sub_cancel_right],
    fun h ↦ ⟨w - v, h, v, Set.mem_singleton v, sub_add_cancel w v⟩⟩

private noncomputable def extToFin (n m q : ℕ) :
    WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) ≃L[ℝ] (Fin ((n + m) + q) → ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (JointSpace n m) (EuclideanSpace ℝ (Fin q))).trans
    (ContinuousLinearEquiv.prodCongr (euclAddIso n m).toContinuousLinearEquiv
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin q))))).trans
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n + m)))
      (EuclideanSpace ℝ (Fin q))).symm.trans (jointToFin (n + m) q))

private noncomputable def fstExtCLM (n m q : ℕ) :
    WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) →L[ℝ] JointSpace n m :=
  (ContinuousLinearMap.fst ℝ (JointSpace n m) (EuclideanSpace ℝ (Fin q))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (JointSpace n m)
      (EuclideanSpace ℝ (Fin q))).toContinuousLinearMap

private noncomputable def sndExtCLM (n m q : ℕ) :
    WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (ContinuousLinearMap.snd ℝ (JointSpace n m) (EuclideanSpace ℝ (Fin q))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (JointSpace n m)
      (EuclideanSpace ℝ (Fin q))).toContinuousLinearMap

private lemma extToFin_apply_toLp {n m q : ℕ} (p : JointSpace n m)
    (u : EuclideanSpace ℝ (Fin q)) :
    extToFin n m q (WithLp.toLp 2 (p, u)) = Fin.append (jointToFin n m p) (euclToFin q u) := by
  dsimp only [extToFin]
  simp only [ContinuousLinearEquiv.trans_apply,
    WithLp.prodContinuousLinearEquiv_apply, ContinuousLinearEquiv.prodCongr_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.refl_apply,
    WithLp.prodContinuousLinearEquiv_symm_apply]
  change jointToFin (n + m) q (toJoint (euclAddIso n m p) u) = _
  rw [jointToFin_toJoint]
  have hp : (euclAddIso n m p).ofLp = jointToFin n m p := by
    ext i; rw [jointToFin_def]; simp [euclToFin_apply]
  have hu : u.ofLp = euclToFin q u := by
    ext j; simp [euclToFin_apply]
  rw [hp, hu]

private lemma extToFin_symm_append {n m q : ℕ} (v₁ : Fin (n + m) → ℝ) (v₂ : Fin q → ℝ) :
    (extToFin n m q).symm (Fin.append v₁ v₂) =
      WithLp.toLp 2 ((jointToFin n m).symm v₁, (euclToFin q).symm v₂) := by
  apply (extToFin n m q).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, extToFin_apply_toLp,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

end DefinabilityHelpers

section ConicDefinability

/-- O-minimal definability of the feasible set-valued map `P.feasibleSet`. -/
theorem isDefinableSetValuedIn_feasibleSet {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure}
    (hC_def : IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC)
    (hK_def : IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m)))) :
    IsDefinableSetValuedIn O (euclToFin q) (euclToFin n) P.feasibleSet := by
  rw [isDefinableSetValuedIn_iff]
  let θ_z := leftCoordCLM n (euclToFin q)
  let x_z := rightCoordCLM q (euclToFin n)
  let g_z := toJointCLM x_z θ_z
  refine (isDefinable_mem_of_definableIn hK_def
    (hC_def.comp (isDefinableMapIn_id_clm O (jointToFin n q) g_z))).of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq, Function.comp_apply, g_z, toJointCLM_apply, x_z, θ_z,
    leftCoordCLM_eq, rightCoordCLM_eq, ParamConicProgram.mem_feasibleSet_iff]
  rfl

/-- O-minimal definability of the optimal value function `P.valueFun` when `P.primalSol θ` is
nonempty for every parameter `θ`. -/
theorem isDefinableFunIn_valueFun {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure}
    (hF_def : IsDefinableFunIn O (jointToFin n q) P.objF)
    (hC_def : IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC)
    (hK_def : IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m))))
    (hne : ∀ θ, (P.primalSol θ).Nonempty) :
    IsDefinableFunIn O (euclToFin q) P.valueFun := by
  have hval_iff : ∀ (θ : EuclideanSpace ℝ (Fin q)) (r : ℝ),
      r = P.valueFun θ ↔
        (∃ x ∈ P.feasibleSet θ, P.objF (toJoint x θ) = r) ∧
          (∀ x ∈ P.feasibleSet θ, r ≤ P.objF (toJoint x θ)) := fun θ r ↦ by
    constructor
    · rintro rfl
      obtain ⟨x₀, hx₀⟩ := hne θ
      exact ⟨⟨x₀, (P.mem_primalSol_iff.mp hx₀).1, (P.valueFun_eq_of_mem_primalSol hx₀).symm⟩,
        fun x hx ↦ P.valueFun_le_of_mem_feasibleSet (hne θ) hx⟩
    · rintro ⟨⟨x₁, hx₁, hfx₁⟩, hle⟩
      obtain ⟨x₀, hx₀⟩ := hne θ
      exact le_antisymm
        (by rw [P.valueFun_eq_of_mem_primalSol hx₀]; exact hle x₀ (P.mem_primalSol_iff.mp hx₀).1)
        (by rw [← hfx₁]; exact P.valueFun_le_of_mem_feasibleSet (hne θ) hx₁)
  rw [isDefinableFunIn_iff, Real.OMinimalStructure.isDefinableFun_iff]
  let θ_w : (Fin ((q + 1) + n) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    (euclToFin q).symm.toContinuousLinearMap.comp ((initCLM q).comp (splitLeftCLM (q + 1) n))
  let x_w := rightCoordCLM (q + 1) (euclToFin n)
  let r_w : (Fin ((q + 1) + n) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (Fin.castAdd n (Fin.last q))
  have hFeas_w : O.IsDefinable {w : Fin ((q + 1) + n) → ℝ | x_w w ∈ P.feasibleSet (θ_w w)} :=
    isDefinable_mem_of_setValued (isDefinableSetValuedIn_feasibleSet hC_def hK_def)
      (isDefinableMapIn_id_clm O (euclToFin q) θ_w)
      (isDefinableMapIn_id_clm O (euclToFin n) x_w)
  have hF_fun := hF_def.comp_map (isDefinableMapIn_id_clm O (jointToFin n q) (toJointCLM x_w θ_w))
  have hr_fun : IsDefinableFunIn O (ContinuousLinearEquiv.refl ℝ (Fin ((q + 1) + n) → ℝ))
      (fun w ↦ r_w w) := by
    rw [isDefinableFunIn_iff]
    exact Real.OMinimalStructure.IsDefinableFun.proj
      (Real.OMinimalStructure.IsDefinable.univ O ((q + 1) + n)) (Fin.castAdd n (Fin.last q))
  have hex_z := (hFeas_w.inter (isDefinable_eq_funIn hF_fun hr_fun)).exists_append
  have hall_z := (hFeas_w.compl.union (isDefinable_le_funIn hr_fun hF_fun)).forall_append
  refine (hex_z.inter hall_z).of_eq ?_
  ext z
  have hxw : ∀ y : Fin n → ℝ, x_w (Fin.append z y) = (euclToFin n).symm y := fun y ↦
    rightCoordCLM_append (q + 1) (euclToFin n) z y
  have hθw : ∀ y : Fin n → ℝ, θ_w (Fin.append z y) = (euclToFin q).symm (Fin.init z) := fun y ↦ by
    simp [θ_w, splitLeftCLM_apply, initCLM_apply]
  have hrw : ∀ y : Fin n → ℝ, r_w (Fin.append z y) = z (Fin.last q) := fun y ↦ by
    simp [r_w, Fin.append_left]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union,
    Set.mem_univ, true_and, hval_iff, ← imp_iff_not_or, Function.comp_apply, toJointCLM_apply,
    hxw, hθw, hrw]
  constructor
  · rintro ⟨⟨y₁, hy₁_feas, hy₁_eq⟩, hy_all⟩
    refine ⟨⟨(euclToFin n).symm y₁, hy₁_feas, hy₁_eq⟩, fun x hx ↦ ?_⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      hy_all (euclToFin n x) (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx)
  · rintro ⟨⟨x₁, hx₁_feas, hx₁_eq⟩, hx_all⟩
    refine ⟨⟨euclToFin n x₁, ?_, ?_⟩, fun y hy ↦ hx_all ((euclToFin n).symm y) hy⟩
    · simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx₁_feas
    · simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx₁_eq

/-- O-minimal definability of the primal solution set-valued map `P.primalSol`. -/
theorem isDefinableSetValuedIn_primalSol {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure}
    (hF_def : IsDefinableFunIn O (jointToFin n q) P.objF)
    (hC_def : IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC)
    (hK_def : IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m))))
    (hne : ∀ θ, (P.primalSol θ).Nonempty) :
    IsDefinableSetValuedIn O (euclToFin q) (euclToFin n) P.primalSol := by
  have hFeas := isDefinableSetValuedIn_feasibleSet hC_def hK_def
  have hVal := isDefinableFunIn_valueFun hF_def hC_def hK_def hne
  rw [isDefinableSetValuedIn_iff]
  let θ_z := leftCoordCLM n (euclToFin q)
  let x_z := rightCoordCLM q (euclToFin n)
  have hFeas_z : O.IsDefinable {z : Fin (q + n) → ℝ | x_z z ∈ P.feasibleSet (θ_z z)} :=
    isDefinable_mem_of_setValued hFeas (isDefinableMapIn_id_clm O (euclToFin q) θ_z)
      (isDefinableMapIn_id_clm O (euclToFin n) x_z)
  have hF_fun := hF_def.comp_map (isDefinableMapIn_id_clm O (jointToFin n q) (toJointCLM x_z θ_z))
  have hV_fun := hVal.comp_map (isDefinableMapIn_id_clm O (euclToFin q) θ_z)
  refine (hFeas_z.inter (isDefinable_eq_funIn hF_fun hV_fun)).of_eq ?_
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.comp_apply, toJointCLM_apply, x_z,
    θ_z, leftCoordCLM_eq, rightCoordCLM_eq]
  exact (P.mem_primalSol_iff_eq_valueFun (hne _)).symm

/-- O-minimal definability of the primal coordinate projection `partialField D_F`. -/
theorem isDefinableSetValuedIn_partialField {n q : ℕ} {O : Real.OMinimalStructure}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (hDF : IsDefinableSetValuedIn O (jointToFin n q) (jointToFin n q) D_F) :
    IsDefinableSetValuedIn O (jointToFin n q) (euclToFin n)
      (fun z ↦ partialField D_F z.fst z.snd) := by
  rw [isDefinableSetValuedIn_iff]
  let z_u : (Fin (((n + q) + n) + q) → ℝ) →L[ℝ] JointSpace n q :=
    (leftCoordCLM n (jointToFin n q)).comp (splitLeftCLM ((n + q) + n) q)
  let v_u : (Fin (((n + q) + n) + q) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (rightCoordCLM (n + q) (euclToFin n)).comp (splitLeftCLM ((n + q) + n) q)
  let w_u := rightCoordCLM ((n + q) + n) (euclToFin q)
  have h_mem : O.IsDefinable {u : Fin (((n + q) + n) + q) → ℝ |
      toJointCLM v_u w_u u ∈ D_F (z_u u)} :=
    isDefinable_mem_of_setValued hDF (isDefinableMapIn_id_clm O (jointToFin n q) z_u)
      (isDefinableMapIn_id_clm O (jointToFin n q) (toJointCLM v_u w_u))
  refine h_mem.exists_append.of_eq ?_
  ext s
  have hzu : ∀ y : Fin q → ℝ, z_u (Fin.append s y) =
      (jointToFin n q).symm (fun i ↦ s (Fin.castAdd n i)) := fun y ↦ by
    simp [z_u, leftCoordCLM_eq, splitLeftCLM_apply]
  have hvu : ∀ y : Fin q → ℝ, v_u (Fin.append s y) =
      (euclToFin n).symm (fun j ↦ s (Fin.natAdd (n + q) j)) := fun y ↦ by
    simp [v_u, rightCoordCLM_eq, splitLeftCLM_apply]
  have hwu : ∀ y : Fin q → ℝ, w_u (Fin.append s y) = (euclToFin q).symm y := fun y ↦
    rightCoordCLM_append ((n + q) + n) (euclToFin q) s y
  simp only [Set.mem_ofPred_eq, toJointCLM_apply, hzu, hvu, hwu, mem_partialField_iff,
    toJoint_fst_snd]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨(euclToFin q).symm y, hy⟩,
    fun ⟨w, hw⟩ ↦ ⟨euclToFin q w, by simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw⟩⟩

/-- O-minimal definability of the polar cone `K.polar` of a definable proper cone `K`. -/
theorem isDefinableIn_polarCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {O : Real.OMinimalStructure} {m : ℕ}
    (e : E ≃L[ℝ] (Fin m → ℝ)) {K : ProperCone ℝ E}
    (hK : IsDefinableIn O e (K : Set E)) :
    IsDefinableIn O e (K.polar : Set E) := by
  rw [isDefinableIn_iff]
  let y_z := leftCoordCLM m e
  let x_z := rightCoordCLM m e
  have hK_z : O.IsDefinable {z : Fin (m + m) → ℝ | x_z z ∈ (K : Set E)} :=
    isDefinable_mem_of_definableIn hK (isDefinableMapIn_id_clm O e x_z)
  have h_inn := (isDefinableMapIn_id_clm O e x_z).inner (isDefinableMapIn_id_clm O e y_z)
  have hle_z := isDefinable_le_funIn h_inn (isDefinableFunIn_zero O (m + m))
  refine (hK_z.compl.union hle_z).forall_append.of_eq ?_
  ext u
  have hxz : ∀ v : Fin m → ℝ, x_z (Fin.append u v) = e.symm v := fun v ↦
    rightCoordCLM_append m e u v
  have hyz : ∀ v : Fin m → ℝ, y_z (Fin.append u v) = e.symm u := fun v ↦
    leftCoordCLM_append m e u v
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, ← imp_iff_not_or, Set.mem_image,
    hxz, hyz]
  constructor
  · intro h
    refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
    rw [SetLike.mem_coe, ProperCone.mem_polar_iff]
    intro x hx
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      h (e x) (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using SetLike.mem_coe.mpr hx)
  · rintro ⟨y, hy, rfl⟩ v hv
    rw [e.symm_apply_apply]
    exact ProperCone.mem_polar_iff.mp hy (e.symm v) hv

/-- O-minimal definability of the KKT Lagrange multiplier map `z ↦ P.multMap D_F z.fst z.snd`. -/
theorem isDefinableSetValuedIn_multMap {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (hDF : IsDefinableSetValuedIn O (jointToFin n q) (jointToFin n q) D_F)
    (hC_cd : ContDiff ℝ 1 P.conC)
    (hC_def : IsDefinableMapIn O (jointToFin n q) (euclToFin m) P.conC)
    (hK_def : IsDefinableIn O (euclToFin m) (P.coneK : Set (EuclideanSpace ℝ (Fin m)))) :
    IsDefinableSetValuedIn O (jointToFin n q) (euclToFin m)
      (fun z ↦ P.multMap D_F z.fst z.snd) := by
  have hK_pol := isDefinableIn_polarCone (euclToFin m) hK_def
  have hPF_conv := (isDefinableSetValuedIn_partialField hDF).convexHull
  rw [isDefinableSetValuedIn_iff]
  let z_w := leftCoordCLM m (jointToFin n q)
  let lam_w := rightCoordCLM (n + q) (euclToFin m)
  have h_pol_w : O.IsDefinable {w : Fin ((n + q) + m) → ℝ | lam_w w ∈ P.coneK.polar} :=
    isDefinable_mem_of_definableIn hK_pol (isDefinableMapIn_id_clm O (euclToFin m) lam_w)
  have h_inn := (isDefinableMapIn_id_clm O (euclToFin m) lam_w).inner
    (hC_def.comp (isDefinableMapIn_id_clm O (jointToFin n q) z_w))
  have h_comp_w := isDefinable_eq_funIn h_inn (isDefinableFunIn_zero O ((n + q) + m))
  have hadj_full := hC_def.fderiv_of_contDiff hC_cd
    (isDefinableMapIn_id_clm O (jointToFin n q) z_w)
    (isDefinableMapIn_id_clm O (euclToFin m) lam_w)
  have hadj_x := (isDefinableMapIn_continuousLinearMap O (jointToFin n q) (euclToFin n)
    (-fstJointCLM n q)).comp hadj_full
  have h_stat_w : O.IsDefinable {w : Fin ((n + q) + m) → ℝ |
      -((fderiv ℝ P.conC (z_w w)).adjoint (lam_w w)).fst ∈
        _root_.convexHull ℝ (partialField D_F (z_w w).fst (z_w w).snd)} :=
    isDefinable_mem_of_setValued hPF_conv (isDefinableMapIn_id_clm O (jointToFin n q) z_w) hadj_x
  refine (h_pol_w.inter (h_comp_w.inter h_stat_w)).of_eq ?_
  ext w
  have hadj_eq : ((fderiv ℝ P.conC (z_w w)).adjoint (lam_w w)).fst =
      (partialFDerivX P.conC (z_w w).fst (z_w w).snd).adjoint (lam_w w) := by
    have hdiff := (hC_cd.differentiable one_ne_zero) (toJoint (z_w w).fst (z_w w).snd)
    conv_lhs => rw [← toJoint_fst_snd (z_w w), fderiv_adjoint_eq_toJoint hdiff, toJoint_fst]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ParamConicProgram.mem_multMap_iff,
    mem_add_singleton_iff, zero_sub]
  rw [← leftCoordCLM_eq m (jointToFin n q) w, ← rightCoordCLM_eq (n + q) (euclToFin m) w]
  change (lam_w w ∈ P.coneK.polar ∧ ⟪lam_w w, P.conC (z_w w)⟫_ℝ = 0 ∧ _) ↔ _
  rw [toJoint_fst_snd (z_w w), hadj_eq]

/-- O-minimal definability of the primal-dual solution map `P.primalDualSol D_F` under
`StandingAssumptions`. -/
theorem isDefinableSetValuedIn_primalDualSol {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    IsDefinableSetValuedIn O (euclToFin q) (jointToFin n m) (P.primalDualSol D_F) := by
  have hs := standingAssumptions_iff.mp h
  have hSolP := isDefinableSetValuedIn_primalSol hs.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
    hs.2.2.2.2.2.2.2.1
  have hMult := isDefinableSetValuedIn_multMap hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
    hs.2.2.2.2.2.1
  rw [isDefinableSetValuedIn_iff]
  let θ_w := leftCoordCLM (n + m) (euclToFin q)
  let p_w := rightCoordCLM q (jointToFin n m)
  let x_w := (fstJointCLM n m).comp p_w
  let lam_w := (sndJointCLM n m).comp p_w
  let z_w := toJointCLM x_w θ_w
  have h1 : O.IsDefinable {w : Fin (q + (n + m)) → ℝ | x_w w ∈ P.primalSol (θ_w w)} :=
    isDefinable_mem_of_setValued hSolP (isDefinableMapIn_id_clm O (euclToFin q) θ_w)
      (isDefinableMapIn_id_clm O (euclToFin n) x_w)
  have h2 : O.IsDefinable {w : Fin (q + (n + m)) → ℝ |
      lam_w w ∈ P.multMap D_F (z_w w).fst (z_w w).snd} :=
    isDefinable_mem_of_setValued hMult (isDefinableMapIn_id_clm O (jointToFin n q) z_w)
      (isDefinableMapIn_id_clm O (euclToFin m) lam_w)
  refine (h1.inter h2).of_eq ?_
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ParamConicProgram.mem_primalDualSol_iff,
    z_w, toJointCLM_apply, toJoint_fst, toJoint_snd]
  have hx : x_w w = (p_w w).fst := rfl
  have hl : lam_w w = (p_w w).snd := rfl
  rw [hx, hl, leftCoordCLM_eq (n + m) (euclToFin q) w, rightCoordCLM_eq q (jointToFin n m) w]

private def asmExtSet {n q m : ℕ} (P : ParamConicProgram n q m)
    (D_F : JointSpace n q → Set (JointSpace n q)) (θ : EuclideanSpace ℝ (Fin q)) :
    Set (WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q))) :=
  {z | z.fst ∈ P.primalDualSol D_F θ ∧
    toJoint (0 : EuclideanSpace ℝ (Fin n)) z.snd ∈
      _root_.convexHull ℝ (D_F (toJoint z.fst.fst θ)) +
        ({(fderiv ℝ P.conC (toJoint z.fst.fst θ)).adjoint z.fst.snd} : Set (JointSpace n q))}

private lemma isDefinableSetValuedIn_asmExtSet {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    IsDefinableSetValuedIn O (euclToFin q) (extToFin n m q) (asmExtSet P D_F) := by
  have hs := standingAssumptions_iff.mp h
  have hPD := isDefinableSetValuedIn_primalDualSol h
  have hConvDF := hs.2.2.1.convexHull
  rw [isDefinableSetValuedIn_iff]
  let θ_w := leftCoordCLM ((n + m) + q) (euclToFin q)
  let z_w := rightCoordCLM q (extToFin n m q)
  let p_w := (fstExtCLM n m q).comp z_w
  let u_w := (sndExtCLM n m q).comp z_w
  let x_w := (fstJointCLM n m).comp p_w
  let lam_w := (sndJointCLM n m).comp p_w
  let xθ_w := toJointCLM x_w θ_w
  let zeroU_w := (inrJoint n q).comp u_w
  have h1 : O.IsDefinable {w : Fin (q + ((n + m) + q)) → ℝ |
      p_w w ∈ P.primalDualSol D_F (θ_w w)} :=
    isDefinable_mem_of_setValued hPD (isDefinableMapIn_id_clm O (euclToFin q) θ_w)
      (isDefinableMapIn_id_clm O (jointToFin n m) p_w)
  have hadj_w := hs.2.2.2.2.1.fderiv_of_contDiff hs.2.2.2.1
    (isDefinableMapIn_id_clm O (jointToFin n q) xθ_w)
    (isDefinableMapIn_id_clm O (euclToFin m) lam_w)
  have hdiff_w := isDefinableMapIn_sub (isDefinableMapIn_id_clm O (jointToFin n q) zeroU_w) hadj_w
  have h2 : O.IsDefinable {w : Fin (q + ((n + m) + q)) → ℝ |
      zeroU_w w - (fderiv ℝ P.conC (xθ_w w)).adjoint (lam_w w) ∈
        _root_.convexHull ℝ (D_F (xθ_w w))} :=
    isDefinable_mem_of_setValued hConvDF (isDefinableMapIn_id_clm O (jointToFin n q) xθ_w) hdiff_w
  refine (h1.inter h2).of_eq ?_
  ext w
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, asmExtSet, mem_add_singleton_iff,
    zeroU_w, ContinuousLinearMap.comp_apply, inrJoint_apply, xθ_w, toJointCLM_apply]
  have hp : p_w w = (z_w w).fst := rfl
  have hu : u_w w = (z_w w).snd := rfl
  have hx : x_w w = (z_w w).fst.fst := rfl
  have hl : lam_w w = (z_w w).fst.snd := rfl
  rw [hp, hu, hx, hl, leftCoordCLM_eq ((n + m) + q) (euclToFin q) w,
    rightCoordCLM_eq q (extToFin n m q) w]

/-- O-minimal definability of the adjoint state method output set `P.asmOutputSet D_F` under
`StandingAssumptions`. -/
theorem isDefinableSetValuedIn_asmOutputSet {n q m : ℕ} {P : ParamConicProgram n q m}
    {O : Real.OMinimalStructure} {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    IsDefinableSetValuedIn O (euclToFin q) (euclToFin q) (P.asmOutputSet D_F) := by
  have hExt := isDefinableSetValuedIn_asmExtSet h
  rw [isDefinableSetValuedIn_iff] at hExt ⊢
  let σ : Fin (q + ((n + m) + q)) → Fin ((q + q) + (n + m)) :=
    Fin.addCases (fun i ↦ Fin.castAdd (n + m) (Fin.castAdd q i))
      (Fin.addCases (fun j ↦ Fin.natAdd (q + q) j)
        (fun k ↦ Fin.castAdd (n + m) (Fin.natAdd q k)))
  refine (hExt.preimage_coord σ).exists_append.of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq, ParamConicProgram.mem_asmOutputSet_iff]
  have hcomp_split : ∀ y : Fin (n + m) → ℝ,
      (fun i : Fin q ↦ (Fin.append z y ∘ σ) (Fin.castAdd ((n + m) + q) i)) =
        fun i ↦ z (Fin.castAdd q i) := fun y ↦ funext fun i ↦ by simp [σ, Fin.append_left]
  have hcomp_right : ∀ y : Fin (n + m) → ℝ,
      (fun j : Fin ((n + m) + q) ↦ (Fin.append z y ∘ σ) (Fin.natAdd q j)) =
        Fin.append y (fun k : Fin q ↦ z (Fin.natAdd q k)) := fun y ↦ funext fun j ↦ by
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simp [σ, Fin.append_right, Fin.append_left]
    · simp [σ, Fin.append_left, Fin.append_right]
  have hext_eq : ∀ y : Fin (n + m) → ℝ,
      (extToFin n m q).symm (fun j ↦ (Fin.append z y ∘ σ) (Fin.natAdd q j)) =
        WithLp.toLp 2 ((jointToFin n m).symm y,
          (euclToFin q).symm (fun k ↦ z (Fin.natAdd q k))) := fun y ↦ by
    rw [hcomp_right y, extToFin_symm_append]
  simp_rw [hcomp_split, hext_eq]
  simp only [asmExtSet, Set.mem_ofPred_eq, WithLp.toLp_fst, WithLp.toLp_snd]
  constructor
  · rintro ⟨y, hpd, hu⟩
    exact ⟨((jointToFin n m).symm y).fst, ((jointToFin n m).symm y).snd,
      by simpa only [← toJoint_def, toJoint_fst_snd] using hpd, hu⟩
  · rintro ⟨x, lam, hpd, hu⟩
    refine ⟨jointToFin n m (toJoint x lam), ?_, ?_⟩
    · simpa only [ContinuousLinearEquiv.symm_apply_apply, toJoint_def] using hpd
    · simpa only [ContinuousLinearEquiv.symm_apply_apply, toJoint_fst, toJoint_snd] using hu

/-- Definable Castaing representation of primal-dual KKT solutions (Lemma A.5,
`paper.tex:1103–1110`, `[Pauwels 2023, Lemma 9]`): under `StandingAssumptions`, there exists a
sequence of definable primal-dual selections `(xSeq ℓ, lamSeq ℓ)` into `P.primalDualSol D_F`
whose ASM outputs are pointwise dense in `P.asmOutputSet D_F θ` for every parameter `θ`. -/
theorem exists_definable_castaing_primalDualSol {n q m : ℕ}
    {P : ParamConicProgram n q m} {O : Real.OMinimalStructure}
    {D_F : JointSpace n q → Set (JointSpace n q)}
    (h : StandingAssumptions P O D_F) :
    ∃ (xSeq : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin n))
      (lamSeq : ℕ → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin m)),
      (∀ ℓ : ℕ, IsDefinableMapIn O (euclToFin q) (euclToFin n) (xSeq ℓ)) ∧
      (∀ ℓ : ℕ, IsDefinableMapIn O (euclToFin q) (euclToFin m) (lamSeq ℓ)) ∧
      (∀ (ℓ : ℕ) (θ : EuclideanSpace ℝ (Fin q)),
        WithLp.toLp 2 (xSeq ℓ θ, lamSeq ℓ θ) ∈ P.primalDualSol D_F θ) ∧
      ∀ θ : EuclideanSpace ℝ (Fin q),
        P.asmOutputSet D_F θ = _root_.closure (⋃ ℓ : ℕ,
          {u : EuclideanSpace ℝ (Fin q) |
            toJoint (0 : EuclideanSpace ℝ (Fin n)) u ∈
              _root_.convexHull ℝ (D_F (toJoint (xSeq ℓ θ) θ)) +
                ({(fderiv ℝ P.conC (toJoint (xSeq ℓ θ) θ)).adjoint (lamSeq ℓ θ)} :
                  Set (JointSpace n q))}) := by
  have hs := standingAssumptions_iff.mp h
  have hF_cons := isPaperConservativeField_iff.mp hs.1
  have hExt_def := isDefinableSetValuedIn_asmExtSet h
  have hExt_ne : ∀ θ : EuclideanSpace ℝ (Fin q), (asmExtSet P D_F θ).Nonempty := fun θ ↦ by
    obtain ⟨u, hu⟩ := nonempty_asmOutputSet_of_standingAssumptions h θ
    rw [ParamConicProgram.mem_asmOutputSet_iff] at hu
    obtain ⟨x, lam, hpd, hu_mem⟩ := hu
    exact ⟨WithLp.toLp 2 (WithLp.toLp 2 (x, lam), u), hpd, hu_mem⟩
  have hcl_pd := hasClosedGraph_primalDualSol hF_cons.1.continuous hF_cons.2.1 hF_cons.2.2.1
    hF_cons.2.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2.2.1
  have hbdd_pd := isLocallyBoundedMap_primalDualSol hF_cons.2.1 hs.2.2.2.1
    hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
  have hbdd_asm := isLocallyBoundedMap_asmOutputSet h
  have hcl_asm := hasClosedGraph_asmOutputSet h
  have hcl_conv : IsClosed {p : JointSpace n q × JointSpace n q |
      p.2 ∈ _root_.convexHull ℝ (D_F p.1)} :=
    hasClosedGraphMap_iff.mp (hF_cons.2.2.1.convexHull hF_cons.2.1 hF_cons.2.2.2.1)
  have hadj_cont : Continuous (fun z : JointSpace n q ↦ (fderiv ℝ P.conC z).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp (hs.2.2.2.1.continuous_fderiv one_ne_zero)
  have hExt_cpt : ∀ θ : EuclideanSpace ℝ (Fin q), IsCompact (asmExtSet P D_F θ) := by
    intro θ
    have hcl_1 : IsClosed {z : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) |
        z.fst ∈ P.primalDualSol D_F θ} :=
      (hasClosedGraphMap_isClosed_apply hcl_pd θ).preimage (fstExtCLM n m q).continuous
    let Φ : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) →
        JointSpace n q × JointSpace n q :=
      fun z ↦ (toJoint z.fst.fst θ,
        toJoint (0 : EuclideanSpace ℝ (Fin n)) z.snd -
          (fderiv ℝ P.conC (toJoint z.fst.fst θ)).adjoint z.fst.snd)
    have hΦ_cont : Continuous Φ := by
      have hxθ : Continuous (fun z : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) ↦
          toJoint z.fst.fst θ) :=
        continuous_toJoint.comp
          (((fstJointCLM n m).continuous.comp (fstExtCLM n m q).continuous).prodMk
            continuous_const)
      have h0u : Continuous (fun z : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) ↦
          toJoint (0 : EuclideanSpace ℝ (Fin n)) z.snd) :=
        continuous_toJoint.comp (continuous_const.prodMk (sndExtCLM n m q).continuous)
      have hadj_z : Continuous (fun z : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) ↦
          (fderiv ℝ P.conC (toJoint z.fst.fst θ)).adjoint z.fst.snd) :=
        isBoundedBilinearMap_apply.continuous.comp ((hadj_cont.comp hxθ).prodMk
          ((sndJointCLM n m).continuous.comp (fstExtCLM n m q).continuous))
      exact hxθ.prodMk (h0u.sub hadj_z)
    have hcl_2 : IsClosed {z : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) |
        toJoint (0 : EuclideanSpace ℝ (Fin n)) z.snd ∈
          _root_.convexHull ℝ (D_F (toJoint z.fst.fst θ)) +
            ({(fderiv ℝ P.conC (toJoint z.fst.fst θ)).adjoint z.fst.snd} :
              Set (JointSpace n q))} := by
      have heq : {z : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) |
          toJoint (0 : EuclideanSpace ℝ (Fin n)) z.snd ∈
            _root_.convexHull ℝ (D_F (toJoint z.fst.fst θ)) +
              ({(fderiv ℝ P.conC (toJoint z.fst.fst θ)).adjoint z.fst.snd} :
                Set (JointSpace n q))} =
          Φ ⁻¹' {p : JointSpace n q × JointSpace n q | p.2 ∈ _root_.convexHull ℝ (D_F p.1)} := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Φ, mem_add_singleton_iff]
      rw [heq]
      exact hcl_conv.preimage hΦ_cont
    obtain ⟨U₁, hU₁, M₁, _, hM₁⟩ := isLocallyBoundedMap_iff.mp hbdd_pd θ
    obtain ⟨U₂, hU₂, M₂, _, hM₂⟩ := isLocallyBoundedMap_iff.mp hbdd_asm θ
    refine Metric.isCompact_of_isClosed_isBounded (hcl_1.inter hcl_2)
      ((Metric.isBounded_closedBall (x := (0 : _)) (r := M₁ + M₂)).subset fun z hz ↦ ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖z.fst‖ ≤ M₁ := hM₁ θ (mem_of_mem_nhds hU₁) z.fst hz.1
    have h2 : ‖z.snd‖ ≤ M₂ := by
      refine hM₂ θ (mem_of_mem_nhds hU₂) z.snd ?_
      rw [ParamConicProgram.mem_asmOutputSet_iff]
      exact ⟨z.fst.fst, z.fst.snd,
        by simpa only [← toJoint_def, toJoint_fst_snd] using hz.1, hz.2⟩
    have hsq := WithLp.prod_norm_sq_eq_of_L2 z
    nlinarith [norm_nonneg z, norm_nonneg z.fst, norm_nonneg z.snd]
  obtain ⟨V, hV_def, hV_mem, hV_dense⟩ :=
    exists_definable_castaing (euclToFin q) (extToFin n m q) hExt_def hExt_cpt hExt_ne
  let projX := (fstJointCLM n m).comp (fstExtCLM n m q)
  let projLam := (sndJointCLM n m).comp (fstExtCLM n m q)
  have hprojX : ∀ z : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)),
      projX z = z.fst.fst := fun _ ↦ rfl
  have hprojLam : ∀ z : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)),
      projLam z = z.fst.snd := fun _ ↦ rfl
  refine ⟨fun ℓ θ ↦ projX (V ℓ θ), fun ℓ θ ↦ projLam (V ℓ θ),
    fun ℓ ↦ (isDefinableMapIn_continuousLinearMap O (extToFin n m q) (euclToFin n) projX).comp
      (hV_def ℓ),
    fun ℓ ↦ (isDefinableMapIn_continuousLinearMap O (extToFin n m q) (euclToFin m) projLam).comp
      (hV_def ℓ),
    fun ℓ θ ↦ ?_, fun θ ↦ ?_⟩
  · simpa only [hprojX, hprojLam, ← toJoint_def, toJoint_fst_snd] using (hV_mem ℓ θ).1
  · apply Subset.antisymm
    · intro u hu
      rw [ParamConicProgram.mem_asmOutputSet_iff] at hu
      obtain ⟨x, lam, hpd, hu_mem⟩ := hu
      let w : WithLp 2 (JointSpace n m × EuclideanSpace ℝ (Fin q)) :=
        WithLp.toLp 2 (WithLp.toLp 2 (x, lam), u)
      have hw : w ∈ asmExtSet P D_F θ := ⟨hpd, hu_mem⟩
      rw [hV_dense θ, Metric.mem_closure_iff] at hw
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨_, ⟨ℓ, rfl⟩, hdist⟩ := hw ε hε
      refine ⟨(V ℓ θ).snd, Set.mem_iUnion.mpr ⟨ℓ, ?_⟩, ?_⟩
      · simpa only [Set.mem_ofPred_eq, hprojX, hprojLam] using (hV_mem ℓ θ).2
      · rw [dist_eq_norm] at hdist ⊢
        exact (WithLp.norm_snd_le (x := w - V ℓ θ)).trans_lt hdist
    · refine closure_minimal ?_ (hasClosedGraphMap_isClosed_apply hcl_asm θ)
      intro u hu
      obtain ⟨ℓ, huℓ⟩ := Set.mem_iUnion.mp hu
      rw [ParamConicProgram.mem_asmOutputSet_iff]
      refine ⟨projX (V ℓ θ), projLam (V ℓ θ), ?_, huℓ⟩
      simpa only [hprojX, hprojLam, ← toJoint_def, toJoint_fst_snd] using (hV_mem ℓ θ).1

end ConicDefinability

end Papers.arxiv_2603_26503
