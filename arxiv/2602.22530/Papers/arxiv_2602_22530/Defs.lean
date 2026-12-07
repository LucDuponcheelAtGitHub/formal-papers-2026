module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Stephen Fiske, "Dynamic Level
   Sets", arXiv:2602.22530 (v2), https://arxiv.org/abs/2602.22530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Computability.PartrecCode
public import Mathlib.Dynamics.Flow

/-!
# Core Definitions for Dynamic Level Sets (`arXiv:2602.22530v2`)

This module defines the shared structures, predicates, and basic `simp` / definitional APIs
for Sections 1–5 of Michael Stephen Fiske, *Dynamic Level Sets* (`arXiv:2602.22530v2`),
reusing canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Classical level sets and Osher–Sethian moving interfaces (Section 1)**:
  `levelSet` (aliasing `EuclideanGeometry.levelSet`), `sublevelSet`,
  `osherSethianZeroLevelSet`, `osherSethianMeanCurvature`,
  `SatisfiesOsherSethianEquation` (via right-hand derivative `derivWithin ... (Ici 0)` and
  `‖gradient ...‖`), `SatisfiesCurvatureOsherSethianEquation`, and `planarOsherSethianPhi`.
- **Self-modifiable discrete dynamical systems (Section 2, )**:
  `MetaCommand` (`keep`, `add`, `replace`, `delete`), `SelfModifiableDiscreteSystem`, and
  coupled `(state, ruleSet)` trajectories.
- **Active Element Machine boolean level sets (Section 3)**:
  `boolLevelSet` and `mem_boolLevelSet_iff` (Section 3 Minsky UTM $\eta_3$ definitions are
  formalized in `Papers.arxiv_2602_22530.MinskyAEM`).
- **Dynamic level set decompositions and block transforms (Sections 4–5,
  )**:
  `DynamicLevelSetDecomposition`, `DynamicLevelSetDecomposition.realization`,
  `DynamicLevelSetDecomposition.RealizesLogicalLevelSets`,
  `DynamicLevelSetDecomposition.physicalLevelSet`, `applyBlockTransform`,
  `invertBlockTransform`, `zeroIndexedBlock`, `oneIndexedBlock`, `flattenBlocks`,
  `oneIndexedFlattenBlocks`, `zeroIndexedBlockTransform`, `oneIndexedBlockTransform`.
-/

public section

namespace Papers.arxiv_2602_22530

open Set

/-! ### Section 1: Classical Level Sets and Osher–Sethian Moving Interfaces -/

section ClassicalAndOsherSethianDefs

variable {X : Type*}

/-- The classical level set $f^{-1}(c) = \{x \in X \mid f(x) = c\}$, reusing the canonical
carrier `EuclideanGeometry.levelSet`. -/
abbrev levelSet (f : X → ℝ) (c : ℝ) : Set X :=
  EuclideanGeometry.levelSet f c

lemma levelSet_def (f : X → ℝ) (c : ℝ) : levelSet f c = {x : X | f x = c} := by
  rfl

lemma mem_levelSet_iff {f : X → ℝ} {c : ℝ} {x : X} : x ∈ levelSet f c ↔ f x = c := by
  exact Iff.rfl

/-- The classical sublevel set $f^{-1}((-\infty, c]) = \{x \in X \mid f(x) \le c\}$. -/
def sublevelSet (f : X → ℝ) (c : ℝ) : Set X :=
  f ⁻¹' Iic c

lemma sublevelSet_def (f : X → ℝ) (c : ℝ) : sublevelSet f c = {x : X | f x ≤ c} := by
  rfl

@[simp]
lemma mem_sublevelSet_iff {f : X → ℝ} {c : ℝ} {x : X} : x ∈ sublevelSet f c ↔ f x ≤ c := by
  exact Iff.rfl

/-- The Osher–Sethian moving zero level set
$\Gamma(t) = \{x \in \mathbb{R}^n \mid \varphi(x, t) = 0\}$ at time $t \ge 0$. -/
abbrev osherSethianZeroLevelSet {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  levelSet (fun x ↦ φ x t) 0

lemma osherSethianZeroLevelSet_def {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    osherSethianZeroLevelSet φ t = levelSet (fun x ↦ φ x t) 0 := by
  rfl

lemma mem_osherSethianZeroLevelSet_iff {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ osherSethianZeroLevelSet φ t ↔ φ x t = 0 := by
  exact Iff.rfl

/-- Mean curvature
$\kappa(\varphi)(x, t) = \mathrm{div}(\nabla_x \varphi / \lVert \nabla_x \varphi \rVert)(x, t)$
of the level surface of $\varphi(\cdot, t)$ in $\mathbb{R}^n$ (using Lean's totalized
inverse when $\nabla_x \varphi = 0$). -/
noncomputable def osherSethianMeanCurvature {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  EuclideanGeometry.euclideanDiv
    (fun y ↦ (‖gradient (fun z ↦ φ z t) y‖)⁻¹ • gradient (fun z ↦ φ z t) y) x

lemma osherSethianMeanCurvature_def {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    osherSethianMeanCurvature φ x t =
      EuclideanGeometry.euclideanDiv
        (fun y ↦ (‖gradient (fun z ↦ φ z t) y‖)⁻¹ • gradient (fun z ↦ φ z t) y) x := by
  rfl

/-- A scalar field $\varphi : \mathbb{R}^n \times [0, \infty) \to \mathbb{R}$ satisfies the
Osher–Sethian Hamilton–Jacobi level-set evolution equation
$\frac{\partial \varphi}{\partial t}(x, t) + F(x, t)\,\lvert \nabla_x \varphi(x, t)\rvert = 0$
for all $x \in \mathbb{R}^n$ and $t \in [0, \infty)$, using the one-sided time derivative on
`Set.Ici 0` at $t = 0$ and the Euclidean gradient `gradient`. -/
def SatisfiesOsherSethianEquation {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
    DifferentiableWithinAt ℝ (fun τ ↦ φ x τ) (Ici 0) t ∧
    DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
    derivWithin (fun τ ↦ φ x τ) (Ici 0) t +
      F x t * ‖gradient (fun y ↦ φ y t) x‖ = 0

lemma satisfiesOsherSethianEquation_def {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    SatisfiesOsherSethianEquation φ F =
      (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
        DifferentiableWithinAt ℝ (fun τ ↦ φ x τ) (Ici 0) t ∧
        DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
        derivWithin (fun τ ↦ φ x τ) (Ici 0) t +
          F x t * ‖gradient (fun y ↦ φ y t) x‖ = 0) := by
  rfl

lemma satisfiesOsherSethianEquation_iff {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    SatisfiesOsherSethianEquation φ F ↔
      ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
        DifferentiableWithinAt ℝ (fun τ ↦ φ x τ) (Ici 0) t ∧
        DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
        derivWithin (fun τ ↦ φ x τ) (Ici 0) t +
          F x t * ‖gradient (fun y ↦ φ y t) x‖ = 0 := by
  exact Iff.rfl

/-- Curvature-dependent Osher–Sethian level-set equation
$\frac{\partial \varphi}{\partial t} + F(\kappa)\,\lvert \nabla \varphi \rvert = 0$, where the
normal front speed `speed : ℝ → ℝ` is a function of the level-surface curvature
$\kappa = \mathrm{osherSethianMeanCurvature}\,\varphi$. -/
def SatisfiesCurvatureOsherSethianEquation {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (speed : ℝ → ℝ) : Prop :=
  SatisfiesOsherSethianEquation φ (fun x t ↦ speed (osherSethianMeanCurvature φ x t))

lemma satisfiesCurvatureOsherSethianEquation_def {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (speed : ℝ → ℝ) :
    SatisfiesCurvatureOsherSethianEquation φ speed =
      SatisfiesOsherSethianEquation φ
        (fun x t ↦ speed (osherSethianMeanCurvature φ x t)) := by
  rfl

/-- Canonical planar Osher–Sethian traveling-front function
$\varphi(x, t) = \langle u, x \rangle - c t$ determined by unit direction $u \in \mathbb{R}^n$
($\lVert u \rVert = 1$) and constant speed $c \in \mathbb{R}$. -/
noncomputable def planarOsherSethianPhi {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  inner ℝ u x - c * t

lemma planarOsherSethianPhi_def {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    planarOsherSethianPhi u c = fun x t ↦ inner ℝ u x - c * t := by
  rfl

@[simp]
lemma planarOsherSethianPhi_apply {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    planarOsherSethianPhi u c x t = inner ℝ u x - c * t := by
  rfl

end ClassicalAndOsherSethianDefs

/-! ### Section 2: Meta-Commands and Self-Modifiable Discrete Dynamical Systems -/

section SelfModifiabilityDefs

/-- Elementary rule-modification meta-commands of a self-modifiable dynamical system
(Section 2, `ms.tex`, lines 256–264): keep the rule set unchanged, add a new rule, replace an
existing rule with a new rule, or delete a rule. -/
inductive MetaCommand (R : Type*) where
  | keep
  | add (r : R)
  | replace (old new : R)
  | delete (r : R)
  deriving DecidableEq

/-- Action of a `MetaCommand R` on a finite active rule collection `Finset R`. -/
def MetaCommand.apply {R : Type*} [DecidableEq R] : MetaCommand R → Finset R → Finset R
  | .keep, rs => rs
  | .add r, rs => insert r rs
  | .replace old new, rs => if old ∈ rs then insert new (rs.erase old) else rs
  | .delete r, rs => rs.erase r

@[simp]
lemma MetaCommand.apply_keep {R : Type*} [DecidableEq R] (rs : Finset R) :
    (MetaCommand.keep : MetaCommand R).apply rs = rs := by
  rfl

@[simp]
lemma MetaCommand.apply_add {R : Type*} [DecidableEq R] (r : R) (rs : Finset R) :
    (MetaCommand.add r).apply rs = insert r rs := by
  rfl

@[simp]
lemma MetaCommand.apply_replace {R : Type*} [DecidableEq R] (old new : R) (rs : Finset R) :
    (MetaCommand.replace old new).apply rs =
      if old ∈ rs then insert new (rs.erase old) else rs := by
  rfl

@[simp]
lemma MetaCommand.apply_delete {R : Type*} [DecidableEq R] (r : R) (rs : Finset R) :
    (MetaCommand.delete r).apply rs = rs.erase r := by
  rfl

/-- A self-modifiable discrete dynamical system on state space `X` governed by a finite active
collection of rules `rs : Finset R`, with meta-commands reacting to the active rule set,
current state, and external event input `E` (Section 2, ). -/
@[ext]
structure SelfModifiableDiscreteSystem (X R E : Type*) [DecidableEq R] where
  /-- Step map induced by the active rule collection `rs : Finset R`. -/
  applyRules : Finset R → X → X
  /-- Meta-command reconfiguring the rule collection from `(rs, x, e)`. -/
  metaCommand : Finset R → X → E → MetaCommand R

/-- One coupled `(state, ruleSet)` step of a self-modifiable discrete system driven by event
stream `ξ : ℕ → E`. -/
def SelfModifiableDiscreteSystem.stepConfig {X R E : Type*} [DecidableEq R]
    (sys : SelfModifiableDiscreteSystem X R E) (ξ : ℕ → E) (j : ℕ)
    (cfg : X × Finset R) : X × Finset R :=
  let rs' := (sys.metaCommand cfg.2 cfg.1 (ξ j)).apply cfg.2
  (sys.applyRules rs' cfg.1, rs')

lemma SelfModifiableDiscreteSystem.stepConfig_def {X R E : Type*} [DecidableEq R]
    (sys : SelfModifiableDiscreteSystem X R E) (ξ : ℕ → E) (j : ℕ)
    (cfg : X × Finset R) :
    sys.stepConfig ξ j cfg =
      let rs' := (sys.metaCommand cfg.2 cfg.1 (ξ j)).apply cfg.2
      (sys.applyRules rs' cfg.1, rs') := by
  rfl

/-- Coupled `(state, ruleSet)` trajectory of a self-modifiable discrete system starting from
`(x₀, rs₀)` under external event sequence `ξ : ℕ → E`. -/
def SelfModifiableDiscreteSystem.trajectory {X R E : Type*} [DecidableEq R]
    (sys : SelfModifiableDiscreteSystem X R E) (ξ : ℕ → E)
    (x₀ : X) (rs₀ : Finset R) : ℕ → X × Finset R
  | 0 => (x₀, rs₀)
  | j + 1 => sys.stepConfig ξ j (sys.trajectory ξ x₀ rs₀ j)

@[simp]
lemma SelfModifiableDiscreteSystem.trajectory_zero {X R E : Type*} [DecidableEq R]
    (sys : SelfModifiableDiscreteSystem X R E) (ξ : ℕ → E)
    (x₀ : X) (rs₀ : Finset R) :
    sys.trajectory ξ x₀ rs₀ 0 = (x₀, rs₀) := by
  rfl

@[simp]
lemma SelfModifiableDiscreteSystem.trajectory_succ {X R E : Type*} [DecidableEq R]
    (sys : SelfModifiableDiscreteSystem X R E) (ξ : ℕ → E)
    (x₀ : X) (rs₀ : Finset R) (j : ℕ) :
    sys.trajectory ξ x₀ rs₀ (j + 1) = sys.stepConfig ξ j (sys.trajectory ξ x₀ rs₀ j) := by
  rfl

/-- Time-dependent state transition map `k ↦ sys.applyRules rs_{k+1}` induced along the
trajectory starting from `(x₀, rs₀)`. -/
def SelfModifiableDiscreteSystem.inducedStepMap {X R E : Type*} [DecidableEq R]
    (sys : SelfModifiableDiscreteSystem X R E) (ξ : ℕ → E)
    (x₀ : X) (rs₀ : Finset R) (k : ℕ) (x : X) : X :=
  sys.applyRules (sys.trajectory ξ x₀ rs₀ (k + 1)).2 x

lemma SelfModifiableDiscreteSystem.inducedStepMap_def {X R E : Type*} [DecidableEq R]
    (sys : SelfModifiableDiscreteSystem X R E) (ξ : ℕ → E)
    (x₀ : X) (rs₀ : Finset R) (k : ℕ) (x : X) :
    sys.inducedStepMap ξ x₀ rs₀ k x =
      sys.applyRules (sys.trajectory ξ x₀ rs₀ (k + 1)).2 x := by
  rfl

end SelfModifiabilityDefs

/-! ### Section 3: Active Element Machine Boolean Level Sets and Minsky UTM $\eta_3$ -/

section ActiveElementMachineDefs

/-- The boolean level set $f^{-1}\{b\} = \{x \in X \mid f(x) = b\}$ of `f : X → Bool`. -/
def boolLevelSet {X : Type*} (f : X → Bool) (b : Bool) : Set X :=
  f ⁻¹' {b}

lemma boolLevelSet_def {X : Type*} (f : X → Bool) (b : Bool) :
    boolLevelSet f b = {x : X | f x = b} := by
  rfl

@[simp]
lemma mem_boolLevelSet_iff {X : Type*} {f : X → Bool} {b : Bool} {x : X} :
    x ∈ boolLevelSet f b ↔ f x = b := by
  exact Iff.rfl

end ActiveElementMachineDefs

/-! ### Sections 4–5: Dynamic Level Set Decompositions and Block Transformations -/

section DynamicLevelSetDefs

variable {S : Type*} {n : ℕ}

/-- Pointwise application `j ↦ B (h j) (ω j)` of a state-indexed family of invertible boolean
functions `{B_s}_{s ∈ S}` along `h : ℕ → S` and `ω : ℕ → (Fin n → Bool)`. -/
def applyBlockTransform
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (ω : ℕ → (Fin n → Bool)) (j : ℕ) : Fin n → Bool :=
  B (h j) (ω j)

lemma applyBlockTransform_def
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (ω : ℕ → (Fin n → Bool)) :
    applyBlockTransform B h ω = fun j ↦ B (h j) (ω j) := by
  rfl

@[simp]
lemma applyBlockTransform_apply
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (ω : ℕ → (Fin n → Bool)) (j : ℕ) :
    applyBlockTransform B h ω j = B (h j) (ω j) := by
  rfl

/-- Pointwise inverse application `j ↦ (B (h j)).symm (r j)`. -/
def invertBlockTransform
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (r : ℕ → (Fin n → Bool)) (j : ℕ) : Fin n → Bool :=
  (B (h j)).symm (r j)

lemma invertBlockTransform_def
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (r : ℕ → (Fin n → Bool)) :
    invertBlockTransform B h r = fun j ↦ (B (h j)).symm (r j) := by
  rfl

@[simp]
lemma invertBlockTransform_apply
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (r : ℕ → (Fin n → Bool)) (j : ℕ) :
    invertBlockTransform B h r j = (B (h j)).symm (r j) := by
  rfl

/-- A **dynamic level set decomposition** (Definition 4.1, ) of a
fixed boolean function $f : X \to \{0, 1\}$ consists of invertible boolean maps
$\{B_s\}_{s \in S}$ on $\{0, 1\}^n$, an incomputable sequence $\omega : \mathbb{N} \to \{0, 1\}^n$,
and a computable state-selection sequence $h : \mathbb{N} \to S$. -/
structure DynamicLevelSetDecomposition (X S : Type*) [Primcodable S] (n : ℕ) where
  /-- Fixed boolean function $f : X \to \mathrm{Bool}$ defining the invariant logical level sets. -/
  f : X → Bool
  /-- State-indexed family of invertible boolean maps $\{B_s\}_{s \in S}$ on $\{0, 1\}^n$. -/
  B : S → ((Fin n → Bool) ≃ (Fin n → Bool))
  /-- Underlying Turing-incomputable $n$-bit input sequence $\omega : \mathbb{N} \to \{0, 1\}^n$. -/
  ω : ℕ → (Fin n → Bool)
  /-- Witness that $\omega$ is Turing incomputable. -/
  not_computable_ω : ¬ Computable ω
  /-- Computable state-selection trace $h : \mathbb{N} \to S$. -/
  h : ℕ → S
  /-- Witness that $h$ is Turing computable. -/
  computable_h : Computable h

namespace DynamicLevelSetDecomposition

variable {X S : Type*} [Primcodable S] {n : ℕ}

/-- Step-$j$ physical encoding `B (h j) (ω j) ∈ {0, 1}^n`. -/
def realization (D : DynamicLevelSetDecomposition X S n) (j : ℕ) : Fin n → Bool :=
  D.B (D.h j) (D.ω j)

lemma realization_def (D : DynamicLevelSetDecomposition X S n) :
    D.realization = applyBlockTransform D.B D.h D.ω := by
  rfl

@[simp]
lemma realization_apply (D : DynamicLevelSetDecomposition X S n) (j : ℕ) :
    D.realization j = D.B (D.h j) (D.ω j) := by
  rfl

/-- Condition that a physical evaluation circuit `evalPhys : S → (Fin n → Bool) → X → Bool`
faithfully realizes `D.f` at every step `j` using state `D.h j` and encoding
`D.realization j`. -/
def RealizesLogicalLevelSets (D : DynamicLevelSetDecomposition X S n)
    (evalPhys : S → (Fin n → Bool) → X → Bool) : Prop :=
  ∀ (j : ℕ) (x : X), evalPhys (D.h j) (D.realization j) x = D.f x

lemma realizesLogicalLevelSets_def (D : DynamicLevelSetDecomposition X S n)
    (evalPhys : S → (Fin n → Bool) → X → Bool) :
    D.RealizesLogicalLevelSets evalPhys =
      (∀ (j : ℕ) (x : X), evalPhys (D.h j) (D.realization j) x = D.f x) := by
  rfl

lemma realizesLogicalLevelSets_iff {D : DynamicLevelSetDecomposition X S n}
    {evalPhys : S → (Fin n → Bool) → X → Bool} :
    D.RealizesLogicalLevelSets evalPhys ↔
      ∀ (j : ℕ) (x : X), evalPhys (D.h j) (D.realization j) x = D.f x := by
  exact Iff.rfl

/-- The `b`-level set computed by physical circuit `evalPhys` at step `j` under
`(D.h j, D.realization j)`. -/
def physicalLevelSet (D : DynamicLevelSetDecomposition X S n)
    (evalPhys : S → (Fin n → Bool) → X → Bool) (j : ℕ) (b : Bool) : Set X :=
  boolLevelSet (evalPhys (D.h j) (D.realization j)) b

lemma physicalLevelSet_def (D : DynamicLevelSetDecomposition X S n)
    (evalPhys : S → (Fin n → Bool) → X → Bool) (j : ℕ) (b : Bool) :
    D.physicalLevelSet evalPhys j b =
      {x : X | evalPhys (D.h j) (D.realization j) x = b} := by
  rfl

@[simp]
lemma mem_physicalLevelSet_iff {D : DynamicLevelSetDecomposition X S n}
    {evalPhys : S → (Fin n → Bool) → X → Bool} {j : ℕ} {b : Bool} {x : X} :
    x ∈ D.physicalLevelSet evalPhys j b ↔
      evalPhys (D.h j) (D.realization j) x = b := by
  exact Iff.rfl

end DynamicLevelSetDecomposition

/-- 0-indexed $j$-th $n$-bit block `(φ (j * n), ..., φ (j * n + n - 1))`. -/
def zeroIndexedBlock (n : ℕ) (φ : ℕ → Bool) (j : ℕ) : Fin n → Bool :=
  fun i ↦ φ (j * n + i.1)

/-- 1-indexed $j$-th $n$-bit block `(φ (j * n + 1), ..., φ ((j + 1) * n))` (`ms.tex`,
line 383). -/
def oneIndexedBlock (n : ℕ) (φ : ℕ → Bool) (j : ℕ) : Fin n → Bool :=
  fun i ↦ φ (j * n + (i.1 + 1))

lemma zeroIndexedBlock_def (n : ℕ) (φ : ℕ → Bool) :
    zeroIndexedBlock n φ = fun j i ↦ φ (j * n + i.1) := by
  rfl

lemma oneIndexedBlock_def (n : ℕ) (φ : ℕ → Bool) :
    oneIndexedBlock n φ = fun j i ↦ φ (j * n + (i.1 + 1)) := by
  rfl

@[simp]
lemma zeroIndexedBlock_apply (n : ℕ) (φ : ℕ → Bool) (j : ℕ) (i : Fin n) :
    zeroIndexedBlock n φ j i = φ (j * n + i.1) := by
  rfl

@[simp]
lemma oneIndexedBlock_apply (n : ℕ) (φ : ℕ → Bool) (j : ℕ) (i : Fin n) :
    oneIndexedBlock n φ j i = φ (j * n + (i.1 + 1)) := by
  rfl

/-- Flattens a sequence of $n$-bit blocks `ω : ℕ → (Fin n → Bool)` ($n > 0$) into a 0-indexed
boolean stream. -/
def flattenBlocks (n : ℕ) [NeZero n] (ω : ℕ → (Fin n → Bool)) (t : ℕ) : Bool :=
  ω (t / n) ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩

lemma flattenBlocks_def (n : ℕ) [NeZero n] (ω : ℕ → (Fin n → Bool)) :
    flattenBlocks n ω = fun t ↦ ω (t / n) ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩ := by
  rfl

@[simp]
lemma flattenBlocks_apply (n : ℕ) [NeZero n] (ω : ℕ → (Fin n → Bool)) (t : ℕ) :
    flattenBlocks n ω t = ω (t / n) ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩ := by
  rfl

/-- Flattens a sequence of $n$-bit blocks `ω : ℕ → (Fin n → Bool)` ($n > 0$) into a 1-indexed
boolean stream with initial bit `b₀` at index `0`. -/
def oneIndexedFlattenBlocks (n : ℕ) [NeZero n] (b₀ : Bool)
    (ω : ℕ → (Fin n → Bool)) : ℕ → Bool
  | 0 => b₀
  | k + 1 => ω (k / n) ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩

@[simp]
lemma oneIndexedFlattenBlocks_zero (n : ℕ) [NeZero n] (b₀ : Bool)
    (ω : ℕ → (Fin n → Bool)) :
    oneIndexedFlattenBlocks n b₀ ω 0 = b₀ := by
  rfl

@[simp]
lemma oneIndexedFlattenBlocks_succ (n : ℕ) [NeZero n] (b₀ : Bool)
    (ω : ℕ → (Fin n → Bool)) (k : ℕ) :
    oneIndexedFlattenBlocks n b₀ ω (k + 1) =
      ω (k / n) ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ := by
  rfl

/-- Explicit 1-indexed blockwise transform `g` satisfying `g 0 = φ 0` and
`oneIndexedBlock n g j = B (h j) (oneIndexedBlock n φ j)`. -/
def oneIndexedBlockTransform {S : Type*} {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (φ : ℕ → Bool) : ℕ → Bool :=
  oneIndexedFlattenBlocks n (φ 0) (applyBlockTransform B h (oneIndexedBlock n φ))

lemma oneIndexedBlockTransform_def {S : Type*} {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (φ : ℕ → Bool) :
    oneIndexedBlockTransform B h φ =
      oneIndexedFlattenBlocks n (φ 0) (applyBlockTransform B h (oneIndexedBlock n φ)) := by
  rfl

/-- Explicit 0-indexed blockwise transform `g` satisfying
`zeroIndexedBlock n g j = B (h j) (zeroIndexedBlock n φ j)`. -/
def zeroIndexedBlockTransform {S : Type*} {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (φ : ℕ → Bool) : ℕ → Bool :=
  flattenBlocks n (applyBlockTransform B h (zeroIndexedBlock n φ))

lemma zeroIndexedBlockTransform_def {S : Type*} {n : ℕ} [NeZero n]
    (B : S → ((Fin n → Bool) ≃ (Fin n → Bool)))
    (h : ℕ → S) (φ : ℕ → Bool) :
    zeroIndexedBlockTransform B h φ =
      flattenBlocks n (applyBlockTransform B h (zeroIndexedBlock n φ)) := by
  rfl

/-- Flattened observable firing bitstream of a `DynamicLevelSetDecomposition` ($n > 0$). -/
def DynamicLevelSetDecomposition.flattenedRealization {X S : Type*} [Primcodable S]
    {n : ℕ} [NeZero n] (D : DynamicLevelSetDecomposition X S n) : ℕ → Bool :=
  flattenBlocks n D.realization

lemma DynamicLevelSetDecomposition.flattenedRealization_def {X S : Type*} [Primcodable S]
    {n : ℕ} [NeZero n] (D : DynamicLevelSetDecomposition X S n) :
    D.flattenedRealization = flattenBlocks n D.realization := by
  rfl

end DynamicLevelSetDefs

end Papers.arxiv_2602_22530
