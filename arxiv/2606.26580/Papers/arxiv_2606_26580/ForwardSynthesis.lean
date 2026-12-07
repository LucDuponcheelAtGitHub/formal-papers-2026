module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjun Yoo, "Graph-Based ECG Synthesis
   with Activation-Consistency Certification and Diagnostics-Aware Morphology Curation",
   arXiv:2606.26580, https://arxiv.org/abs/2606.26580v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Heart Graph, Volume-Conductor Forward Pipeline, and Solver Backends

This module formalizes under standard Lean axioms the anatomical heart-torso forward
electrocardiogram (ECG) synthesis pipeline and the two transmembrane solver backends (`ET` and
`RE`) on finite resistor networks:

1. **Unified heart graph and quasi-static extracellular recovery**: anatomical tissue compartments
   (`CardiacTissue`), shared propagation and bulk extracellular networks (`HeartGraph`), Fredholm
   solvability of `L_cond φ_e = - L_prop V_m` (`exists_isExtracellularPotential`), and gauge
   uniqueness up to a constant reference (`exists_const_eq_of_isExtracellularPotential`,
   `existsUnique_grounded_extracellularPotential`).
2. **Torso volume-conductor block forward problem**: Laplacian blocks (`torsoBlockUU`,
   `torsoBlockUK`) on `U ⊕ K`, exact block decomposition (`laplacianLin_sumElim_inl`), Dirichlet
   energy identity, strict positive-definiteness and bijectivity under boundary groundedness
   (`IsBoundaryGrounded`, `ker_torsoBlockUU_eq_bot`, `bijective_torsoBlockUU`), unique linear
   solver `solveTorsoPotential`, constant preservation, and the discrete maximum/minimum principle
   (`solveTorsoPotential_bounds`).
3. **Standard 12-lead ECG projection and end-to-end gauge invariance**: nine body-surface
   electrodes (`TorsoElectrode`), Wilson central terminal (`wilsonCentralTerminal`), standard
   12-lead map (`standard12Lead`), Einthoven's law, Goldberger's zero-sum law, reference-shift
   invariance, gauge invariance across extracellular solutions
   (`standard12Lead_solveTorsoPotential_eq_of_isExtracellularPotential`), and `forwardEcgLin`.
4. **Eikonal-template (`ET`) and reaction-eikonal (`RE`) backends**: template-shifted fields
   (`etTransmembrane`), edge-averaged conductivity (`averagedConductivity`), myocardial-restricted
   pseudo-diffusion network (`myocardialNetwork`), local ionic dynamics (`LocalIonicModel`,
   `alievPanfilovIonicModel`), decoupled reduction at `κ = 0` (`reVoltageRHS_zero_kappa`),
   exclusion of conduction-system and atrial nodes (`reVoltageRHS_nonMyocardial`), and charge
   conservation with Dirichlet energy dissipation (`sum_myocardialPseudoDiffusion_eq_zero`,
   `myocardialPseudoDiffusion_dissipation`).
5. **Non-degenerate anatomical instantiation**: a connected 13-compartment cardiac network
   (`canonicalHeartGraph`) coupled to a two-layer boundary-grounded torso network
   (`canonicalTorsoNetwork`) carrying all nine surface electrodes (`canonicalForwardEcgLin`).

## Main declarations

- `Papers.arxiv_2606_26580.CardiacTissue`, `Papers.arxiv_2606_26580.HeartGraph`,
  `Papers.arxiv_2606_26580.IsExtracellularPotential`,
  `Papers.arxiv_2606_26580.exists_isExtracellularPotential`,
  `Papers.arxiv_2606_26580.exists_const_eq_of_isExtracellularPotential`,
  `Papers.arxiv_2606_26580.existsUnique_grounded_extracellularPotential`
- `Papers.arxiv_2606_26580.torsoBlockUU`, `Papers.arxiv_2606_26580.torsoBlockUK`,
  `Papers.arxiv_2606_26580.IsTorsoPotential`, `Papers.arxiv_2606_26580.IsBoundaryGrounded`,
  `Papers.arxiv_2606_26580.ker_torsoBlockUU_eq_bot`,
  `Papers.arxiv_2606_26580.bijective_torsoBlockUU`,
  `Papers.arxiv_2606_26580.solveTorsoPotential`,
  `Papers.arxiv_2606_26580.solveTorsoPotential_bounds`
- `Papers.arxiv_2606_26580.TorsoElectrode`, `Papers.arxiv_2606_26580.Lead12`,
  `Papers.arxiv_2606_26580.wilsonCentralTerminal`, `Papers.arxiv_2606_26580.standard12Lead`,
  `Papers.arxiv_2606_26580.standard12Lead_solveTorsoPotential_eq_of_isExtracellularPotential`,
  `Papers.arxiv_2606_26580.forwardEcgLin`
- `Papers.arxiv_2606_26580.etTransmembrane`, `Papers.arxiv_2606_26580.averagedConductivity`,
  `Papers.arxiv_2606_26580.myocardialNetwork`, `Papers.arxiv_2606_26580.LocalIonicModel`,
  `Papers.arxiv_2606_26580.alievPanfilovIonicModel`, `Papers.arxiv_2606_26580.reVoltageRHS`,
  `Papers.arxiv_2606_26580.reGatingRHS`, `Papers.arxiv_2606_26580.IsRETrajectory`,
  `Papers.arxiv_2606_26580.reVoltageRHS_zero_kappa`,
  `Papers.arxiv_2606_26580.reVoltageRHS_nonMyocardial`,
  `Papers.arxiv_2606_26580.sum_myocardialPseudoDiffusion_eq_zero`,
  `Papers.arxiv_2606_26580.myocardialPseudoDiffusion_dissipation`
- `Papers.arxiv_2606_26580.canonicalHeartGraph`,
  `Papers.arxiv_2606_26580.canonicalTorsoNetwork`,
  `Papers.arxiv_2606_26580.canonicalForwardEcgLin`

## Source correspondence

- Section 2.1 (`sec:heart_graph`), Eq. (1) (`eq:phi_e`), Eq. (2) (`eq:torso_forward`): unified
  heart graph, quasi-static extracellular potential equation, torso block forward equation, and
  standard 12-lead ECG projection.
- Section 2.3 (`sec:solvers`), Eq. (8) (`eq:et`), Eq. (9) (`eq:re`): Eikonal-template (`ET`) and
  adopted reaction-eikonal (`RE`) transmembrane solver backends.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_26580

/-! ### 1. Anatomical Tissue Classification and Unified Heart Graph -/

/-- Anatomical cardiac tissue compartments on the unified heart graph, comprising the specialized
conduction system, dual-layer right/left atria, and dual-layer right/left ventricles. -/
inductive CardiacTissue : Type
  | sinoatrial | rightAtrialEndo | rightAtrialEpi | leftAtrialEndo | leftAtrialEpi
  | atrioventricular | hisBundle | purkinjeLeft | purkinjeRight
  | rvEndo | rvEpi | lvEndo | lvEpi
  deriving DecidableEq, Repr

instance : Inhabited CardiacTissue := ⟨.sinoatrial⟩

instance : Fintype CardiacTissue where
  elems := {.sinoatrial, .rightAtrialEndo, .rightAtrialEpi, .leftAtrialEndo, .leftAtrialEpi,
    .atrioventricular, .hisBundle, .purkinjeLeft, .purkinjeRight, .rvEndo, .rvEpi, .lvEndo, .lvEpi}
  complete x := by cases x <;> simp

namespace CardiacTissue

/-- Predicate identifying dual-layer right and left atrial tissues. -/
@[expose, simp, grind =]
def isAtrial : CardiacTissue → Prop
  | .rightAtrialEndo | .rightAtrialEpi | .leftAtrialEndo | .leftAtrialEpi => True
  | _ => False

/-- Predicate identifying dual-layer right and left ventricular tissues. -/
@[expose, simp, grind =]
def isVentricular : CardiacTissue → Prop
  | .rvEndo | .rvEpi | .lvEndo | .lvEpi => True
  | _ => False

/-- Predicate identifying ventricular myocardial tissues coupled by reaction-eikonal
pseudo-diffusion (excluding conduction-system and atrial tissues). -/
@[expose, simp, grind =]
def isMyocardial : CardiacTissue → Prop
  | .rvEndo | .rvEpi | .lvEndo | .lvEpi => True
  | _ => False

/-- Predicate identifying specialized cardiac conduction-system tissues. -/
@[expose, simp, grind =]
def isConductionSystem : CardiacTissue → Prop
  | .sinoatrial | .atrioventricular | .hisBundle | .purkinjeLeft | .purkinjeRight => True
  | _ => False

instance (t : CardiacTissue) : Decidable t.isAtrial := by
  cases t <;> unfold isAtrial <;> infer_instance

instance (t : CardiacTissue) : Decidable t.isVentricular := by
  cases t <;> unfold isVentricular <;> infer_instance

instance (t : CardiacTissue) : Decidable t.isMyocardial := by
  cases t <;> unfold isMyocardial <;> infer_instance

instance (t : CardiacTissue) : Decidable t.isConductionSystem := by
  cases t <;> unfold isConductionSystem <;> infer_instance

/-- Ventricular tissues coincide with the myocardial pseudo-diffusion tissue class. -/
theorem isMyocardial_iff_isVentricular (t : CardiacTissue) : t.isMyocardial ↔ t.isVentricular := by
  cases t <;> simp

/-- Non-myocardial cardiac tissues are precisely the conduction-system and atrial tissues. -/
theorem not_isMyocardial_iff (t : CardiacTissue) :
    ¬ t.isMyocardial ↔ t.isConductionSystem ∨ t.isAtrial := by cases t <;> simp

/-- Every conduction-system tissue is excluded from myocardial pseudo-diffusion. -/
theorem not_isMyocardial_of_isConductionSystem {t : CardiacTissue} (ht : t.isConductionSystem) :
    ¬ t.isMyocardial := (not_isMyocardial_iff t).mpr (Or.inl ht)

/-- Every atrial tissue is excluded from myocardial pseudo-diffusion. -/
theorem not_isMyocardial_of_isAtrial {t : CardiacTissue} (ht : t.isAtrial) :
    ¬ t.isMyocardial := (not_isMyocardial_iff t).mpr (Or.inr ht)

/-- Conduction-system, atrial, and ventricular myocardial classes partition `CardiacTissue`. -/
theorem trichotomy (t : CardiacTissue) : t.isConductionSystem ∨ t.isAtrial ∨ t.isMyocardial := by
  cases t <;> simp

end CardiacTissue

/-- Unified cardiac substrate on `V`, bundling tissue labels, activation sources, the propagation
network (`propNet`), and the extracellular bulk network (`condNet`) on a shared support graph. -/
@[ext]
structure HeartGraph (V : Type*) where
  /-- Anatomical tissue label assigned to each vertex. -/
  tissue : V → CardiacTissue
  /-- Initial pacemaker / stimulus source vertices. -/
  sources : Set V
  /-- Propagation resistor network generating the intracellular Laplacian `L_prop`. -/
  propNet : ElectricalNetwork.ResistorNetwork V
  /-- Bulk resistor network generating the extracellular Laplacian `L_cond`. -/
  condNet : ElectricalNetwork.ResistorNetwork V
  /-- Both conductivity operators have the same underlying anatomical support graph. -/
  supportGraph_eq : condNet.supportGraph = propNet.supportGraph

namespace HeartGraph

/-- The shared underlying simple graph of a `HeartGraph`. -/
@[expose]
def graph {V : Type*} (H : HeartGraph V) : SimpleGraph V := H.propNet.supportGraph

theorem graph_def {V : Type*} (H : HeartGraph V) : H.graph = H.propNet.supportGraph := by rfl

@[simp, grind =]
theorem propNet_supportGraph {V : Type*} (H : HeartGraph V) :
    H.propNet.supportGraph = H.graph := by rfl

@[simp, grind =]
theorem condNet_supportGraph {V : Type*} (H : HeartGraph V) :
    H.condNet.supportGraph = H.graph := H.supportGraph_eq

/-- Connectivity of `condNet` is equivalent to connectivity of `propNet`. -/
theorem condNet_connected_iff_propNet_connected {V : Type*} (H : HeartGraph V) :
    H.condNet.Connected ↔ H.propNet.Connected := by
  rw [ElectricalNetwork.ResistorNetwork.connected_iff,
    ElectricalNetwork.ResistorNetwork.connected_iff, H.supportGraph_eq]

end HeartGraph

/-! ### 2. Quasi-Static Cardiac Extracellular Potential Recovery -/

section HeartForward

variable {V : Type*} [Fintype V]

/-- Quasi-static cardiac forward balance `L_cond φ_e = - L_prop V_m` relating the extracellular
potential `φe` to the transmembrane potential `Vm` on a finite heart graph `H`. -/
def IsExtracellularPotential (H : HeartGraph V) (Vm φe : V → ℝ) : Prop :=
  H.condNet.laplacianLin φe = -H.propNet.laplacianLin Vm

theorem isExtracellularPotential_def (H : HeartGraph V) (Vm φe : V → ℝ) :
    IsExtracellularPotential H Vm φe ↔
      H.condNet.laplacianLin φe = -H.propNet.laplacianLin Vm := by rfl

@[simp, grind =]
theorem isExtracellularPotential_iff (H : HeartGraph V) (Vm φe : V → ℝ) :
    IsExtracellularPotential H Vm φe ↔
      ∀ i : V, H.condNet.netCurrent φe i = -H.propNet.netCurrent Vm i := by
  rw [isExtracellularPotential_def, funext_iff]; rfl

/-- Shifting an extracellular solution by any spatial constant preserves the quasi-static balance.
-/
theorem IsExtracellularPotential.add_const {H : HeartGraph V} {Vm φe : V → ℝ}
    (h : IsExtracellularPotential H Vm φe) (c : ℝ) :
    IsExtracellularPotential H Vm (fun i ↦ φe i + c) := by
  rw [isExtracellularPotential_iff] at h ⊢
  exact fun i ↦ (H.condNet.netCurrent_add_const φe c i).trans (h i)

/-- Spatially constant transmembrane and extracellular potentials satisfy the quasi-static balance.
-/
theorem isExtracellularPotential_const (H : HeartGraph V) (c d : ℝ) :
    IsExtracellularPotential H (fun _ ↦ c) (fun _ ↦ d) := by simp

/-- Superposition of extracellular solutions under addition of transmembrane fields. -/
theorem IsExtracellularPotential.add {H : HeartGraph V} {Vm₁ Vm₂ φ₁ φ₂ : V → ℝ}
    (h₁ : IsExtracellularPotential H Vm₁ φ₁) (h₂ : IsExtracellularPotential H Vm₂ φ₂) :
    IsExtracellularPotential H (Vm₁ + Vm₂) (φ₁ + φ₂) := by
  rw [isExtracellularPotential_def] at h₁ h₂ ⊢; rw [map_add, map_add, h₁, h₂, neg_add]

/-- Scalar homogeneity of extracellular solutions. -/
theorem IsExtracellularPotential.smul {H : HeartGraph V} {Vm φe : V → ℝ}
    (h : IsExtracellularPotential H Vm φe) (a : ℝ) :
    IsExtracellularPotential H (a • Vm) (a • φe) := by
  rw [isExtracellularPotential_def] at h ⊢; rw [map_smul, map_smul, h, smul_neg]

/-- Existence of a cardiac extracellular potential `φe` for **every** transmembrane field `Vm` on
a finite heart graph `H`, via shared-support Fredholm orthogonality against `ker L_cond`. -/
theorem exists_isExtracellularPotential (H : HeartGraph V) (Vm : V → ℝ) :
    ∃ φe : V → ℝ, IsExtracellularPotential H Vm φe := by
  simp only [isExtracellularPotential_iff]
  rw [H.condNet.exists_netCurrent_eq_iff]
  intro ψ hψ
  have hreach : ∀ x y : V, H.propNet.supportGraph.Reachable x y → ψ x = ψ y := by
    rw [← H.supportGraph_eq]
    exact (H.condNet.netCurrent_eq_zero_iff_forall_reachable ψ).mp hψ
  have hψ_prop : ∀ x : V, H.propNet.netCurrent ψ x = 0 :=
    (H.propNet.netCurrent_eq_zero_iff_forall_reachable ψ).mpr hreach
  calc
    ∑ x : V, ψ x * (-H.propNet.netCurrent Vm x)
        = -(∑ x : V, Vm x * H.propNet.netCurrent ψ x) := by
          simp_rw [mul_neg, Finset.sum_neg_distrib, H.propNet.sum_mul_netCurrent_comm]
    _ = 0 := by simp_rw [hψ_prop, mul_zero, Finset.sum_const_zero, neg_zero]

/-- Gauge uniqueness on a connected heart graph: any two solutions `φ₁, φ₂` of
`IsExtracellularPotential H Vm` differ by a spatially constant reference potential. -/
theorem exists_const_eq_of_isExtracellularPotential {H : HeartGraph V}
    (hconn : H.condNet.Connected) {Vm φ₁ φ₂ : V → ℝ}
    (h₁ : IsExtracellularPotential H Vm φ₁) (h₂ : IsExtracellularPotential H Vm φ₂) :
    ∃ c : ℝ, ∀ i : V, φ₁ i = φ₂ i + c := by
  rw [isExtracellularPotential_def] at h₁ h₂
  have hker : ∀ i : V, H.condNet.netCurrent (φ₁ - φ₂) i = 0 := fun i ↦ by
    change H.condNet.laplacianLin (φ₁ - φ₂) i = 0; rw [map_sub, h₁, h₂, sub_self]; rfl
  obtain ⟨c, hc⟩ := (H.condNet.netCurrent_eq_zero_iff_const_of_connected hconn (φ₁ - φ₂)).mp hker
  exact ⟨c, fun i ↦ by have hi := hc i; simp only [Pi.sub_apply] at hi; linarith⟩

/-- Gauge characterization relative to a particular extracellular solution `φ₀`. -/
theorem isExtracellularPotential_iff_sub_const {H : HeartGraph V} (hconn : H.condNet.Connected)
    {Vm φ₀ : V → ℝ} (h₀ : IsExtracellularPotential H Vm φ₀) (φ : V → ℝ) :
    IsExtracellularPotential H Vm φ ↔ ∃ c : ℝ, ∀ i : V, φ i - φ₀ i = c := by
  refine ⟨fun hφ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_const_eq_of_isExtracellularPotential hconn hφ h₀
    exact ⟨c, fun i ↦ by linarith [hc i]⟩
  · rw [show φ = fun i ↦ φ₀ i + c from funext fun i ↦ by linarith [hc i]]; exact h₀.add_const c

/-- Grounded existence and uniqueness on a connected heart graph: for every `Vm` and ground vertex
`v₀ : V`, there exists a unique solution `φe` with `φe v₀ = 0`. -/
theorem existsUnique_grounded_extracellularPotential {H : HeartGraph V}
    (hconn : H.condNet.Connected) (Vm : V → ℝ) (v₀ : V) :
    ∃! φe : V → ℝ, IsExtracellularPotential H Vm φe ∧ φe v₀ = 0 := by
  obtain ⟨φ₀, hφ₀⟩ := exists_isExtracellularPotential H Vm
  have hshift : IsExtracellularPotential H Vm (fun i ↦ φ₀ i - φ₀ v₀) := by
    simpa only [sub_eq_add_neg] using hφ₀.add_const (-φ₀ v₀)
  refine ⟨fun i ↦ φ₀ i - φ₀ v₀, ⟨hshift, sub_self _⟩, fun ψ ⟨hψ, hψ₀⟩ ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_const_eq_of_isExtracellularPotential hconn hψ hshift
  have hc0 : c = 0 := by have hv := hc v₀; linarith [sub_self (φ₀ v₀)]
  ext i; linarith [hc i]

private noncomputable def groundedExtracellularLin (H : HeartGraph V)
    (hconn : H.condNet.Connected) (v₀ : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun Vm := (existsUnique_grounded_extracellularPotential hconn Vm v₀).choose
  map_add' Vm₁ Vm₂ := by
    let φ₁ := (existsUnique_grounded_extracellularPotential hconn Vm₁ v₀).choose
    let φ₂ := (existsUnique_grounded_extracellularPotential hconn Vm₂ v₀).choose
    have h₁ : IsExtracellularPotential H Vm₁ φ₁ ∧ φ₁ v₀ = 0 :=
      (existsUnique_grounded_extracellularPotential hconn Vm₁ v₀).choose_spec.1
    have h₂ : IsExtracellularPotential H Vm₂ φ₂ ∧ φ₂ v₀ = 0 :=
      (existsUnique_grounded_extracellularPotential hconn Vm₂ v₀).choose_spec.1
    have hv₀ : (φ₁ + φ₂) v₀ = 0 := by change φ₁ v₀ + φ₂ v₀ = 0; rw [h₁.2, h₂.2, add_zero]
    exact ((existsUnique_grounded_extracellularPotential hconn (Vm₁ + Vm₂) v₀).choose_spec.2
      (φ₁ + φ₂) ⟨h₁.1.add h₂.1, hv₀⟩).symm
  map_smul' a Vm := by
    let φ := (existsUnique_grounded_extracellularPotential hconn Vm v₀).choose
    have h : IsExtracellularPotential H Vm φ ∧ φ v₀ = 0 :=
      (existsUnique_grounded_extracellularPotential hconn Vm v₀).choose_spec.1
    have hv₀ : (a • φ) v₀ = 0 := by change a * φ v₀ = 0; rw [h.2, mul_zero]
    simp only [RingHom.id_apply]
    exact ((existsUnique_grounded_extracellularPotential hconn (a • Vm) v₀).choose_spec.2
      (a • φ) ⟨h.1.smul a, hv₀⟩).symm

private theorem isExtracellularPotential_groundedExtracellularLin (H : HeartGraph V)
    (hconn : H.condNet.Connected) (v₀ : V) (Vm : V → ℝ) :
    IsExtracellularPotential H Vm (groundedExtracellularLin H hconn v₀ Vm) :=
  (existsUnique_grounded_extracellularPotential hconn Vm v₀).choose_spec.1.1

end HeartForward

/-! ### 3. Torso Volume-Conductor Block Forward Equation -/

private def sumElimLeftLin (U K : Type*) : (U → ℝ) →ₗ[ℝ] (U ⊕ K → ℝ) where
  toFun uT := Sum.elim uT (0 : K → ℝ)
  map_add' u₁ u₂ := by ext (u | k) <;> simp
  map_smul' a uT := by ext (u | k) <;> simp

private def sumElimRightLin (U K : Type*) : (K → ℝ) →ₗ[ℝ] (U ⊕ K → ℝ) where
  toFun φK := Sum.elim (0 : U → ℝ) φK
  map_add' φ₁ φ₂ := by ext (u | k) <;> simp
  map_smul' a φK := by ext (u | k) <;> simp

private def sumRestrictLeftLin (U K : Type*) : (U ⊕ K → ℝ) →ₗ[ℝ] (U → ℝ) where
  toFun ψ u := ψ (Sum.inl u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Boundary groundedness: every unknown torso node `u : U` can reach at least one cardiac
boundary node `k : K` in `torsoNet.supportGraph`. -/
def IsBoundaryGrounded {U K : Type*}
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) : Prop :=
  ∀ u : U, ∃ k : K, torsoNet.supportGraph.Reachable (Sum.inl u) (Sum.inr k)

theorem isBoundaryGrounded_def {U K : Type*}
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) :
    IsBoundaryGrounded torsoNet ↔
      ∀ u : U, ∃ k : K, torsoNet.supportGraph.Reachable (Sum.inl u) (Sum.inr k) := by rfl

@[simp, grind =]
theorem isBoundaryGrounded_iff {U K : Type*}
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) :
    IsBoundaryGrounded torsoNet ↔
      ∀ u : U, ∃ k : K, torsoNet.supportGraph.Reachable (Sum.inl u) (Sum.inr k) := by rfl

section TorsoForward

variable {U K : Type*} [Fintype U] [Fintype K]

/-- Interior torso Laplacian block `L_UU : (U → ℝ) →ₗ[ℝ] (U → ℝ)` obtained by restricting the
coupled torso-boundary Laplacian on `U ⊕ K` to torso potentials vanishing on `K`. -/
def torsoBlockUU (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) :
    (U → ℝ) →ₗ[ℝ] (U → ℝ) :=
  sumRestrictLeftLin U K ∘ₗ torsoNet.laplacianLin ∘ₗ sumElimLeftLin U K

/-- Torso-to-boundary coupling Laplacian block `L_UK : (K → ℝ) →ₗ[ℝ] (U → ℝ)` obtained by
restricting the coupled Laplacian on `U ⊕ K` to boundary potentials supported on `K`. -/
def torsoBlockUK (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) :
    (K → ℝ) →ₗ[ℝ] (U → ℝ) :=
  sumRestrictLeftLin U K ∘ₗ torsoNet.laplacianLin ∘ₗ sumElimRightLin U K

/-- Explicit conductance expansion of the interior torso block `L_UU`. -/
@[simp, grind =]
theorem torsoBlockUU_apply (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (uT : U → ℝ) (u : U) :
    torsoBlockUU torsoNet uT u =
      (∑ u' : U, torsoNet.conductance (Sum.inl u) (Sum.inl u') * (uT u - uT u')) +
        (∑ k : K, torsoNet.conductance (Sum.inl u) (Sum.inr k)) * uT u := by
  change torsoNet.netCurrent (Sum.elim uT (0 : K → ℝ)) (Sum.inl u) = _
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_zero, Finset.sum_mul]

/-- Explicit conductance expansion of the cardiac-boundary coupling block `L_UK`. -/
@[simp, grind =]
theorem torsoBlockUK_apply (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (φK : K → ℝ) (u : U) :
    torsoBlockUK torsoNet φK u =
      -(∑ k : K, torsoNet.conductance (Sum.inl u) (Sum.inr k) * φK k) := by
  change torsoNet.netCurrent (Sum.elim (0 : U → ℝ) φK) (Sum.inl u) = _
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_self, mul_zero, Finset.sum_const_zero,
    zero_add, zero_sub, mul_neg, Finset.sum_neg_distrib]

/-- Exact block-Laplacian identity on `U ⊕ K`: at every unknown torso node `Sum.inl u`, the full
network Laplacian decomposes into `L_UU u_T + L_UK φ_K`. -/
theorem laplacianLin_sumElim_inl (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (uT : U → ℝ) (φK : K → ℝ) (u : U) :
    torsoNet.laplacianLin (Sum.elim uT φK) (Sum.inl u) =
      torsoBlockUU torsoNet uT u + torsoBlockUK torsoNet φK u := by
  have hdecomp : Sum.elim uT φK = Sum.elim uT (0 : K → ℝ) + Sum.elim (0 : U → ℝ) φK := by
    ext (u' | k') <;> simp
  rw [hdecomp, map_add]; rfl

/-- Torso forward balance `L_UU u_T = - L_UK φ_K` for the unknown torso potential `uT` induced by
cardiac boundary values `φK`. -/
def IsTorsoPotential (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (φK : K → ℝ) (uT : U → ℝ) : Prop :=
  torsoBlockUU torsoNet uT = -torsoBlockUK torsoNet φK

theorem isTorsoPotential_def (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (φK : K → ℝ) (uT : U → ℝ) :
    IsTorsoPotential torsoNet φK uT ↔
      torsoBlockUU torsoNet uT = -torsoBlockUK torsoNet φK := by rfl

@[simp, grind =]
theorem isTorsoPotential_iff (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (φK : K → ℝ) (uT : U → ℝ) :
    IsTorsoPotential torsoNet φK uT ↔
      ∀ u : U, torsoBlockUU torsoNet uT u = -torsoBlockUK torsoNet φK u := by
  rw [isTorsoPotential_def, funext_iff]; rfl

/-- `uT` solves `L_UU u_T = - L_UK φ_K` iff `Sum.elim uT φK` is harmonic on `Set.range Sum.inl`. -/
theorem isTorsoPotential_iff_isHarmonicOn (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (φK : K → ℝ) (uT : U → ℝ) :
    IsTorsoPotential torsoNet φK uT ↔
      torsoNet.IsHarmonicOn (Set.range Sum.inl) (Sum.elim uT φK) := by
  rw [isTorsoPotential_iff, ElectricalNetwork.ResistorNetwork.isHarmonicOn_iff]
  refine ⟨fun h x hx ↦ ?_, fun h u ↦ ?_⟩
  · rcases hx with ⟨u, rfl⟩
    change torsoNet.laplacianLin (Sum.elim uT φK) (Sum.inl u) = 0
    rw [laplacianLin_sumElim_inl, h u, neg_add_cancel]
  · have hu : torsoNet.laplacianLin (Sum.elim uT φK) (Sum.inl u) = 0 := h (Sum.inl u) ⟨u, rfl⟩
    rw [laplacianLin_sumElim_inl] at hu; linarith

/-- Quadratic Dirichlet energy identity for `torsoBlockUU` (always nonnegative). -/
theorem sum_mul_torsoBlockUU (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) (uT : U → ℝ) :
    ∑ u : U, uT u * torsoBlockUU torsoNet uT u =
      torsoNet.dirichletEnergy (Sum.elim uT (0 : K → ℝ)) := by
  rw [ElectricalNetwork.ResistorNetwork.dirichletEnergy_def,
    torsoNet.dirichletForm_eq_sum_mul_netCurrent, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- The quadratic form associated with `torsoBlockUU` is nonnegative. -/
theorem sum_mul_torsoBlockUU_nonneg (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (uT : U → ℝ) : 0 ≤ ∑ u : U, uT u * torsoBlockUU torsoNet uT u := by
  rw [sum_mul_torsoBlockUU]; exact torsoNet.dirichletEnergy_nonneg (Sum.elim uT (0 : K → ℝ))

/-- Under `IsBoundaryGrounded`, `torsoBlockUU` has trivial kernel. -/
theorem ker_torsoBlockUU_eq_bot {torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)}
    (hg : IsBoundaryGrounded torsoNet) :
    LinearMap.ker (torsoBlockUU torsoNet) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro uT huT; rw [LinearMap.mem_ker] at huT
  have henergy : torsoNet.dirichletEnergy (Sum.elim uT (0 : K → ℝ)) = 0 := by
    rw [← sum_mul_torsoBlockUU, huT]; simp
  have hconst :=
    (torsoNet.dirichletEnergy_eq_zero_iff_forall_reachable (Sum.elim uT (0 : K → ℝ))).mp henergy
  ext u; obtain ⟨k, hreach⟩ := hg u; simpa using hconst (Sum.inl u) (Sum.inr k) hreach

/-- Strict positive-definiteness of `torsoBlockUU` on nonzero torso fields. -/
theorem sum_mul_torsoBlockUU_pos_of_ne_zero {torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)}
    (hg : IsBoundaryGrounded torsoNet) {uT : U → ℝ} (huT : uT ≠ 0) :
    0 < ∑ u : U, uT u * torsoBlockUU torsoNet uT u := by
  refine lt_of_le_of_ne (sum_mul_torsoBlockUU_nonneg torsoNet uT) (fun h0 ↦ huT ?_)
  have henergy : torsoNet.dirichletEnergy (Sum.elim uT (0 : K → ℝ)) = 0 := by
    rw [← sum_mul_torsoBlockUU]; exact h0.symm
  have hconst :=
    (torsoNet.dirichletEnergy_eq_zero_iff_forall_reachable (Sum.elim uT (0 : K → ℝ))).mp henergy
  ext u; obtain ⟨k, hreach⟩ := hg u; simpa using hconst (Sum.inl u) (Sum.inr k) hreach

/-- On a finite boundary-grounded torso network, the interior block `L_UU` is bijective. -/
theorem bijective_torsoBlockUU {torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)}
    (hg : IsBoundaryGrounded torsoNet) :
    Function.Bijective (torsoBlockUU torsoNet) := by
  have hinj := LinearMap.ker_eq_bot.mp (ker_torsoBlockUU_eq_bot hg)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Existence and uniqueness of the torso potential `uT` solving `L_UU u_T = - L_UK φ_K`. -/
theorem existsUnique_isTorsoPotential {torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)}
    (hg : IsBoundaryGrounded torsoNet) (φK : K → ℝ) :
    ∃! uT : U → ℝ, IsTorsoPotential torsoNet φK uT :=
  (bijective_torsoBlockUU hg).existsUnique (-torsoBlockUK torsoNet φK)

/-- Linear Dirichlet-to-interior solver `(K → ℝ) →ₗ[ℝ] (U → ℝ)` mapping cardiac boundary
potentials `φK` to the unique torso potential solving `L_UU u_T = - L_UK φ_K`. -/
noncomputable def solveTorsoPotential (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (hg : IsBoundaryGrounded torsoNet) : (K → ℝ) →ₗ[ℝ] (U → ℝ) :=
  (LinearEquiv.ofBijective (torsoBlockUU torsoNet) (bijective_torsoBlockUU hg)).symm.toLinearMap
    ∘ₗ (-torsoBlockUK torsoNet)

/-- `solveTorsoPotential` satisfies the torso forward equation `L_UU u_T = - L_UK φ_K`. -/
theorem isTorsoPotential_solveTorsoPotential (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (hg : IsBoundaryGrounded torsoNet) (φK : K → ℝ) :
    IsTorsoPotential torsoNet φK (solveTorsoPotential torsoNet hg φK) := by
  rw [isTorsoPotential_def]
  exact (LinearEquiv.ofBijective (torsoBlockUU torsoNet)
    (bijective_torsoBlockUU hg)).apply_symm_apply (-torsoBlockUK torsoNet φK)

@[simp, grind =]
theorem torsoBlockUU_solveTorsoPotential (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (hg : IsBoundaryGrounded torsoNet) (φK : K → ℝ) :
    torsoBlockUU torsoNet (solveTorsoPotential torsoNet hg φK) = -torsoBlockUK torsoNet φK :=
  isTorsoPotential_solveTorsoPotential torsoNet hg φK

/-- Uniqueness characterization: any solution of `IsTorsoPotential` equals `solveTorsoPotential`. -/
theorem eq_solveTorsoPotential_of_isTorsoPotential
    {torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)}
    (hg : IsBoundaryGrounded torsoNet) {φK : K → ℝ} {uT : U → ℝ}
    (huT : IsTorsoPotential torsoNet φK uT) :
    uT = solveTorsoPotential torsoNet hg φK :=
  (existsUnique_isTorsoPotential hg φK).unique huT
    (isTorsoPotential_solveTorsoPotential torsoNet hg φK)

/-- Constant boundary potentials extend to the identical constant potential throughout the torso. -/
@[simp]
theorem solveTorsoPotential_const (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (hg : IsBoundaryGrounded torsoNet) (c : ℝ) :
    solveTorsoPotential torsoNet hg (fun _ ↦ c) = fun _ ↦ c := by
  symm; refine eq_solveTorsoPotential_of_isTorsoPotential hg ?_
  rw [isTorsoPotential_iff_isHarmonicOn, ElectricalNetwork.ResistorNetwork.isHarmonicOn_iff]
  intro x _
  have hconst : Sum.elim (fun _ : U ↦ c) (fun _ : K ↦ c) = fun _ : U ⊕ K ↦ c := by
    ext (u | k) <;> rfl
  rw [hconst, torsoNet.netCurrent_const]

/-- Shifting the cardiac boundary potential by `c` shifts the entire torso potential by `c`. -/
theorem solveTorsoPotential_add_const (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (hg : IsBoundaryGrounded torsoNet) (φK : K → ℝ) (c : ℝ) :
    solveTorsoPotential torsoNet hg (fun k ↦ φK k + c) =
      fun u ↦ solveTorsoPotential torsoNet hg φK u + c := by
  have hfun : (fun k ↦ φK k + c) = φK + fun _ ↦ c := rfl
  rw [hfun, map_add, solveTorsoPotential_const]; rfl

private lemma solveTorsoPotential_le_of_forall_le
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (hg : IsBoundaryGrounded torsoNet) (φK : K → ℝ) (M : ℝ) (hM : ∀ k : K, φK k ≤ M) :
    ∀ u : U, solveTorsoPotential torsoNet hg φK u ≤ M := by
  intro u
  let uT := solveTorsoPotential torsoNet hg φK
  let φ : U ⊕ K → ℝ := Sum.elim uT φK
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ uT ⟨u, Finset.mem_univ u⟩
  suffices hmax : uT u₀ ≤ M from le_trans (hu₀ u (Finset.mem_univ u)) hmax
  by_contra hlt; push Not at hlt
  have hφ_le : ∀ z : U ⊕ K, φ z ≤ uT u₀ := by
    rintro (u' | k')
    · exact hu₀ u' (Finset.mem_univ u')
    · exact le_of_lt (lt_of_le_of_lt (hM k') hlt)
  have hharm := (isTorsoPotential_iff_isHarmonicOn torsoNet φK uT).mp
    (isTorsoPotential_solveTorsoPotential torsoNet hg φK)
  have hstep : ∀ x y : U ⊕ K, torsoNet.supportGraph.Adj x y → φ x = uT u₀ → φ y = uT u₀ := by
    intro x y hadj hx
    rcases x with u₁ | k₁
    · have hnet : torsoNet.netCurrent φ (Sum.inl u₁) = 0 := hharm (Sum.inl u₁) ⟨u₁, rfl⟩
      rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply] at hnet
      have hnonneg : ∀ z ∈ (Finset.univ : Finset (U ⊕ K)),
          0 ≤ torsoNet.conductance (Sum.inl u₁) z * (φ (Sum.inl u₁) - φ z) := fun z _ ↦
        mul_nonneg (torsoNet.conductance_nonneg _ _) (by rw [hx]; linarith [hφ_le z])
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hnet y (Finset.mem_univ y)
      have hcpos : 0 < torsoNet.conductance (Sum.inl u₁) y := hadj
      linarith [(mul_eq_zero.mp hy0).resolve_left hcpos.ne']
    · exfalso; linarith [show φ (Sum.inr k₁) < uT u₀ from lt_of_le_of_lt (hM k₁) hlt]
  have hwalk : ∀ {x z : U ⊕ K}, torsoNet.supportGraph.Walk x z → φ x = uT u₀ → φ z = uT u₀ := by
    intro x z w; induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hx ↦ ih (hstep _ _ hadj hx)
  obtain ⟨k₀, ⟨w⟩⟩ := hg u₀
  linarith [hM k₀, show φK k₀ = uT u₀ from hwalk w rfl]

/-- **Discrete maximum and minimum principle** for the torso forward problem: if `φK` lies within
`[m, M]` on the cardiac boundary, then `solveTorsoPotential` lies within `[m, M]` everywhere. -/
theorem solveTorsoPotential_bounds (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (hg : IsBoundaryGrounded torsoNet) {φK : K → ℝ} {m M : ℝ}
    (hbounds : ∀ k : K, m ≤ φK k ∧ φK k ≤ M) (u : U) :
    m ≤ solveTorsoPotential torsoNet hg φK u ∧ solveTorsoPotential torsoNet hg φK u ≤ M := by
  refine ⟨?_, solveTorsoPotential_le_of_forall_le torsoNet hg φK M (fun k ↦ (hbounds k).2) u⟩
  have hneg := solveTorsoPotential_le_of_forall_le torsoNet hg (-φK) (-m)
    (fun k ↦ neg_le_neg (hbounds k).1) u
  rw [map_neg, Pi.neg_apply] at hneg; linarith

end TorsoForward

/-! ### 4. Standard 12-Lead ECG Projection and End-to-End Gauge Invariance -/

/-- The nine standard body-surface recording electrodes (`RA`, `LA`, `LL`, `V1`–`V6`). -/
inductive TorsoElectrode : Type
  | RA | LA | LL | V1 | V2 | V3 | V4 | V5 | V6
  deriving DecidableEq, Repr

instance : Inhabited TorsoElectrode := ⟨.RA⟩

instance : Fintype TorsoElectrode where
  elems := {.RA, .LA, .LL, .V1, .V2, .V3, .V4, .V5, .V6}
  complete e := by cases e <;> simp

/-- The twelve standard clinical ECG leads (`I`, `II`, `III`, `aVR`, `aVL`, `aVF`, `V1`–`V6`). -/
inductive Lead12 : Type
  | I | II | III | aVR | aVL | aVF | V1 | V2 | V3 | V4 | V5 | V6
  deriving DecidableEq, Repr

instance : Inhabited Lead12 := ⟨.I⟩

instance : Fintype Lead12 where
  elems := {.I, .II, .III, .aVR, .aVL, .aVF, .V1, .V2, .V3, .V4, .V5, .V6}
  complete l := by cases l <;> simp

/-- Wilson central terminal reference potential `(φ(RA) + φ(LA) + φ(LL)) / 3`. -/
noncomputable def wilsonCentralTerminal (φ : TorsoElectrode → ℝ) : ℝ :=
  (φ .RA + φ .LA + φ .LL) / 3

theorem wilsonCentralTerminal_def (φ : TorsoElectrode → ℝ) :
    wilsonCentralTerminal φ = (φ .RA + φ .LA + φ .LL) / 3 := by rfl

@[simp, grind =]
theorem wilsonCentralTerminal_apply (φ : TorsoElectrode → ℝ) :
    wilsonCentralTerminal φ = (φ .RA + φ .LA + φ .LL) / 3 := by rfl

/-- Shifting all surface electrodes by `c` shifts the Wilson central terminal by `c`. -/
theorem wilsonCentralTerminal_add_const (φ : TorsoElectrode → ℝ) (c : ℝ) :
    wilsonCentralTerminal (fun e ↦ φ e + c) = wilsonCentralTerminal φ + c := by
  simp only [wilsonCentralTerminal_apply]; ring

/-- Standard 12-lead ECG linear operator mapping nine body-surface electrode potentials to the
twelve clinical ECG leads. -/
noncomputable def standard12Lead : (TorsoElectrode → ℝ) →ₗ[ℝ] (Lead12 → ℝ) where
  toFun φ l :=
    match l with
    | .I => φ .LA - φ .RA | .II => φ .LL - φ .RA | .III => φ .LL - φ .LA
    | .aVR => φ .RA - (φ .LA + φ .LL) / 2 | .aVL => φ .LA - (φ .RA + φ .LL) / 2
    | .aVF => φ .LL - (φ .RA + φ .LA) / 2
    | .V1 => φ .V1 - wilsonCentralTerminal φ | .V2 => φ .V2 - wilsonCentralTerminal φ
    | .V3 => φ .V3 - wilsonCentralTerminal φ | .V4 => φ .V4 - wilsonCentralTerminal φ
    | .V5 => φ .V5 - wilsonCentralTerminal φ | .V6 => φ .V6 - wilsonCentralTerminal φ
  map_add' φ ψ := by
    ext l; cases l <;> simp only [Pi.add_apply, wilsonCentralTerminal_apply] <;> ring
  map_smul' a φ := by
    ext l; cases l <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, wilsonCentralTerminal_apply] <;> ring

@[simp, grind =]
theorem standard12Lead_apply (φ : TorsoElectrode → ℝ) (l : Lead12) :
    standard12Lead φ l =
      match l with
      | .I => φ .LA - φ .RA | .II => φ .LL - φ .RA | .III => φ .LL - φ .LA
      | .aVR => φ .RA - (φ .LA + φ .LL) / 2 | .aVL => φ .LA - (φ .RA + φ .LL) / 2
      | .aVF => φ .LL - (φ .RA + φ .LA) / 2
      | .V1 => φ .V1 - wilsonCentralTerminal φ | .V2 => φ .V2 - wilsonCentralTerminal φ
      | .V3 => φ .V3 - wilsonCentralTerminal φ | .V4 => φ .V4 - wilsonCentralTerminal φ
      | .V5 => φ .V5 - wilsonCentralTerminal φ | .V6 => φ .V6 - wilsonCentralTerminal φ := by rfl

/-- **Einthoven's law**: Lead `II` equals the sum of Lead `I` and Lead `III`. -/
theorem standard12Lead_einthoven (φ : TorsoElectrode → ℝ) :
    standard12Lead φ .II = standard12Lead φ .I + standard12Lead φ .III := by
  simp only [standard12Lead_apply]; ring

/-- **Goldberger's augmented-lead identity**: `aVR + aVL + aVF = 0`. -/
theorem standard12Lead_goldberger_sum (φ : TorsoElectrode → ℝ) :
    standard12Lead φ .aVR + standard12Lead φ .aVL + standard12Lead φ .aVF = 0 := by
  simp only [standard12Lead_apply]; ring

/-- Constant electrode potentials are annihilated by `standard12Lead`. -/
@[simp]
theorem standard12Lead_const (c : ℝ) : standard12Lead (fun _ ↦ c) = 0 := by
  ext l
  cases l <;> simp only [Pi.zero_apply, standard12Lead_apply, wilsonCentralTerminal_apply] <;> ring

/-- **Reference-potential shift invariance** of `standard12Lead`. -/
@[simp]
theorem standard12Lead_add_const (φ : TorsoElectrode → ℝ) (c : ℝ) :
    standard12Lead (fun e ↦ φ e + c) = standard12Lead φ := by
  have hfun : (fun e ↦ φ e + c) = φ + fun _ ↦ c := rfl
  rw [hfun, map_add, standard12Lead_const, add_zero]

section ForwardPipeline

variable {V U K : Type*} [Fintype V] [Fintype U] [Fintype K]

private noncomputable def ecgFromExtracellularLin (bdry : K → V)
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (hg : IsBoundaryGrounded torsoNet) (elec : TorsoElectrode → U) :
    (V → ℝ) →ₗ[ℝ] (Lead12 → ℝ) :=
  standard12Lead ∘ₗ LinearMap.funLeft ℝ ℝ elec ∘ₗ
    solveTorsoPotential torsoNet hg ∘ₗ LinearMap.funLeft ℝ ℝ bdry

/-- **End-to-end gauge invariance of the 12-lead ECG forward pipeline**: any two extracellular
solutions `φ₁, φ₂` of `IsExtracellularPotential H Vm` yield the exact same 12-lead ECG vector. -/
theorem standard12Lead_solveTorsoPotential_eq_of_isExtracellularPotential
    {H : HeartGraph V} (hconn : H.condNet.Connected) (bdry : K → V)
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) (hg : IsBoundaryGrounded torsoNet)
    (elec : TorsoElectrode → U) {Vm φ₁ φ₂ : V → ℝ}
    (h₁ : IsExtracellularPotential H Vm φ₁) (h₂ : IsExtracellularPotential H Vm φ₂) :
    standard12Lead ((solveTorsoPotential torsoNet hg (φ₁ ∘ bdry)) ∘ elec) =
      standard12Lead ((solveTorsoPotential torsoNet hg (φ₂ ∘ bdry)) ∘ elec) := by
  obtain ⟨c, hc⟩ := exists_const_eq_of_isExtracellularPotential hconn h₁ h₂
  have hbdry : φ₁ ∘ bdry = fun k ↦ (φ₂ ∘ bdry) k + c := funext fun k ↦ hc (bdry k)
  rw [hbdry, solveTorsoPotential_add_const]
  exact standard12Lead_add_const ((solveTorsoPotential torsoNet hg (φ₂ ∘ bdry)) ∘ elec) c

/-- Canonical gauge-invariant linear forward ECG operator `(V → ℝ) →ₗ[ℝ] (Lead12 → ℝ)` mapping a
cardiac transmembrane potential field `Vm` through `V_m → φ_e → u_T → 12-lead ECG`. -/
noncomputable def forwardEcgLin (H : HeartGraph V) (hconn : H.condNet.Connected)
    (bdry : K → V) (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K))
    (hg : IsBoundaryGrounded torsoNet) (elec : TorsoElectrode → U) :
    (V → ℝ) →ₗ[ℝ] (Lead12 → ℝ) :=
  ecgFromExtracellularLin bdry torsoNet hg elec ∘ₗ
    groundedExtracellularLin H hconn hconn.nonempty.some

/-- `forwardEcgLin` agrees with the 12-lead projection induced by **every** extracellular solution
`φe` of `IsExtracellularPotential H Vm φe`, independent of ground choice. -/
theorem forwardEcgLin_eq_of_isExtracellularPotential
    (H : HeartGraph V) (hconn : H.condNet.Connected) (bdry : K → V)
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) (hg : IsBoundaryGrounded torsoNet)
    (elec : TorsoElectrode → U) {Vm φe : V → ℝ} (hφe : IsExtracellularPotential H Vm φe) :
    forwardEcgLin H hconn bdry torsoNet hg elec Vm =
      standard12Lead ((solveTorsoPotential torsoNet hg (φe ∘ bdry)) ∘ elec) :=
  standard12Lead_solveTorsoPotential_eq_of_isExtracellularPotential hconn bdry torsoNet hg elec
    (isExtracellularPotential_groundedExtracellularLin H hconn hconn.nonempty.some Vm) hφe

/-- Spatially uniform transmembrane potentials produce an identically zero 12-lead ECG. -/
@[simp]
theorem forwardEcgLin_const (H : HeartGraph V) (hconn : H.condNet.Connected) (bdry : K → V)
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) (hg : IsBoundaryGrounded torsoNet)
    (elec : TorsoElectrode → U) (c : ℝ) :
    forwardEcgLin H hconn bdry torsoNet hg elec (fun _ ↦ c) = 0 := by
  rw [forwardEcgLin_eq_of_isExtracellularPotential H hconn bdry torsoNet hg elec
    (isExtracellularPotential_const H c 0)]
  have hcomp : (fun _ : V ↦ (0 : ℝ)) ∘ bdry = fun _ : K ↦ 0 := rfl
  rw [hcomp, solveTorsoPotential_const]; exact standard12Lead_const 0

/-- Adding a spatially constant offset to `Vm` leaves the resulting 12-lead ECG unchanged. -/
@[simp]
theorem forwardEcgLin_add_const (H : HeartGraph V) (hconn : H.condNet.Connected) (bdry : K → V)
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) (hg : IsBoundaryGrounded torsoNet)
    (elec : TorsoElectrode → U) (Vm : V → ℝ) (c : ℝ) :
    forwardEcgLin H hconn bdry torsoNet hg elec (fun i ↦ Vm i + c) =
      forwardEcgLin H hconn bdry torsoNet hg elec Vm := by
  have hfun : (fun i ↦ Vm i + c) = Vm + fun _ ↦ c := rfl
  rw [hfun, map_add, forwardEcgLin_const, add_zero]

end ForwardPipeline

/-! ### 5. Solver Backends: Eikonal-Template (`ET`) and Reaction-Eikonal (`RE`) -/

/-- Eikonal-template (`ET`) transmembrane potential `V_m(i, t) = A(t - T_i)`. -/
def etTransmembrane {V : Type*} (A : ℝ → ℝ) (T : V → ℝ) (i : V) (t : ℝ) : ℝ := A (t - T i)

theorem etTransmembrane_def {V : Type*} (A : ℝ → ℝ) (T : V → ℝ) (i : V) (t : ℝ) :
    etTransmembrane A T i t = A (t - T i) := by rfl

@[simp, grind =]
theorem etTransmembrane_apply {V : Type*} (A : ℝ → ℝ) (T : V → ℝ) (i : V) (t : ℝ) :
    etTransmembrane A T i t = A (t - T i) := by rfl

/-- At the local activation instant `t = T i`, `etTransmembrane` evaluates to `A 0`. -/
theorem etTransmembrane_self {V : Type*} (A : ℝ → ℝ) (T : V → ℝ) (i : V) :
    etTransmembrane A T i (T i) = A 0 := by simp

/-- Time-shift equivariance of `etTransmembrane` under uniform activation-time shifts. -/
theorem etTransmembrane_shift_activation {V : Type*} (A : ℝ → ℝ) (T : V → ℝ) (τ : ℝ)
    (i : V) (t : ℝ) :
    etTransmembrane A (fun j ↦ T j + τ) i (t + τ) = etTransmembrane A T i t := by
  simp only [etTransmembrane_apply]; ring_nf

/-- Time-shift equivariance of the end-to-end `ET` 12-lead ECG trace. -/
theorem forwardEcgLin_etTransmembrane_shift {V U K : Type*} [Fintype V] [Fintype U] [Fintype K]
    (H : HeartGraph V) (hconn : H.condNet.Connected) (bdry : K → V)
    (torsoNet : ElectricalNetwork.ResistorNetwork (U ⊕ K)) (hg : IsBoundaryGrounded torsoNet)
    (elec : TorsoElectrode → U) (A : ℝ → ℝ) (T : V → ℝ) (τ t : ℝ) :
    forwardEcgLin H hconn bdry torsoNet hg elec
        (fun i ↦ etTransmembrane A (fun j ↦ T j + τ) i (t + τ)) =
      forwardEcgLin H hconn bdry torsoNet hg elec (fun i ↦ etTransmembrane A T i t) := by
  congr 1; ext i; exact etTransmembrane_shift_activation A T τ i t

/-- Edge-averaged intracellular conductivity `σ̄_{ij} = (σ_i + σ_j) / 2`. -/
noncomputable def averagedConductivity {V : Type*} (σ : V → ℝ) (i j : V) : ℝ := (σ i + σ j) / 2

theorem averagedConductivity_def {V : Type*} (σ : V → ℝ) (i j : V) :
    averagedConductivity σ i j = (σ i + σ j) / 2 := by rfl

@[simp, grind =]
theorem averagedConductivity_apply {V : Type*} (σ : V → ℝ) (i j : V) :
    averagedConductivity σ i j = (σ i + σ j) / 2 := by rfl

/-- `averagedConductivity` is symmetric in `(i, j)`. -/
theorem averagedConductivity_symm {V : Type*} (σ : V → ℝ) (i j : V) :
    averagedConductivity σ i j = averagedConductivity σ j i := by
  simp only [averagedConductivity_apply]; ring

/-- `averagedConductivity` is nonnegative when endpoint conductivities are nonnegative. -/
theorem averagedConductivity_nonneg {V : Type*} {σ : V → ℝ} {i j : V}
    (hi : 0 ≤ σ i) (hj : 0 ≤ σ j) : 0 ≤ averagedConductivity σ i j := by
  rw [averagedConductivity_apply]; linarith

/-- `averagedConductivity` is strictly positive when endpoint conductivities are positive. -/
theorem averagedConductivity_pos {V : Type*} {σ : V → ℝ} {i j : V}
    (hi : 0 < σ i) (hj : 0 < σ j) : 0 < averagedConductivity σ i j := by
  rw [averagedConductivity_apply]; linarith

private def IsMyocardialEdge {V : Type*} (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (i j : V) : Prop :=
  G.Adj i j ∧ (tissue i).isMyocardial ∧ (tissue j).isMyocardial

/-- Myocardial-restricted resistor network on `V`: active edges are restricted to adjacent
myocardial pairs `G.Adj i j ∧ (tissue i).isMyocardial ∧ (tissue j).isMyocardial` with conductance
`averagedConductivity σ i j`, excluding conduction-system and atrial pathways. -/
noncomputable def myocardialNetwork {V : Type*} (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (σ : V → ℝ) (hσ : ∀ i, 0 ≤ σ i) : ElectricalNetwork.ResistorNetwork V where
  conductance i j :=
    @ite ℝ (IsMyocardialEdge G tissue i j)
      (Classical.propDecidable _) (averagedConductivity σ i j) 0
  conductance_nonneg i j := by
    by_cases h : IsMyocardialEdge G tissue i j
    · simp [h]; linarith [hσ i, hσ j]
    · simp [h]
  conductance_symm i j := by
    have hsymm : IsMyocardialEdge G tissue i j ↔ IsMyocardialEdge G tissue j i :=
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
    by_cases h : IsMyocardialEdge G tissue i j
    · have h' : IsMyocardialEdge G tissue j i := hsymm.mp h; simp [h, h']; ring
    · have h' : ¬ IsMyocardialEdge G tissue j i := fun hj ↦ h (hsymm.mpr hj); simp [h, h']
  conductance_self i := by
    have h : ¬ IsMyocardialEdge G tissue i i := fun ⟨hadj, _⟩ ↦ G.loopless.irrefl i hadj
    simp [h]

theorem myocardialNetwork_conductance_of_adj_myocardial {V : Type*} (G : SimpleGraph V)
    (tissue : V → CardiacTissue) (σ : V → ℝ) (hσ : ∀ i, 0 ≤ σ i) {i j : V}
    (hadj : G.Adj i j) (hi : (tissue i).isMyocardial) (hj : (tissue j).isMyocardial) :
    (myocardialNetwork G tissue σ hσ).conductance i j = averagedConductivity σ i j := by
  have h : IsMyocardialEdge G tissue i j := ⟨hadj, hi, hj⟩; simp [myocardialNetwork, h]

theorem myocardialNetwork_conductance_of_not_isMyocardial_left {V : Type*} (G : SimpleGraph V)
    (tissue : V → CardiacTissue) (σ : V → ℝ) (hσ : ∀ i, 0 ≤ σ i) {i : V} (j : V)
    (hi : ¬ (tissue i).isMyocardial) :
    (myocardialNetwork G tissue σ hσ).conductance i j = 0 := by
  have h : ¬ IsMyocardialEdge G tissue i j := fun ⟨_, hi', _⟩ ↦ hi hi'; simp [myocardialNetwork, h]

/-- Every active edge of `myocardialNetwork` is an edge of the underlying cardiac graph `G`. -/
theorem myocardialNetwork_supportGraph_le {V : Type*} (G : SimpleGraph V)
    (tissue : V → CardiacTissue) (σ : V → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    (myocardialNetwork G tissue σ hσ).supportGraph ≤ G := by
  intro i j hadj; by_contra hnot
  have h : ¬ IsMyocardialEdge G tissue i j := fun ⟨hg, _⟩ ↦ hnot hg
  simp [ElectricalNetwork.ResistorNetwork.supportGraph_adj, myocardialNetwork, h] at hadj

/-- Node-local cardiac ionic model specifying the transmembrane ionic current `current V g` and
companion gating evolution rate `gating V g`. -/
@[ext]
structure LocalIonicModel where
  /-- Dimensionless local transmembrane ionic current `I_ion(V, g)`. -/
  current : ℝ → ℝ → ℝ
  /-- Local recovery/gating rate `h(V, g)`. -/
  gating : ℝ → ℝ → ℝ

/-- Two-variable Aliev-Panfilov cardiac ionic model with parameters `(k, a, b, ε₀, μ₁, μ₂)`:
`I_ion(V, g) = -k V (V - a) (V - 1) - V g` and
`h(V, g) = (ε₀ + μ₁ g / (V + μ₂)) (-g - k V (V - b - 1))`. -/
noncomputable def alievPanfilovIonicModel (k a b ε₀ μ₁ μ₂ : ℝ) : LocalIonicModel where
  current V g := -k * V * (V - a) * (V - 1) - V * g
  gating V g := (ε₀ + μ₁ * g / (V + μ₂)) * (-g - k * V * (V - b - 1))

@[simp, grind =]
theorem alievPanfilovIonicModel_current (k a b ε₀ μ₁ μ₂ V g : ℝ) :
    (alievPanfilovIonicModel k a b ε₀ μ₁ μ₂).current V g =
      -k * V * (V - a) * (V - 1) - V * g := by rfl

@[simp, grind =]
theorem alievPanfilovIonicModel_gating (k a b ε₀ μ₁ μ₂ V g : ℝ) :
    (alievPanfilovIonicModel k a b ε₀ μ₁ μ₂).gating V g =
      (ε₀ + μ₁ * g / (V + μ₂)) * (-g - k * V * (V - b - 1)) := by rfl

/-- Resting state `(V, g) = (0, 0)` has zero ionic current in `alievPanfilovIonicModel`. -/
theorem alievPanfilovIonicModel_current_zero (k a b ε₀ μ₁ μ₂ : ℝ) :
    (alievPanfilovIonicModel k a b ε₀ μ₁ μ₂).current 0 0 = 0 := by simp

/-- Resting state `(V, g) = (0, 0)` has zero gating rate in `alievPanfilovIonicModel`. -/
theorem alievPanfilovIonicModel_gating_zero (k a b ε₀ μ₁ μ₂ : ℝ) :
    (alievPanfilovIonicModel k a b ε₀ μ₁ μ₂).gating 0 0 = 0 := by simp

section ReactionEikonal

variable {V : Type*} [Fintype V]

/-- At any non-myocardial vertex (conduction-system or atrial), the myocardial pseudo-diffusion
Laplacian vanishes identically. -/
theorem myocardialNetwork_netCurrent_of_not_isMyocardial (G : SimpleGraph V)
    (tissue : V → CardiacTissue) (σ : V → ℝ) (hσ : ∀ i, 0 ≤ σ i) (Vfield : V → ℝ) {i : V}
    (hi : ¬ (tissue i).isMyocardial) :
    (myocardialNetwork G tissue σ hσ).netCurrent Vfield i = 0 := by
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [myocardialNetwork_conductance_of_not_isMyocardial_left G tissue σ hσ j hi, zero_mul]

/-- Right-hand side of the reaction-eikonal (`RE`) transmembrane voltage ODE at node `i`. -/
noncomputable def reVoltageRHS (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (ion : CardiacTissue → LocalIonicModel) (B : V → ℝ → ℝ → ℝ) (σ : V → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (κ : ℝ) (T : V → ℝ) (t : ℝ) (Vfield gField : V → ℝ) (i : V) : ℝ :=
  (ion (tissue i)).current (Vfield i) (gField i) + B i t (T i) -
    κ * (myocardialNetwork G tissue σ hσ).netCurrent Vfield i

/-- Right-hand side of the reaction-eikonal (`RE`) recovery gating ODE at node `i`. -/
def reGatingRHS {W : Type*} (tissue : W → CardiacTissue) (ion : CardiacTissue → LocalIonicModel)
    (Vfield gField : W → ℝ) (i : W) : ℝ :=
  (ion (tissue i)).gating (Vfield i) (gField i)

@[simp, grind =]
theorem reVoltageRHS_apply (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (ion : CardiacTissue → LocalIonicModel) (B : V → ℝ → ℝ → ℝ) (σ : V → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (κ : ℝ) (T : V → ℝ) (t : ℝ) (Vfield gField : V → ℝ) (i : V) :
    reVoltageRHS G tissue ion B σ hσ κ T t Vfield gField i =
      (ion (tissue i)).current (Vfield i) (gField i) + B i t (T i) -
        κ * (myocardialNetwork G tissue σ hσ).netCurrent Vfield i := by rfl

@[simp, grind =]
theorem reGatingRHS_apply {W : Type*} (tissue : W → CardiacTissue)
    (ion : CardiacTissue → LocalIonicModel) (Vfield gField : W → ℝ) (i : W) :
    reGatingRHS tissue ion Vfield gField i = (ion (tissue i)).gating (Vfield i) (gField i) := by
  rfl

/-- Classical differentiable solution trajectory `(Vtraj, gTraj)` of the coupled `RE` system. -/
def IsRETrajectory (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (ion : CardiacTissue → LocalIonicModel) (B : V → ℝ → ℝ → ℝ) (σ : V → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (κ : ℝ) (T : V → ℝ) (Vtraj gTraj : ℝ → V → ℝ) : Prop :=
  (∀ t : ℝ, ∀ i : V,
      HasDerivAt (fun s ↦ Vtraj s i)
        (reVoltageRHS G tissue ion B σ hσ κ T t (Vtraj t) (gTraj t) i) t) ∧
    ∀ t : ℝ, ∀ i : V,
      HasDerivAt (fun s ↦ gTraj s i) (reGatingRHS tissue ion (Vtraj t) (gTraj t) i) t

@[simp, grind =]
theorem isRETrajectory_iff (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (ion : CardiacTissue → LocalIonicModel) (B : V → ℝ → ℝ → ℝ) (σ : V → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (κ : ℝ) (T : V → ℝ) (Vtraj gTraj : ℝ → V → ℝ) :
    IsRETrajectory G tissue ion B σ hσ κ T Vtraj gTraj ↔
      (∀ t : ℝ, ∀ i : V,
          HasDerivAt (fun s ↦ Vtraj s i)
            (reVoltageRHS G tissue ion B σ hσ κ T t (Vtraj t) (gTraj t) i) t) ∧
        ∀ t : ℝ, ∀ i : V,
          HasDerivAt (fun s ↦ gTraj s i) (reGatingRHS tissue ion (Vtraj t) (gTraj t) i) t := by
  rfl

/-- At `κ = 0`, pseudo-diffusion vanishes and `reVoltageRHS` reduces to independent node-local
triggered dynamics. -/
theorem reVoltageRHS_zero_kappa (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (ion : CardiacTissue → LocalIonicModel) (B : V → ℝ → ℝ → ℝ) (σ : V → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (T : V → ℝ) (t : ℝ) (Vfield gField : V → ℝ) (i : V) :
    reVoltageRHS G tissue ion B σ hσ 0 T t Vfield gField i =
      (ion (tissue i)).current (Vfield i) (gField i) + B i t (T i) := by simp

/-- At any non-myocardial vertex (`¬ (tissue i).isMyocardial`, i.e., conduction-system and atrial
nodes), pseudo-diffusion vanishes for **all** `κ`, preserving the activation backbone. -/
theorem reVoltageRHS_nonMyocardial (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (ion : CardiacTissue → LocalIonicModel) (B : V → ℝ → ℝ → ℝ) (σ : V → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (κ : ℝ) (T : V → ℝ) (t : ℝ) (Vfield gField : V → ℝ) {i : V}
    (hi : ¬ (tissue i).isMyocardial) :
    reVoltageRHS G tissue ion B σ hσ κ T t Vfield gField i =
      (ion (tissue i)).current (Vfield i) (gField i) + B i t (T i) := by
  rw [reVoltageRHS_apply, myocardialNetwork_netCurrent_of_not_isMyocardial G tissue σ hσ Vfield hi,
    mul_zero, sub_zero]

/-- Specialization of `reVoltageRHS_nonMyocardial` to specialized conduction-system nodes. -/
theorem reVoltageRHS_of_isConductionSystem (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (ion : CardiacTissue → LocalIonicModel) (B : V → ℝ → ℝ → ℝ) (σ : V → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (κ : ℝ) (T : V → ℝ) (t : ℝ) (Vfield gField : V → ℝ) {i : V}
    (hi : (tissue i).isConductionSystem) :
    reVoltageRHS G tissue ion B σ hσ κ T t Vfield gField i =
      (ion (tissue i)).current (Vfield i) (gField i) + B i t (T i) :=
  reVoltageRHS_nonMyocardial G tissue ion B σ hσ κ T t Vfield gField
    (CardiacTissue.not_isMyocardial_of_isConductionSystem hi)

/-- Specialization of `reVoltageRHS_nonMyocardial` to atrial nodes. -/
theorem reVoltageRHS_of_isAtrial (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (ion : CardiacTissue → LocalIonicModel) (B : V → ℝ → ℝ → ℝ) (σ : V → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (κ : ℝ) (T : V → ℝ) (t : ℝ) (Vfield gField : V → ℝ) {i : V}
    (hi : (tissue i).isAtrial) :
    reVoltageRHS G tissue ion B σ hσ κ T t Vfield gField i =
      (ion (tissue i)).current (Vfield i) (gField i) + B i t (T i) :=
  reVoltageRHS_nonMyocardial G tissue ion B σ hσ κ T t Vfield gField
    (CardiacTissue.not_isMyocardial_of_isAtrial hi)

/-- Total myocardial pseudo-diffusion current summed across all cardiac vertices vanishes. -/
theorem sum_myocardialPseudoDiffusion_eq_zero (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (σ : V → ℝ) (hσ : ∀ i, 0 ≤ σ i) (κ : ℝ) (Vfield : V → ℝ) :
    ∑ i : V, (-κ * (myocardialNetwork G tissue σ hσ).netCurrent Vfield i) = 0 := by
  rw [← Finset.mul_sum, (myocardialNetwork G tissue σ hσ).sum_netCurrent_eq_zero, mul_zero]

/-- **Myocardial pseudo-diffusion smoothing / energy dissipation**: for `0 ≤ κ`, the myocardial
pseudo-diffusion operator equals `- κ` times Dirichlet energy and is nonpositive (`≤ 0`). -/
theorem myocardialPseudoDiffusion_dissipation (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (σ : V → ℝ) (hσ : ∀ i, 0 ≤ σ i) {κ : ℝ} (hκ : 0 ≤ κ) (Vfield : V → ℝ) :
    -κ * ∑ i : V, Vfield i * (myocardialNetwork G tissue σ hσ).netCurrent Vfield i =
        -κ * (myocardialNetwork G tissue σ hσ).dirichletEnergy Vfield ∧
      -κ * (myocardialNetwork G tissue σ hσ).dirichletEnergy Vfield ≤ 0 := by
  refine ⟨?_, by nlinarith [(myocardialNetwork G tissue σ hσ).dirichletEnergy_nonneg Vfield]⟩
  rw [ElectricalNetwork.ResistorNetwork.dirichletEnergy_def,
    (myocardialNetwork G tissue σ hσ).dirichletForm_eq_sum_mul_netCurrent]

/-- Non-vacuous trajectory witness: with tissue-specific Aliev-Panfilov models and zero stimulus,
the quiescent cardiac state `(Vtraj, gTraj) = (0, 0)` satisfies `IsRETrajectory` for every `κ`. -/
theorem isRETrajectory_resting_alievPanfilov (G : SimpleGraph V) (tissue : V → CardiacTissue)
    (k a b ε₀ μ₁ μ₂ : CardiacTissue → ℝ) (σ : V → ℝ) (hσ : ∀ i, 0 ≤ σ i) (κ : ℝ) (T : V → ℝ) :
    IsRETrajectory G tissue
      (fun τ ↦ alievPanfilovIonicModel (k τ) (a τ) (b τ) (ε₀ τ) (μ₁ τ) (μ₂ τ))
      (fun _ _ _ ↦ 0) σ hσ κ T (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  refine ⟨fun t i ↦ ?_, fun t i ↦ ?_⟩
  · have hrhs : reVoltageRHS G tissue
        (fun τ ↦ alievPanfilovIonicModel (k τ) (a τ) (b τ) (ε₀ τ) (μ₁ τ) (μ₂ τ))
        (fun _ _ _ ↦ 0) σ hσ κ T t (fun _ ↦ 0) (fun _ ↦ 0) i = 0 := by simp
    rw [hrhs]; exact hasDerivAt_const t 0
  · have hrhs : reGatingRHS tissue
        (fun τ ↦ alievPanfilovIonicModel (k τ) (a τ) (b τ) (ε₀ τ) (μ₁ τ) (μ₂ τ))
        (fun _ ↦ 0) (fun _ ↦ 0) i = 0 := by simp
    rw [hrhs]; exact hasDerivAt_const t 0

end ReactionEikonal

/-! ### 6. Non-Degenerate Multi-Chamber Heart and Boundary-Grounded Torso Instantiation -/

/-- Explicit 13-compartment anatomical cardiac vertex type covering the sinoatrial pacemaker,
dual-layer right/left atria, AV node, His bundle, left/right Purkinje, and dual-layer ventricles. -/
inductive CanonicalHeartNode : Type
  | sa | raEndo | raEpi | laEndo | laEpi | av | his | purkinjeLeft | purkinjeRight
  | rvEndo | rvEpi | lvEndo | lvEpi
  deriving DecidableEq, Repr

instance : Inhabited CanonicalHeartNode := ⟨.sa⟩

instance : Fintype CanonicalHeartNode where
  elems := {.sa, .raEndo, .raEpi, .laEndo, .laEpi, .av, .his, .purkinjeLeft, .purkinjeRight,
    .rvEndo, .rvEpi, .lvEndo, .lvEpi}
  complete v := by cases v <;> simp

/-- Tissue assignment mapping each `CanonicalHeartNode` bijectively onto `CardiacTissue`. -/
def canonicalHeartTissue : CanonicalHeartNode → CardiacTissue
  | .sa => .sinoatrial | .raEndo => .rightAtrialEndo | .raEpi => .rightAtrialEpi
  | .laEndo => .leftAtrialEndo | .laEpi => .leftAtrialEpi | .av => .atrioventricular
  | .his => .hisBundle | .purkinjeLeft => .purkinjeLeft | .purkinjeRight => .purkinjeRight
  | .rvEndo => .rvEndo | .rvEpi => .rvEpi | .lvEndo => .lvEndo | .lvEpi => .lvEpi

private noncomputable def canonicalHalfProp : CanonicalHeartNode → CanonicalHeartNode → ℝ
  | .sa, .raEndo | .raEndo, .raEpi | .raEndo, .laEndo | .laEndo, .laEpi => 1
  | .raEndo, .av => 1 / 5
  | .av, .his => 3
  | .his, .purkinjeRight | .his, .purkinjeLeft => 4
  | .purkinjeRight, .rvEndo | .purkinjeLeft, .lvEndo => 2
  | .rvEndo, .rvEpi | .lvEndo, .lvEpi | .rvEndo, .lvEndo | .rvEpi, .lvEpi => 1
  | _, _ => 0

private noncomputable def canonicalHalfCond : CanonicalHeartNode → CanonicalHeartNode → ℝ
  | .sa, .raEndo | .raEndo, .raEpi | .raEndo, .laEndo | .laEndo, .laEpi => 2
  | .raEndo, .av => 1
  | .av, .his | .his, .purkinjeRight | .his, .purkinjeLeft => 2
  | .purkinjeRight, .rvEndo | .purkinjeLeft, .lvEndo => 3 / 2
  | .rvEndo, .rvEpi | .lvEndo, .lvEpi | .rvEndo, .lvEndo | .rvEpi, .lvEpi => 3 / 2
  | _, _ => 0

private lemma canonicalHalfProp_nonneg (x y : CanonicalHeartNode) :
    0 ≤ canonicalHalfProp x y := by unfold canonicalHalfProp; split <;> norm_num

private lemma canonicalHalfCond_nonneg (x y : CanonicalHeartNode) :
    0 ≤ canonicalHalfCond x y := by unfold canonicalHalfCond; split <;> norm_num

private lemma canonicalHalfCond_pos_iff_prop_pos (x y : CanonicalHeartNode) :
    0 < canonicalHalfCond x y ↔ 0 < canonicalHalfProp x y := by
  cases x <;> cases y <;> norm_num [canonicalHalfCond, canonicalHalfProp]

/-- Non-degenerate 13-compartment multi-chamber cardiac network with slow AV conduction, fast
His-Purkinje pathways, dual-layer atria/ventricles, and distinct `propNet` and `condNet`. -/
noncomputable def canonicalHeartGraph : HeartGraph CanonicalHeartNode where
  tissue := canonicalHeartTissue
  sources := {.sa}
  propNet :=
    { conductance x y := canonicalHalfProp x y + canonicalHalfProp y x
      conductance_nonneg x y := add_nonneg (canonicalHalfProp_nonneg x y)
        (canonicalHalfProp_nonneg y x)
      conductance_symm x y := add_comm _ _
      conductance_self x := by cases x <;> simp [canonicalHalfProp] }
  condNet :=
    { conductance x y := canonicalHalfCond x y + canonicalHalfCond y x
      conductance_nonneg x y := add_nonneg (canonicalHalfCond_nonneg x y)
        (canonicalHalfCond_nonneg y x)
      conductance_symm x y := add_comm _ _
      conductance_self x := by cases x <;> simp [canonicalHalfCond] }
  supportGraph_eq := by
    ext x y; simp only [ElectricalNetwork.ResistorNetwork.supportGraph_adj]
    have hc1 := canonicalHalfCond_nonneg x y; have hc2 := canonicalHalfCond_nonneg y x
    have hp1 := canonicalHalfProp_nonneg x y; have hp2 := canonicalHalfProp_nonneg y x
    have hiff1 := canonicalHalfCond_pos_iff_prop_pos x y
    have hiff2 := canonicalHalfCond_pos_iff_prop_pos y x
    constructor <;> intro h
    · rcases lt_or_eq_of_le hc1 with h1 | h1
      · linarith [hiff1.mp h1]
      · linarith [hiff2.mp (show 0 < canonicalHalfCond y x by linarith)]
    · rcases lt_or_eq_of_le hp1 with h1 | h1
      · linarith [hiff1.mpr h1]
      · linarith [hiff2.mpr (show 0 < canonicalHalfProp y x by linarith)]

/-- The pacemaker source set of `canonicalHeartGraph` is `{.sa}`. -/
@[simp]
theorem canonicalHeartGraph_sources : canonicalHeartGraph.sources = {.sa} := by rfl

/-- Decidable adjacency table of `canonicalHeartGraph.graph`. -/
@[expose]
def canonicalHeartAdj : CanonicalHeartNode → CanonicalHeartNode → Bool
  | .sa, .raEndo | .raEndo, .sa | .raEndo, .raEpi | .raEpi, .raEndo
  | .raEndo, .laEndo | .laEndo, .raEndo | .laEndo, .laEpi | .laEpi, .laEndo
  | .raEndo, .av | .av, .raEndo | .av, .his | .his, .av
  | .his, .purkinjeRight | .purkinjeRight, .his | .his, .purkinjeLeft | .purkinjeLeft, .his
  | .purkinjeRight, .rvEndo | .rvEndo, .purkinjeRight
  | .purkinjeLeft, .lvEndo | .lvEndo, .purkinjeLeft
  | .rvEndo, .rvEpi | .rvEpi, .rvEndo | .lvEndo, .lvEpi | .lvEpi, .lvEndo
  | .rvEndo, .lvEndo | .lvEndo, .rvEndo | .rvEpi, .lvEpi | .lvEpi, .rvEpi => true
  | _, _ => false

/-- Adjacency in `canonicalHeartGraph.graph` is equivalent to `canonicalHeartAdj x y = true`. -/
theorem canonicalHeartGraph_adj_iff (x y : CanonicalHeartNode) :
    canonicalHeartGraph.graph.Adj x y ↔ canonicalHeartAdj x y = true := by
  change 0 < canonicalHalfProp x y + canonicalHalfProp y x ↔ canonicalHeartAdj x y = true
  cases x <;> cases y <;> norm_num [canonicalHalfProp, canonicalHeartAdj]

/-- Every anatomical `CardiacTissue` compartment is represented in `canonicalHeartGraph`. -/
theorem canonicalHeartGraph_tissue_surjective :
    Function.Surjective canonicalHeartGraph.tissue := fun t ↦ by
  cases t
  exacts [⟨.sa, rfl⟩, ⟨.raEndo, rfl⟩, ⟨.raEpi, rfl⟩, ⟨.laEndo, rfl⟩, ⟨.laEpi, rfl⟩, ⟨.av, rfl⟩,
    ⟨.his, rfl⟩, ⟨.purkinjeLeft, rfl⟩, ⟨.purkinjeRight, rfl⟩, ⟨.rvEndo, rfl⟩, ⟨.rvEpi, rfl⟩,
    ⟨.lvEndo, rfl⟩, ⟨.lvEpi, rfl⟩]

/-- `canonicalHeartGraph` has genuinely distinct intracellular and extracellular networks. -/
theorem canonicalHeartGraph_condNet_ne_propNet :
    canonicalHeartGraph.condNet ≠ canonicalHeartGraph.propNet := fun heq ↦ by
  have h := congrFun (congrFun (congrArg ElectricalNetwork.ResistorNetwork.conductance heq)
    .sa) .raEndo
  norm_num [canonicalHeartGraph, canonicalHalfCond, canonicalHalfProp] at h

private lemma canonicalHeart_reachable_from_sa (v : CanonicalHeartNode) :
    canonicalHeartGraph.condNet.supportGraph.Reachable .sa v := by
  have hstep : ∀ {a b : CanonicalHeartNode}, 0 < canonicalHalfCond a b + canonicalHalfCond b a →
      canonicalHeartGraph.condNet.supportGraph.Reachable a b := fun h ↦
    SimpleGraph.Adj.reachable h
  have hsa_ra := hstep (a := .sa) (b := .raEndo) (by norm_num [canonicalHalfCond])
  have hra_la := hsa_ra.trans (hstep (b := .laEndo) (by norm_num [canonicalHalfCond]))
  have hra_av := hsa_ra.trans (hstep (b := .av) (by norm_num [canonicalHalfCond]))
  have hav_his := hra_av.trans (hstep (b := .his) (by norm_num [canonicalHalfCond]))
  have hhis_pr := hav_his.trans (hstep (b := .purkinjeRight) (by norm_num [canonicalHalfCond]))
  have hhis_pl := hav_his.trans (hstep (b := .purkinjeLeft) (by norm_num [canonicalHalfCond]))
  have hpr_rve := hhis_pr.trans (hstep (b := .rvEndo) (by norm_num [canonicalHalfCond]))
  have hpl_lve := hhis_pl.trans (hstep (b := .lvEndo) (by norm_num [canonicalHalfCond]))
  cases v
  exacts [SimpleGraph.Reachable.refl CanonicalHeartNode.sa, hsa_ra,
    hsa_ra.trans (hstep (by norm_num [canonicalHalfCond])), hra_la,
    hra_la.trans (hstep (by norm_num [canonicalHalfCond])), hra_av, hav_his, hhis_pl, hhis_pr,
    hpr_rve, hpr_rve.trans (hstep (by norm_num [canonicalHalfCond])), hpl_lve,
    hpl_lve.trans (hstep (by norm_num [canonicalHalfCond]))]

/-- The 13-compartment multi-chamber `canonicalHeartGraph` is connected. -/
theorem canonicalHeartGraph_condNet_connected : canonicalHeartGraph.condNet.Connected where
  preconnected u v := (canonicalHeart_reachable_from_sa u).symm.trans
    (canonicalHeart_reachable_from_sa v)
  nonempty := ⟨.sa⟩

/-- Epicardial cardiac boundary compartments coupled to the surrounding torso volume conductor. -/
inductive CanonicalCardiacBoundary : Type
  | raEpi | laEpi | rvEpi | lvEpi
  deriving DecidableEq, Repr

instance : Inhabited CanonicalCardiacBoundary := ⟨.rvEpi⟩

instance : Fintype CanonicalCardiacBoundary where
  elems := {.raEpi, .laEpi, .rvEpi, .lvEpi}
  complete k := by cases k <;> simp

/-- Embedding of the epicardial boundary `CanonicalCardiacBoundary` into `CanonicalHeartNode`. -/
def canonicalBoundaryEmbed : CanonicalCardiacBoundary → CanonicalHeartNode
  | .raEpi => .raEpi | .laEpi => .laEpi | .rvEpi => .rvEpi | .lvEpi => .lvEpi

/-- Two-layer unknown torso nodes: three interior thoracic shell nodes and nine surface electrodes.
-/
inductive CanonicalTorsoNode : Type
  | anteriorShell | lateralShell | posteriorShell | surface (e : TorsoElectrode)
  deriving DecidableEq, Repr

instance : Inhabited CanonicalTorsoNode := ⟨.anteriorShell⟩

instance : Fintype CanonicalTorsoNode where
  elems := {.anteriorShell, .lateralShell, .posteriorShell} ∪
    Finset.univ.image CanonicalTorsoNode.surface
  complete u := by cases u <;> simp

/-- Injective placement of the nine standard surface electrodes onto `CanonicalTorsoNode`. -/
def canonicalElectrodePlacement (e : TorsoElectrode) : CanonicalTorsoNode := .surface e

theorem canonicalElectrodePlacement_injective :
    Function.Injective canonicalElectrodePlacement := fun _ _ h ↦ by injection h

private noncomputable def canonicalTorsoHalfCond :
    CanonicalTorsoNode ⊕ CanonicalCardiacBoundary →
      CanonicalTorsoNode ⊕ CanonicalCardiacBoundary → ℝ
  | .inl .anteriorShell, .inr .rvEpi | .inl .lateralShell, .inr .lvEpi => 2
  | .inl .anteriorShell, .inr .raEpi | .inl .posteriorShell, .inr .laEpi => 1
  | .inl .anteriorShell, .inl .lateralShell | .inl .lateralShell, .inl .posteriorShell => 1
  | .inl (.surface .V1), .inl .anteriorShell | .inl (.surface .V2), .inl .anteriorShell
  | .inl (.surface .V3), .inl .anteriorShell => 1
  | .inl (.surface .V4), .inl .lateralShell | .inl (.surface .V5), .inl .lateralShell
  | .inl (.surface .V6), .inl .lateralShell => 1
  | .inl (.surface .RA), .inl .anteriorShell | .inl (.surface .LA), .inl .lateralShell
  | .inl (.surface .LL), .inl .posteriorShell => 1 / 2
  | _, _ => 0

private lemma canonicalTorsoHalfCond_nonneg
    (x y : CanonicalTorsoNode ⊕ CanonicalCardiacBoundary) :
    0 ≤ canonicalTorsoHalfCond x y := by unfold canonicalTorsoHalfCond; split <;> norm_num

private lemma canonicalTorsoHalfCond_self
    (x : CanonicalTorsoNode ⊕ CanonicalCardiacBoundary) :
    canonicalTorsoHalfCond x x = 0 := by
  rcases x with ((_ | _ | _ | e) | k)
  · rfl
  · rfl
  · rfl
  · cases e <;> rfl
  · cases k <;> rfl

/-- Concrete two-layer torso volume-conductor resistor network coupling four epicardial boundary
compartments to three interior thoracic shell nodes and all nine surface electrodes. -/
noncomputable def canonicalTorsoNetwork :
    ElectricalNetwork.ResistorNetwork (CanonicalTorsoNode ⊕ CanonicalCardiacBoundary) where
  conductance x y := canonicalTorsoHalfCond x y + canonicalTorsoHalfCond y x
  conductance_nonneg x y := add_nonneg (canonicalTorsoHalfCond_nonneg x y)
    (canonicalTorsoHalfCond_nonneg y x)
  conductance_symm x y := add_comm _ _
  conductance_self x := by simp [canonicalTorsoHalfCond_self]

/-- Every unknown node in `canonicalTorsoNetwork` reaches the epicardial cardiac boundary. -/
theorem isBoundaryGrounded_canonicalTorsoNetwork : IsBoundaryGrounded canonicalTorsoNetwork := by
  have hstep : ∀ {x y : CanonicalTorsoNode ⊕ CanonicalCardiacBoundary},
      0 < canonicalTorsoHalfCond x y + canonicalTorsoHalfCond y x →
      canonicalTorsoNetwork.supportGraph.Reachable x y := fun h ↦ SimpleGraph.Adj.reachable h
  have hant := hstep (x := .inl .anteriorShell) (y := .inr .rvEpi)
    (by norm_num [canonicalTorsoHalfCond])
  have hlat := hstep (x := .inl .lateralShell) (y := .inr .lvEpi)
    (by norm_num [canonicalTorsoHalfCond])
  have hpost := hstep (x := .inl .posteriorShell) (y := .inr .laEpi)
    (by norm_num [canonicalTorsoHalfCond])
  rintro (_ | _ | _ | e)
  · exact ⟨.rvEpi, hant⟩
  · exact ⟨.lvEpi, hlat⟩
  · exact ⟨.laEpi, hpost⟩
  · cases e
    exacts [⟨.rvEpi, (hstep (by norm_num [canonicalTorsoHalfCond])).trans hant⟩,
      ⟨.lvEpi, (hstep (by norm_num [canonicalTorsoHalfCond])).trans hlat⟩,
      ⟨.laEpi, (hstep (by norm_num [canonicalTorsoHalfCond])).trans hpost⟩,
      ⟨.rvEpi, (hstep (by norm_num [canonicalTorsoHalfCond])).trans hant⟩,
      ⟨.rvEpi, (hstep (by norm_num [canonicalTorsoHalfCond])).trans hant⟩,
      ⟨.rvEpi, (hstep (by norm_num [canonicalTorsoHalfCond])).trans hant⟩,
      ⟨.lvEpi, (hstep (by norm_num [canonicalTorsoHalfCond])).trans hlat⟩,
      ⟨.lvEpi, (hstep (by norm_num [canonicalTorsoHalfCond])).trans hlat⟩,
      ⟨.lvEpi, (hstep (by norm_num [canonicalTorsoHalfCond])).trans hlat⟩]

/-- Concrete end-to-end linear forward 12-lead ECG operator instantiated on `canonicalHeartGraph`
and `canonicalTorsoNetwork`. -/
noncomputable def canonicalForwardEcgLin :
    (CanonicalHeartNode → ℝ) →ₗ[ℝ] (Lead12 → ℝ) :=
  forwardEcgLin canonicalHeartGraph canonicalHeartGraph_condNet_connected
    canonicalBoundaryEmbed canonicalTorsoNetwork isBoundaryGrounded_canonicalTorsoNetwork
    canonicalElectrodePlacement

theorem canonicalForwardEcgLin_def :
    canonicalForwardEcgLin =
      forwardEcgLin canonicalHeartGraph canonicalHeartGraph_condNet_connected
        canonicalBoundaryEmbed canonicalTorsoNetwork isBoundaryGrounded_canonicalTorsoNetwork
        canonicalElectrodePlacement := by rfl

/-- Non-degeneracy witness for myocardial pseudo-diffusion on `canonicalHeartGraph`: a transmural
left-ventricular gradient induces nonzero myocardial pseudo-diffusion on `.lvEndo` while leaving
conduction-system and atrial nodes completely uncoupled. -/
theorem canonicalHeartGraph_myocardialNetwork_nontrivial :
    let myo := myocardialNetwork canonicalHeartGraph.graph canonicalHeartGraph.tissue
      (fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
    let Vfield : CanonicalHeartNode → ℝ := fun v ↦ if v = .lvEndo then 1 else 0
    myo.netCurrent Vfield .lvEndo ≠ 0 ∧
      myo.netCurrent Vfield .sa = 0 ∧
      myo.netCurrent Vfield .raEndo = 0 ∧
      myo.netCurrent Vfield .his = 0 := by
  intro myo Vfield
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos : 0 < myo.dirichletEnergy Vfield := by
      by_contra hle; push Not at hle
      have h0 : myo.dirichletEnergy Vfield = 0 :=
        le_antisymm hle (myo.dirichletEnergy_nonneg Vfield)
      have hadj : 0 < myo.conductance .lvEndo .lvEpi := by
        have hG : canonicalHeartGraph.graph.Adj .lvEndo .lvEpi := by
          change 0 < canonicalHalfProp .lvEndo .lvEpi + canonicalHalfProp .lvEpi .lvEndo
          norm_num [canonicalHalfProp]
        rw [myocardialNetwork_conductance_of_adj_myocardial _ _ _ _ hG
          (by simp [canonicalHeartGraph, canonicalHeartTissue])
          (by simp [canonicalHeartGraph, canonicalHeartTissue])]
        norm_num [averagedConductivity]
      have heq := (myo.dirichletEnergy_eq_zero_iff_forall_adj Vfield).mp h0 .lvEndo .lvEpi hadj
      simp [Vfield] at heq
    intro hzero
    have henergy : myo.dirichletEnergy Vfield = 0 := by
      rw [ElectricalNetwork.ResistorNetwork.dirichletEnergy_def,
        myo.dirichletForm_eq_sum_mul_netCurrent]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hv : v = .lvEndo
      · subst hv; rw [hzero, mul_zero]
      · simp [Vfield, hv]
    linarith
  · exact myocardialNetwork_netCurrent_of_not_isMyocardial _ _ _ _ Vfield
      (by simp [canonicalHeartGraph, canonicalHeartTissue])
  · exact myocardialNetwork_netCurrent_of_not_isMyocardial _ _ _ _ Vfield
      (by simp [canonicalHeartGraph, canonicalHeartTissue])
  · exact myocardialNetwork_netCurrent_of_not_isMyocardial _ _ _ _ Vfield
      (by simp [canonicalHeartGraph, canonicalHeartTissue])

end Papers.arxiv_2606_26580
