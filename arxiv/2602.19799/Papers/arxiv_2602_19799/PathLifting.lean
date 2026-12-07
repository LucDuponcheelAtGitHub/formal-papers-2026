module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Lebeurrier, Titouan Vayer, Rémi
   Gribonval, "Path-conditioned training: a principled way to rescale ReLU neural networks",
   arXiv:2602.19799 (v1), https://arxiv.org/abs/2602.19799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# DAG ReLU Networks, Rescaling Symmetries, and the Path-Lifting Map

This module formalizes the DAG neural network architecture, neuron-wise rescaling symmetry group
`rescalingGroup`, path-lifting map `pathLift`, characterization of admissible rescalings, DAG ReLU
forward evaluation `evalDagNet`, output factorization, Jacobian transformation law, and NTK
decoupling from Section 3, Appendix A, and Appendix D of Lebeurrier, Vayer, and Gribonval,
*Path-conditioned training: a principled way to rescale ReLU neural networks* (arXiv:2602.19799v2),
proved under standard Lean axioms.

## Main declarations

- **DAG architecture & parameter sets**: `antFinset`, `sucFinset`, `inNeurons`, `outNeurons`,
  `hiddenNeurons`, `mem_hiddenNeurons_iff`, `DagEdge`, `HiddenNeuron`, `DagParam`, `OutNeuron`,
  `inParamSet`, `outParamSet`, `otherParamSet`, `inParamSet_disjoint_outParamSet`,
  `mem_inParamSet_or_outParamSet_or_otherParamSet`, `card_inParamSet_pos`, `card_outParamSet_pos`.
- **Neuron-wise rescaling group**: `posUnit`, `neuronRescaleUnit`, `neuronRescaleVec`,
  `neuronRescaleMat`, `rescalingGroup`, `rescalingGroup_eq_prod`, `rescalingGroup_existsUnique`.
- **Output paths & path-lifting**: `OutputPath`, `fintypeOutputPath`, `OutputPath.paramFinset`,
  `pathLiftEntry`, `pathLift`, `pathLiftEntry_eq_prod`, `pathLift_rescale`,
  `admissibleRescalingSet`, `rescalingGroup_eq_admissibleRescalingSet`,
  `rescalingMatrixSet_eq_admissibleMatrixSet`.
- **DAG ReLU evaluation, output factorization, Jacobian, & NTK decoupling**: `evalDagNet`,
  `evalDagNet_of_mem_inNeurons`, `evalDagNet_of_mem_hiddenNeurons`,
  `evalDagNet_of_mem_outNeurons_sdiff_inNeurons`, `evalDagNet_rescale`,
  `evalDagNet_rescale_of_mem_outNeurons`, `preActivation`, `pathInputCoeff`,
  `evalDagNet_out_eq_sum_pathLift`, `pathLiftJacobian`, `pathLift_hasFDerivAt`,
  `pathLiftJacobian_rescale`, `dagPathKernel`, `NonZeroPreAct`, `isOpen_nonZeroPreAct`,
  `eventuallyEq_pathInputCoeff_of_nonZeroPreAct`, `evalDagNet_hasFDerivAt`,
  `dagNetOut_hasFDerivAt`, `ntk_decouples_dag`.

## Source correspondence

- `new_file.tex`:
  - `sec:charac` (lines 1047–1068): `antFinset`, `sucFinset`, `inNeurons`, `outNeurons`,
    `hiddenNeurons`, `mem_hiddenNeurons_iff`, `DagEdge`, `HiddenNeuron`, `DagParam`,
    `inParamSet`, `outParamSet`, `otherParamSet`, `inParamSet_disjoint_outParamSet`,
    `mem_inParamSet_or_outParamSet_or_otherParamSet`, `card_inParamSet_pos`,
    `card_outParamSet_pos`.
  - `def:neur_resc`, `def:dcal`, `lemma:resc_mat` (lines 1057–1106): `neuronRescaleUnit`,
    `neuronRescaleVec`, `neuronRescaleMat`, `rescalingGroup`, `rescalingGroup_eq_prod`,
    `rescalingGroup_existsUnique`.
  - `def:path`, `def:path_lifting`, `eq:path_lifting_invariance`, `def:admissible_rescaling`,
    `lemma:dcal_characterization` (lines 433–436, 1110–1292): `OutputPath`,
    `OutputPath.paramFinset`, `pathLiftEntry`, `pathLift`, `pathLiftEntry_eq_prod`,
    `pathLift_rescale`, `admissibleRescalingSet`, `rescalingGroup_eq_admissibleRescalingSet`,
    `rescalingMatrixSet_eq_admissibleMatrixSet`.
  - `eq:output_factorization`, `eq:NTK_decouples`, `lemma:path_properties` (lines 374–379,
    424–431, 929–947): `evalDagNet`, `evalDagNet_rescale`, `evalDagNet_out_eq_sum_pathLift`,
    `pathLiftJacobian`, `pathLift_hasFDerivAt`, `pathLiftJacobian_rescale`,
    `evalDagNet_hasFDerivAt`, `ntk_decouples_dag`.

## Formalization Notes

None in the formalizable statements of Section 3, Appendix A, and Appendix D (note that in the
prose proof of `lemma:dcal_characterization`, the direct-edge case from an input neuron to an
output neuron is omitted from the explicit case split, though the identity $d_{u \to v} = 1$
holds immediately from the single-edge path $u \to v$ and is proved in full in
`rescalingGroup_eq_admissibleRescalingSet`).
-/

@[expose] public section

namespace Papers.arxiv_2602_19799

open Finset Function
open scoped Matrix

/-! ### 1. DAG Neural Architecture and Parameter Indexing -/

section AntSuc

variable {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]

/-- The finite set of antecedent neurons `u` of `v` with directed edge `(u, v)`. -/
def antFinset (v : V) : Finset V := Finset.univ.filter (fun u ↦ G.Adj u v)
lemma antFinset_def (v : V) : antFinset G v = Finset.univ.filter (fun u ↦ G.Adj u v) := rfl
@[simp, grind =] theorem mem_antFinset {u v : V} : u ∈ antFinset G v ↔ G.Adj u v := by
  simp [antFinset_def]

/-- The finite set of successor neurons `u` of `v` with directed edge `(v, u)`. -/
def sucFinset (v : V) : Finset V := Finset.univ.filter (fun u ↦ G.Adj v u)
lemma sucFinset_def (v : V) : sucFinset G v = Finset.univ.filter (fun u ↦ G.Adj v u) := rfl
@[simp, grind =] theorem mem_sucFinset {u v : V} : u ∈ sucFinset G v ↔ G.Adj v u := by
  simp [sucFinset_def]

end AntSuc

section DagArchitecture

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- The finite set of input neurons (vertices with no incoming edges). -/
def inNeurons : Finset V := Finset.univ.filter (fun v ↦ antFinset G v = ∅)
lemma inNeurons_def : inNeurons G = Finset.univ.filter (fun v ↦ antFinset G v = ∅) := rfl
@[simp, grind =] theorem mem_inNeurons {v : V} : v ∈ inNeurons G ↔ antFinset G v = ∅ := by
  simp [inNeurons_def]
theorem mem_inNeurons_iff {v : V} : v ∈ inNeurons G ↔ ∀ u, ¬ G.Adj u v := by
  simp [Finset.eq_empty_iff_forall_notMem]

/-- The finite set of output neurons (vertices with no outgoing edges). -/
def outNeurons : Finset V := Finset.univ.filter (fun v ↦ sucFinset G v = ∅)
lemma outNeurons_def : outNeurons G = Finset.univ.filter (fun v ↦ sucFinset G v = ∅) := rfl
@[simp, grind =] theorem mem_outNeurons {v : V} : v ∈ outNeurons G ↔ sucFinset G v = ∅ := by
  simp [outNeurons_def]
theorem mem_outNeurons_iff {v : V} : v ∈ outNeurons G ↔ ∀ w, ¬ G.Adj v w := by
  simp [Finset.eq_empty_iff_forall_notMem]

/-- In a finite acyclic digraph, every vertex reaches some output neuron along a directed walk. -/
theorem exists_mem_outNeurons_arrowWalk (hG : G.IsAcyclic) (v : V) :
    ∃ t ∈ outNeurons G, Nonempty (TauCeti.ArrowWalk G.AdjHom v t) := by
  let S : Set V := { w : V | Relation.ReflTransGen G.Adj v w }
  have hne : Nonempty S := ⟨⟨v, Relation.ReflTransGen.refl⟩⟩
  obtain ⟨⟨t, hvt⟩, ht_sink⟩ := (hG.induce S).exists_isSink
  refine ⟨t, (mem_outNeurons_iff G).mpr fun w htw ↦
    ht_sink ⟨w, hvt.tail htw⟩ (Digraph.induce_adj.mpr htw),
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvt⟩

/-- In a finite acyclic digraph, every vertex is reached from some input neuron along a walk. -/
theorem exists_mem_inNeurons_arrowWalk (hG : G.IsAcyclic) (v : V) :
    ∃ s ∈ inNeurons G, Nonempty (TauCeti.ArrowWalk G.AdjHom s v) := by
  let S : Set V := { u : V | Relation.ReflTransGen G.Adj u v }
  have hne : Nonempty S := ⟨⟨v, Relation.ReflTransGen.refl⟩⟩
  obtain ⟨⟨s, hsv⟩, hs_src⟩ := (hG.induce S).exists_isSource
  refine ⟨s, (mem_inNeurons_iff G).mpr fun u hus ↦
    hs_src ⟨u, hsv.head hus⟩ (Digraph.induce_adj.mpr hus),
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hsv⟩

/-- The finite set of hidden neurons `V \ (N_in ∪ N_out)`. -/
def hiddenNeurons : Finset V := (Finset.univ \ inNeurons G) \ outNeurons G
lemma hiddenNeurons_def :
    hiddenNeurons G = (Finset.univ \ inNeurons G) \ outNeurons G := rfl

/-- A neuron `v` is hidden if and only if it has both an incoming edge and an outgoing edge. -/
theorem mem_hiddenNeurons_iff {v : V} :
    v ∈ hiddenNeurons G ↔ (∃ u, G.Adj u v) ∧ (∃ w, G.Adj v w) := by
  simp only [hiddenNeurons_def, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_inNeurons,
    mem_outNeurons, ← Finset.nonempty_iff_ne_empty, Finset.Nonempty, mem_antFinset, mem_sucFinset]

theorem notMem_inNeurons_of_mem_hiddenNeurons {v : V} (hv : v ∈ hiddenNeurons G) :
    v ∉ inNeurons G := by
  rw [hiddenNeurons_def, Finset.mem_sdiff, Finset.mem_sdiff] at hv; exact hv.1.2

theorem notMem_outNeurons_of_mem_hiddenNeurons {v : V} (hv : v ∈ hiddenNeurons G) :
    v ∉ outNeurons G := by
  rw [hiddenNeurons_def, Finset.mem_sdiff] at hv; exact hv.2

theorem mem_inNeurons_or_hiddenNeurons_of_adj {u v : V} (hadj : G.Adj u v) :
    u ∈ inNeurons G ∨ u ∈ hiddenNeurons G := by
  by_cases hu : u ∈ inNeurons G
  · exact Or.inl hu
  · refine Or.inr ((mem_hiddenNeurons_iff G).mpr ⟨?_, ⟨v, hadj⟩⟩)
    rw [mem_inNeurons_iff] at hu; push Not at hu; exact hu

theorem mem_outNeurons_or_hiddenNeurons_of_adj {u v : V} (hadj : G.Adj u v) :
    v ∈ outNeurons G ∨ v ∈ hiddenNeurons G := by
  by_cases hv : v ∈ outNeurons G
  · exact Or.inl hv
  · refine Or.inr ((mem_hiddenNeurons_iff G).mpr ⟨⟨u, hadj⟩, ?_⟩)
    rw [mem_outNeurons_iff] at hv; push Not at hv; exact hv

/-- Directed edges `(u, v)` of the DAG `G`. -/
abbrev DagEdge {V : Type*} (G : Digraph V) : Type _ := { e : V × V // G.Adj e.1 e.2 }

/-- Hidden neurons of the DAG `G`. -/
abbrev HiddenNeuron : Type _ := { v : V // v ∈ hiddenNeurons G }

/-- Output neurons of the DAG `G`. -/
abbrev OutNeuron : Type _ := { v : V // v ∈ outNeurons G }

/-- Parameter indices of a DAG neural network: edge weights `Sum.inl e` and hidden biases
`Sum.inr h`. -/
abbrev DagParam : Type _ := DagEdge G ⊕ HiddenNeuron G

/-- Incoming parameter indices of a hidden neuron `h` (its bias `Sum.inr h` and all incoming
edges `Sum.inl ⟨(u, h.1), _⟩`). -/
def inParamSet (h : HiddenNeuron G) : Finset (DagParam G) :=
  insert (Sum.inr h)
    ((Finset.univ.filter (fun e : DagEdge G ↦ e.1.2 = h.1)).map Function.Embedding.inl)

lemma inParamSet_def (h : HiddenNeuron G) :
    inParamSet G h = insert (Sum.inr h)
      ((Finset.univ.filter (fun e : DagEdge G ↦ e.1.2 = h.1)).map Function.Embedding.inl) := rfl

@[simp, grind =] theorem mem_inParamSet_inl {h : HiddenNeuron G} {e : DagEdge G} :
    Sum.inl e ∈ inParamSet G h ↔ e.1.2 = h.1 := by simp [inParamSet_def]
@[simp, grind =] theorem mem_inParamSet_inr {h h' : HiddenNeuron G} :
    Sum.inr h' ∈ inParamSet G h ↔ h' = h := by simp [inParamSet_def]

/-- Outgoing parameter indices of a hidden neuron `h` (all outgoing edges
`Sum.inl ⟨(h.1, w), _⟩`). -/
def outParamSet (h : HiddenNeuron G) : Finset (DagParam G) :=
  (Finset.univ.filter (fun e : DagEdge G ↦ e.1.1 = h.1)).map Function.Embedding.inl

lemma outParamSet_def (h : HiddenNeuron G) :
    outParamSet G h =
      (Finset.univ.filter (fun e : DagEdge G ↦ e.1.1 = h.1)).map Function.Embedding.inl := rfl

@[simp, grind =] theorem mem_outParamSet_inl {h : HiddenNeuron G} {e : DagEdge G} :
    Sum.inl e ∈ outParamSet G h ↔ e.1.1 = h.1 := by simp [outParamSet_def]
@[simp] theorem notMem_outParamSet_inr {h h' : HiddenNeuron G} :
    Sum.inr h' ∉ outParamSet G h := by simp [outParamSet_def]

/-- Parameter indices unrelated to a hidden neuron `h`. -/
def otherParamSet (h : HiddenNeuron G) : Finset (DagParam G) :=
  (Finset.univ \ inParamSet G h) \ outParamSet G h

lemma otherParamSet_def (h : HiddenNeuron G) :
    otherParamSet G h = (Finset.univ \ inParamSet G h) \ outParamSet G h := rfl

@[simp, grind =] theorem mem_otherParamSet_iff {h : HiddenNeuron G} {i : DagParam G} :
    i ∈ otherParamSet G h ↔ i ∉ inParamSet G h ∧ i ∉ outParamSet G h := by
  simp [otherParamSet_def]

/-- In an acyclic digraph, the incoming and outgoing parameter sets of any hidden neuron are
disjoint. -/
theorem inParamSet_disjoint_outParamSet (hG : G.IsAcyclic) (h : HiddenNeuron G) :
    Disjoint (inParamSet G h) (outParamSet G h) := by
  rw [Finset.disjoint_left]
  intro i hi_in hi_out
  rcases i with e | h'
  · rw [mem_inParamSet_inl] at hi_in; rw [mem_outParamSet_inl] at hi_out
    have he := e.2; rw [hi_out, hi_in] at he; exact hG.isLoopless h.1 he
  · exact notMem_outParamSet_inr G hi_out

/-- Every parameter index belongs to `inParamSet G h`, `outParamSet G h`, or `otherParamSet G h`. -/
theorem mem_inParamSet_or_outParamSet_or_otherParamSet (h : HiddenNeuron G) (i : DagParam G) :
    i ∈ inParamSet G h ∨ i ∈ outParamSet G h ∨ i ∈ otherParamSet G h := by
  by_cases h1 : i ∈ inParamSet G h
  · exact Or.inl h1
  · by_cases h2 : i ∈ outParamSet G h
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ((mem_otherParamSet_iff G).mpr ⟨h1, h2⟩))

/-- The incoming parameter set of any hidden neuron is nonempty (it always contains the bias). -/
theorem card_inParamSet_pos (h : HiddenNeuron G) : 0 < (inParamSet G h).card :=
  Finset.card_pos.mpr ⟨Sum.inr h, (mem_inParamSet_inr G).mpr rfl⟩

/-- The outgoing parameter set of any hidden neuron is nonempty. -/
theorem card_outParamSet_pos (h : HiddenNeuron G) : 0 < (outParamSet G h).card := by
  obtain ⟨-, ⟨w, hw⟩⟩ := (mem_hiddenNeurons_iff G).mp h.2
  exact Finset.card_pos.mpr ⟨Sum.inl ⟨(h.1, w), hw⟩, (mem_outParamSet_inl G).mpr rfl⟩

end DagArchitecture

/-! ### 2. Neuron-Wise Rescaling and the Rescaling Symmetry Group -/

section RescalingGroup

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- Construct a positive real unit `ℝˣ` from `lam > 0`. -/
noncomputable def posUnit (lam : ℝ) (hlam : 0 < lam) : ℝˣ := Units.mk0 lam (ne_of_gt hlam)
lemma posUnit_def (lam : ℝ) (hlam : 0 < lam) :
    posUnit lam hlam = Units.mk0 lam (ne_of_gt hlam) := rfl
@[simp, grind =] theorem coe_posUnit (lam : ℝ) (hlam : 0 < lam) :
    ((posUnit lam hlam : ℝˣ) : ℝ) = lam := rfl
@[simp, grind =] theorem coe_inv_posUnit (lam : ℝ) (hlam : 0 < lam) :
    (((posUnit lam hlam)⁻¹ : ℝˣ) : ℝ) = lam⁻¹ := rfl
@[simp] theorem posUnit_one : posUnit 1 zero_lt_one = 1 := by ext; rfl
@[simp] theorem posUnit_mul (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    posUnit (a * b) (mul_pos ha hb) = posUnit a ha * posUnit b hb := by ext; rfl
@[simp] theorem posUnit_inv (a : ℝ) (ha : 0 < a) :
    posUnit a⁻¹ (inv_pos.mpr ha) = (posUnit a ha)⁻¹ := by ext; rfl

/-- Neuron-wise rescaling factor as a unit-valued parameter map `DagParam G → ℝˣ`. -/
def neuronRescaleUnit (h : HiddenNeuron G) (lam : ℝˣ) : DagParam G → ℝˣ :=
  fun i ↦ if i ∈ inParamSet G h then lam else if i ∈ outParamSet G h then lam⁻¹ else 1
lemma neuronRescaleUnit_def (h : HiddenNeuron G) (lam : ℝˣ) :
    neuronRescaleUnit G h lam =
      fun i ↦ if i ∈ inParamSet G h then lam else if i ∈ outParamSet G h then lam⁻¹ else 1 := rfl

theorem neuronRescaleUnit_of_mem_inParamSet {h : HiddenNeuron G} (lam : ℝˣ)
    {i : DagParam G} (hi : i ∈ inParamSet G h) : neuronRescaleUnit G h lam i = lam := by
  dsimp only [neuronRescaleUnit]; exact ite_eq_left hi

theorem neuronRescaleUnit_of_mem_outParamSet (hG : G.IsAcyclic) {h : HiddenNeuron G} (lam : ℝˣ)
    {i : DagParam G} (hi : i ∈ outParamSet G h) : neuronRescaleUnit G h lam i = lam⁻¹ := by
  have hnot : i ∉ inParamSet G h :=
    Finset.disjoint_right.mp (inParamSet_disjoint_outParamSet G hG h) hi
  dsimp only [neuronRescaleUnit]; rw [ite_eq_right hnot, ite_eq_left hi]

theorem neuronRescaleUnit_of_mem_otherParamSet {h : HiddenNeuron G} (lam : ℝˣ)
    {i : DagParam G} (hi : i ∈ otherParamSet G h) : neuronRescaleUnit G h lam i = 1 := by
  obtain ⟨h1, h2⟩ := (mem_otherParamSet_iff G).mp hi
  dsimp only [neuronRescaleUnit]; rw [ite_eq_right h1, ite_eq_right h2]

@[simp] theorem neuronRescaleUnit_one (h : HiddenNeuron G) : neuronRescaleUnit G h 1 = 1 := by
  ext i; dsimp only [neuronRescaleUnit]; split_ifs <;> simp

@[simp] theorem neuronRescaleUnit_mul (h : HiddenNeuron G) (lam₁ lam₂ : ℝˣ) :
    neuronRescaleUnit G h (lam₁ * lam₂) =
      neuronRescaleUnit G h lam₁ * neuronRescaleUnit G h lam₂ := by
  ext i; simp only [neuronRescaleUnit_def, Pi.mul_apply]; split_ifs <;> simp [mul_comm]

@[simp] theorem neuronRescaleUnit_inv (h : HiddenNeuron G) (lam : ℝˣ) :
    neuronRescaleUnit G h lam⁻¹ = (neuronRescaleUnit G h lam)⁻¹ := by
  ext i; simp only [neuronRescaleUnit_def, Pi.inv_apply]; split_ifs <;> simp

/-- Real-valued diagonal vector of neuron-wise rescaling for hidden neuron `h` and `lam : ℝ`. -/
noncomputable def neuronRescaleVec (h : HiddenNeuron G) (lam : ℝ) : DagParam G → ℝ :=
  fun i ↦ if i ∈ inParamSet G h then lam else if i ∈ outParamSet G h then lam⁻¹ else 1
lemma neuronRescaleVec_def (h : HiddenNeuron G) (lam : ℝ) :
    neuronRescaleVec G h lam =
      fun i ↦ if i ∈ inParamSet G h then lam else if i ∈ outParamSet G h then lam⁻¹ else 1 := rfl

theorem neuronRescaleVec_eq_coe_unit (h : HiddenNeuron G) (lam : ℝ) (hlam : 0 < lam)
    (i : DagParam G) :
    neuronRescaleVec G h lam i = (neuronRescaleUnit G h (posUnit lam hlam) i : ℝ) := by
  dsimp only [neuronRescaleVec, neuronRescaleUnit]; split_ifs <;> simp

/-- Diagonal rescaling matrix `D_{λ, h}` for hidden neuron `h` and factor `lam : ℝ`. -/
noncomputable def neuronRescaleMat (h : HiddenNeuron G) (lam : ℝ) :
    Matrix (DagParam G) (DagParam G) ℝ := Matrix.diagonal (neuronRescaleVec G h lam)
lemma neuronRescaleMat_def (h : HiddenNeuron G) (lam : ℝ) :
    neuronRescaleMat G h lam = Matrix.diagonal (neuronRescaleVec G h lam) := rfl

/-- The rescaling symmetry group `D`, generated by neuron-wise positive rescalings across all
hidden neurons. -/
noncomputable def rescalingGroup : Subgroup (DagParam G → ℝˣ) :=
  Subgroup.closure
    { d | ∃ (h : HiddenNeuron G) (lam : ℝ) (hlam : 0 < lam),
      d = neuronRescaleUnit G h (posUnit lam hlam) }
lemma rescalingGroup_def :
    rescalingGroup G = Subgroup.closure
      { d | ∃ (h : HiddenNeuron G) (lam : ℝ) (hlam : 0 < lam),
        d = neuronRescaleUnit G h (posUnit lam hlam) } := rfl

theorem neuronRescaleUnit_mem_rescalingGroup (h : HiddenNeuron G) {lam : ℝ} (hlam : 0 < lam) :
    neuronRescaleUnit G h (posUnit lam hlam) ∈ rescalingGroup G :=
  Subgroup.subset_closure ⟨h, lam, hlam, rfl⟩

/-- Evaluating a product of neuron-wise rescalings at the bias of hidden neuron `h₀` recovers
`u h₀`. -/
theorem prod_neuronRescaleUnit_apply_inr (u : HiddenNeuron G → ℝˣ) (h₀ : HiddenNeuron G) :
    (∏ h : HiddenNeuron G, neuronRescaleUnit G h (u h)) (Sum.inr h₀) = u h₀ := by
  simp only [Finset.prod_apply]
  rw [Finset.prod_eq_single h₀]
  · exact neuronRescaleUnit_of_mem_inParamSet G (u h₀) ((mem_inParamSet_inr G).mpr rfl)
  · intro h _ hne
    dsimp only [neuronRescaleUnit]
    rw [ite_eq_right (fun hin ↦ hne.symm ((mem_inParamSet_inr G).mp hin)),
      ite_eq_right (notMem_outParamSet_inr G)]
  · intro hnot; exact absurd (Finset.mem_univ h₀) hnot

/-- Evaluating a product of neuron-wise rescalings at a directed edge `(x, y)` gives the ratio of
the target hidden factor to the source hidden factor. -/
theorem prod_neuronRescaleUnit_apply_inl (hG : G.IsAcyclic) (u : HiddenNeuron G → ℝˣ)
    {x y : V} (hadj : G.Adj x y) :
    ((∏ h : HiddenNeuron G, neuronRescaleUnit G h (u h)) (Sum.inl ⟨(x, y), hadj⟩) : ℝ) =
      (if hy : y ∈ hiddenNeurons G then (u ⟨y, hy⟩ : ℝ) else 1) *
        (if hx : x ∈ hiddenNeurons G then ((u ⟨x, hx⟩)⁻¹ : ℝ) else 1) := by
  have hxy : x ≠ y := hG.isLoopless.ne_of_adj hadj
  have hsplit : ∀ h : HiddenNeuron G,
      (neuronRescaleUnit G h (u h) (Sum.inl ⟨(x, y), hadj⟩) : ℝ) =
        (if h.1 = y then (u h : ℝ) else 1) * (if h.1 = x then ((u h)⁻¹ : ℝ) else 1) := by
    intro h; dsimp only [neuronRescaleUnit]
    by_cases hy : h.1 = y
    · have hx : h.1 ≠ x := fun h' ↦ hxy (h'.symm.trans hy)
      have hin : Sum.inl ⟨(x, y), hadj⟩ ∈ inParamSet G h := (mem_inParamSet_inl G).mpr hy.symm
      rw [ite_eq_left hin, ite_eq_left hy, ite_eq_right hx, mul_one]
    · by_cases hx : h.1 = x
      · have hin : Sum.inl ⟨(x, y), hadj⟩ ∉ inParamSet G h := fun h' ↦
          hy ((mem_inParamSet_inl G).mp h').symm
        have hout : Sum.inl ⟨(x, y), hadj⟩ ∈ outParamSet G h := (mem_outParamSet_inl G).mpr hx.symm
        rw [ite_eq_right hin, ite_eq_left hout, ite_eq_right hy, ite_eq_left hx, one_mul]; simp
      · have hin : Sum.inl ⟨(x, y), hadj⟩ ∉ inParamSet G h := fun h' ↦
          hy ((mem_inParamSet_inl G).mp h').symm
        have hout : Sum.inl ⟨(x, y), hadj⟩ ∉ outParamSet G h := fun h' ↦
          hx ((mem_outParamSet_inl G).mp h').symm
        rw [ite_eq_right hin, ite_eq_right hout, ite_eq_right hy, ite_eq_right hx, mul_one,
          Units.val_one]
  rw [Finset.prod_apply, Units.coe_prod]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  · by_cases hy : y ∈ hiddenNeurons G
    · rw [dite_eq_left hy, Finset.prod_eq_single ⟨y, hy⟩
        (fun h _ hne ↦ ite_eq_right fun h' ↦ hne (Subtype.ext h'))
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp
    · rw [dite_eq_right hy]
      exact Finset.prod_eq_one fun h _ ↦ ite_eq_right (fun (h' : h.1 = y) ↦ hy (h' ▸ h.2))
  · by_cases hx : x ∈ hiddenNeurons G
    · rw [dite_eq_left hx, Finset.prod_eq_single ⟨x, hx⟩
        (fun h _ hne ↦ ite_eq_right fun h' ↦ hne (Subtype.ext h'))
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp
    · rw [dite_eq_right hx]
      exact Finset.prod_eq_one fun h _ ↦ ite_eq_right (fun (h' : h.1 = x) ↦ hx (h' ▸ h.2))

/-- Injectivity of the hidden-neuron rescaling product parameterization. -/
theorem prod_neuronRescaleUnit_inj {lam₁ lam₂ : HiddenNeuron G → ℝ}
    (hlam₁ : ∀ h, 0 < lam₁ h) (hlam₂ : ∀ h, 0 < lam₂ h)
    (heq : (∏ h : HiddenNeuron G, neuronRescaleUnit G h (posUnit (lam₁ h) (hlam₁ h))) =
      ∏ h : HiddenNeuron G, neuronRescaleUnit G h (posUnit (lam₂ h) (hlam₂ h))) :
    lam₁ = lam₂ := by
  ext h
  have hval := congrArg (fun d ↦ ((d (Sum.inr h) : ℝˣ) : ℝ)) heq
  simp only [prod_neuronRescaleUnit_apply_inr, coe_posUnit] at hval; exact hval

/-- Explicit characterization of `rescalingGroup G` as products of neuron-wise rescalings over
all hidden neurons. -/
theorem rescalingGroup_eq_prod {d : DagParam G → ℝˣ} :
    d ∈ rescalingGroup G ↔
      ∃ (lam : HiddenNeuron G → ℝ) (hlam : ∀ h, 0 < lam h),
        d = ∏ h : HiddenNeuron G, neuronRescaleUnit G h (posUnit (lam h) (hlam h)) := by
  let S : Subgroup (DagParam G → ℝˣ) :=
    { carrier := { x | ∃ (lam : HiddenNeuron G → ℝ) (hlam : ∀ h, 0 < lam h),
        x = ∏ h : HiddenNeuron G, neuronRescaleUnit G h (posUnit (lam h) (hlam h)) }
      one_mem' := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp⟩
      mul_mem' := by
        rintro x y ⟨lam₁, h₁, rfl⟩ ⟨lam₂, h₂, rfl⟩
        refine ⟨fun h ↦ lam₁ h * lam₂ h, fun h ↦ mul_pos (h₁ h) (h₂ h), ?_⟩
        rw [← Finset.prod_mul_distrib (s := Finset.univ)
          (f := fun h ↦ neuronRescaleUnit G h (posUnit (lam₁ h) (h₁ h)))]
        exact Finset.prod_congr rfl fun h _ ↦ by rw [posUnit_mul, neuronRescaleUnit_mul]
      inv_mem' := by
        rintro x ⟨lam, hlam, rfl⟩
        refine ⟨fun h ↦ (lam h)⁻¹, fun h ↦ inv_pos.mpr (hlam h), ?_⟩
        rw [← Finset.prod_inv_distrib (s := Finset.univ)
          (f := fun h ↦ neuronRescaleUnit G h (posUnit (lam h) (hlam h)))]
        exact Finset.prod_congr rfl fun h _ ↦ by rw [posUnit_inv, neuronRescaleUnit_inv] }
  constructor
  · intro hd
    have hle : rescalingGroup G ≤ S := by
      rw [rescalingGroup_def, Subgroup.closure_le]
      rintro x ⟨h₀, lam, hlam, rfl⟩
      refine ⟨fun h ↦ if h = h₀ then lam else 1, fun h ↦ ?_, ?_⟩
      · dsimp only; split_ifs <;> [exact hlam; exact zero_lt_one]
      · ext i; simp only [Finset.prod_apply]; symm
        rw [Finset.prod_eq_single h₀]
        · simp
        · intro h _ hne
          simp only [hne, ↓reduceIte, posUnit_one, neuronRescaleUnit_one, Pi.one_apply]
        · intro hnot; exact absurd (Finset.mem_univ h₀) hnot
    exact hle hd
  · rintro ⟨lam, hlam, rfl⟩
    exact Subgroup.prod_mem _ fun h _ ↦ neuronRescaleUnit_mem_rescalingGroup G h (hlam h)

/-- Every element of `rescalingGroup G` has a unique positive hidden-neuron rescaling vector. -/
theorem rescalingGroup_existsUnique {d : DagParam G → ℝˣ} (hd : d ∈ rescalingGroup G) :
    ∃! lam : HiddenNeuron G → ℝ, ∃ hlam : ∀ h, 0 < lam h,
      d = ∏ h : HiddenNeuron G, neuronRescaleUnit G h (posUnit (lam h) (hlam h)) := by
  obtain ⟨lam, hlam, rfl⟩ := (rescalingGroup_eq_prod G).mp hd
  exact ⟨lam, ⟨hlam, rfl⟩, fun _ ⟨hlam', heq⟩ ↦ prod_neuronRescaleUnit_inj G hlam' hlam heq.symm⟩

end RescalingGroup

/-! ### 3. Directed Output Paths, Path-Lifting, and Admissible Rescalings -/

section PathLifting

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- A directed path in `G` from an input or hidden neuron to an output neuron. -/
abbrev OutputPath : Type _ :=
  Σ (s : {v : V // v ∈ inNeurons G ∨ v ∈ hiddenNeurons G})
    (t : {v : V // v ∈ outNeurons G}), TauCeti.ArrowWalk G.AdjHom s.1 t.1

/-- Decidable equality on directed walks in `G`, scoped to `Papers.arxiv_2602_19799`. -/
scoped instance instDecidableEqArrowWalk (s t : V) :
    DecidableEq (TauCeti.ArrowWalk G.AdjHom s t) :=
  Function.Injective.decidableEq TauCeti.ArrowWalk.vertices_injective

/-- Decidable equality on `OutputPath G`, scoped to `Papers.arxiv_2602_19799`. -/
scoped instance instDecidableEqOutputPath : DecidableEq (OutputPath G) := inferInstance

noncomputable section

/-- Finiteness of directed walks between fixed endpoints in a finite acyclic digraph. -/
@[instance_reducible]
def fintypeArrowWalk (hG : G.IsAcyclic) (s t : V) :
    Fintype (TauCeti.ArrowWalk G.AdjHom s t) :=
  Fintype.ofInjective
    (fun p : TauCeti.ArrowWalk G.AdjHom s t ↦
      (⟨⟨p.vertices.length, Nat.lt_succ_of_le
          ((TauCeti.ArrowWalk.isPath_def p).mp (hG.isPath_arrowWalk p)).length_le_card⟩,
        fun i ↦ p.vertices[i]⟩ : Σ k : Fin (Fintype.card V + 1), Fin k → V))
    (by
      intro p q hpq
      have hlen : p.vertices.length = q.vertices.length :=
        Fin.ext_iff.mp (congrArg Sigma.fst hpq)
      apply TauCeti.ArrowWalk.vertices_injective
      refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
      let f : (Σ k : Fin (Fintype.card V + 1), Fin k → V) → Option V :=
        fun x ↦ if hlt : i < x.1.1 then some (x.2 ⟨i, hlt⟩) else none
      have hf := congrArg f hpq
      simp only [f, dite_eq_left hi₁, dite_eq_left hi₂, Option.some.injEq] at hf
      exact hf)

/-- Finiteness of `OutputPath G` on a finite acyclic digraph. -/
@[instance_reducible]
def fintypeOutputPath (hG : G.IsAcyclic) : Fintype (OutputPath G) :=
  let _ := fun s t ↦ fintypeArrowWalk G hG s t
  inferInstance

/-- Scoped `Fintype` instance on directed walks in a finite acyclic digraph. -/
scoped instance (priority := low) instFintypeArrowWalk [Fact G.IsAcyclic] (s t : V) :
    Fintype (TauCeti.ArrowWalk G.AdjHom s t) := fintypeArrowWalk G Fact.out s t

/-- Scoped `Fintype` instance on `OutputPath G` for a finite acyclic digraph. -/
scoped instance (priority := low) instFintypeOutputPath [Fact G.IsAcyclic] :
    Fintype (OutputPath G) := fintypeOutputPath G Fact.out

/-- The finite set of parameters (edge weights along `p`, plus the initial neuron's bias if
`p` starts at a hidden neuron) participating in path `p`. -/
def OutputPath.paramFinset (p : OutputPath G) : Finset (DagParam G) :=
  (p.2.2.arrows.map (fun a ↦ Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩)).toFinset ∪
    (if h : p.1.1 ∈ inNeurons G then ∅ else {Sum.inr ⟨p.1.1, p.1.2.resolve_left h⟩})
lemma OutputPath.paramFinset_def (p : OutputPath G) :
    p.paramFinset G =
      (p.2.2.arrows.map (fun a ↦ Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩)).toFinset ∪
        (if h : p.1.1 ∈ inNeurons G then ∅ else {Sum.inr ⟨p.1.1, p.1.2.resolve_left h⟩}) := rfl

/-- Product of edge weights along a directed walk `w`. -/
def walkEdgeProd (θ : DagParam G → ℝ) {s t : V} (w : TauCeti.ArrowWalk G.AdjHom s t) : ℝ :=
  (w.arrows.map (fun a ↦ θ (Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩))).prod
lemma walkEdgeProd_def (θ : DagParam G → ℝ) {s t : V} (w : TauCeti.ArrowWalk G.AdjHom s t) :
    walkEdgeProd G θ w =
      (w.arrows.map (fun a ↦ θ (Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩))).prod := rfl
@[simp] theorem walkEdgeProd_nil (θ : DagParam G → ℝ) (s : V) :
    walkEdgeProd G θ (TauCeti.ArrowWalk.nil s) = 1 := by simp [walkEdgeProd_def]
@[simp] theorem walkEdgeProd_cons (θ : DagParam G → ℝ) {s u t : V}
    (w : TauCeti.ArrowWalk G.AdjHom s u) (e : G.AdjHom u t) :
    walkEdgeProd G θ (w.cons e) = walkEdgeProd G θ w * θ (Sum.inl ⟨(u, t), e.down⟩) := by
  simp [walkEdgeProd_def]
@[simp] theorem walkEdgeProd_comp (θ : DagParam G → ℝ) {s u t : V}
    (w₁ : TauCeti.ArrowWalk G.AdjHom s u) (w₂ : TauCeti.ArrowWalk G.AdjHom u t) :
    walkEdgeProd G θ (w₁.comp w₂) = walkEdgeProd G θ w₁ * walkEdgeProd G θ w₂ := by
  simp [walkEdgeProd_def]

/-- Entry of the path-lifting map `Φ_p(θ)` associated to an output path `p`. -/
def pathLiftEntry (p : OutputPath G) (θ : DagParam G → ℝ) : ℝ :=
  (if h : p.1.1 ∈ inNeurons G then 1 else θ (Sum.inr ⟨p.1.1, p.1.2.resolve_left h⟩)) *
    walkEdgeProd G θ p.2.2
lemma pathLiftEntry_def (p : OutputPath G) (θ : DagParam G → ℝ) :
    pathLiftEntry G p θ =
      (if h : p.1.1 ∈ inNeurons G then 1 else θ (Sum.inr ⟨p.1.1, p.1.2.resolve_left h⟩)) *
        walkEdgeProd G θ p.2.2 := rfl

/-- The path-lifting map `Φ : (DagParam G → ℝ) → (OutputPath G → ℝ)`. -/
def pathLift (θ : DagParam G → ℝ) : OutputPath G → ℝ := fun p ↦ pathLiftEntry G p θ
lemma pathLift_def (θ : DagParam G → ℝ) : pathLift G θ = fun p ↦ pathLiftEntry G p θ := rfl
@[simp, grind =] theorem pathLift_apply (θ : DagParam G → ℝ) (p : OutputPath G) :
    pathLift G θ p = pathLiftEntry G p θ := rfl

private theorem edgeMap_injective :
    Function.Injective (fun a : Σ x y, G.AdjHom x y ↦
      (Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩ : DagParam G)) := by
  rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
  simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩; cases e₁; cases e₂; rfl

/-- Since every walk in an acyclic digraph is a simple path (no repeated edges), `pathLiftEntry`
equals the product of `θ` over the finite parameter set `p.paramFinset G`. -/
theorem pathLiftEntry_eq_prod (hG : G.IsAcyclic) (p : OutputPath G) (θ : DagParam G → ℝ) :
    pathLiftEntry G p θ = ∏ i ∈ p.paramFinset G, θ i := by
  rw [OutputPath.paramFinset_def, Finset.prod_union]
  · have hnodup : (p.2.2.arrows.map (fun a ↦
        (Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩ : DagParam G))).Nodup :=
      (hG.isPath_arrowWalk p.2.2).nodup_arrows.map (edgeMap_injective G)
    have hE : (∏ i ∈ (p.2.2.arrows.map (fun a ↦
        (Sum.inl ⟨(a.1, a.2.1), a.2.2.down⟩ : DagParam G))).toFinset, θ i) =
        walkEdgeProd G θ p.2.2 := by
      rw [List.prod_toFinset _ hnodup, List.map_map]; rfl
    have hB : (∏ i ∈ (if h : p.1.1 ∈ inNeurons G then (∅ : Finset (DagParam G))
        else {Sum.inr ⟨p.1.1, p.1.2.resolve_left h⟩}), θ i) =
        (if h : p.1.1 ∈ inNeurons G then 1 else θ (Sum.inr ⟨p.1.1, p.1.2.resolve_left h⟩)) := by
      split_ifs <;> simp
    rw [hE, hB, mul_comm, pathLiftEntry_def]
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [List.mem_toFinset, List.mem_map] at hi₁
    obtain ⟨a, -, rfl⟩ := hi₁
    split_ifs at hi₂ with h
    · exact Finset.notMem_empty _ hi₂
    · rw [Finset.mem_singleton] at hi₂; exact Sum.inl_ne_inr hi₂

private theorem walkEdgeProd_neuronRescaleUnit (hG : G.IsAcyclic) (h : HiddenNeuron G)
    (lam : ℝˣ) (θ : DagParam G → ℝ) {s t : V} (w : TauCeti.ArrowWalk G.AdjHom s t) :
    walkEdgeProd G (fun i ↦ (neuronRescaleUnit G h lam i : ℝ) * θ i) w =
      (if t = h.1 then (lam : ℝ) else 1) * (if s = h.1 then (lam⁻¹ : ℝ) else 1) *
        walkEdgeProd G θ w := by
  induction w with
  | nil => simp only [walkEdgeProd_nil, mul_one]; split_ifs <;> simp
  | @cons u t w e ih =>
    rw [walkEdgeProd_cons, ih, walkEdgeProd_cons]
    have hut : u ≠ t := hG.isLoopless.ne_of_adj e.down
    have h_edge : (neuronRescaleUnit G h lam (Sum.inl ⟨(u, t), e.down⟩) : ℝ) =
        (if t = h.1 then (lam : ℝ) else 1) * (if u = h.1 then (lam⁻¹ : ℝ) else 1) := by
      dsimp only [neuronRescaleUnit]
      by_cases ht : t = h.1
      · have hu : u ≠ h.1 := fun h' ↦ hut (h'.trans ht.symm)
        have hin : Sum.inl ⟨(u, t), e.down⟩ ∈ inParamSet G h := (mem_inParamSet_inl G).mpr ht
        rw [ite_eq_left hin, ite_eq_left ht, ite_eq_right hu, mul_one]
      · by_cases hu : u = h.1
        · have hin : Sum.inl ⟨(u, t), e.down⟩ ∉ inParamSet G h := fun h' ↦
            ht ((mem_inParamSet_inl G).mp h')
          have hout : Sum.inl ⟨(u, t), e.down⟩ ∈ outParamSet G h :=
            (mem_outParamSet_inl G).mpr hu
          rw [ite_eq_right hin, ite_eq_left hout, ite_eq_right ht, ite_eq_left hu, one_mul]; simp
        · have hin : Sum.inl ⟨(u, t), e.down⟩ ∉ inParamSet G h := fun h' ↦
            ht ((mem_inParamSet_inl G).mp h')
          have hout : Sum.inl ⟨(u, t), e.down⟩ ∉ outParamSet G h := fun h' ↦
            hu ((mem_outParamSet_inl G).mp h')
          rw [ite_eq_right hin, ite_eq_right hout, ite_eq_right ht, ite_eq_right hu, mul_one,
            Units.val_one]
    have h_cancel : (if u = h.1 then (lam⁻¹ : ℝ) else 1) * (if u = h.1 then (lam : ℝ) else 1) =
        1 := by split_ifs <;> simp
    rw [h_edge]
    linear_combination (walkEdgeProd G θ w * θ (Sum.inl ⟨(u, t), e.down⟩)) *
      (if t = h.1 then (lam : ℝ) else 1) * (if s = h.1 then (lam⁻¹ : ℝ) else 1) * h_cancel

private theorem pathLiftEntry_neuronRescaleUnit (hG : G.IsAcyclic) (h : HiddenNeuron G)
    (lam : ℝˣ) (p : OutputPath G) (θ : DagParam G → ℝ) :
    pathLiftEntry G p (fun i ↦ (neuronRescaleUnit G h lam i : ℝ) * θ i) =
      pathLiftEntry G p θ := by
  rw [pathLiftEntry_def, pathLiftEntry_def, walkEdgeProd_neuronRescaleUnit G hG h lam θ p.2.2]
  have ht_ne : p.2.1.1 ≠ h.1 := fun heq ↦
    notMem_outNeurons_of_mem_hiddenNeurons G h.2 (heq ▸ p.2.1.2)
  rw [ite_eq_right ht_ne, one_mul]
  by_cases hs : p.1.1 ∈ inNeurons G
  · have hs_ne : p.1.1 ≠ h.1 := fun heq ↦
      notMem_inNeurons_of_mem_hiddenNeurons G h.2 (heq ▸ hs)
    rw [dite_eq_left hs, dite_eq_left hs, ite_eq_right hs_ne, one_mul, one_mul]
  · rw [dite_eq_right hs, dite_eq_right hs]
    let s_hid : HiddenNeuron G := ⟨p.1.1, p.1.2.resolve_left hs⟩
    have h_bias : (neuronRescaleUnit G h lam (Sum.inr s_hid) : ℝ) =
        if p.1.1 = h.1 then (lam : ℝ) else 1 := by
      dsimp only [neuronRescaleUnit]
      by_cases heq : p.1.1 = h.1
      · have hin : Sum.inr s_hid ∈ inParamSet G h := (mem_inParamSet_inr G).mpr (Subtype.ext heq)
        rw [ite_eq_left hin, ite_eq_left heq]
      · have hin : Sum.inr s_hid ∉ inParamSet G h := fun h' ↦
          heq (congrArg Subtype.val ((mem_inParamSet_inr G).mp h'))
        simp [hin, heq]
    have h_cancel : (if p.1.1 = h.1 then (lam : ℝ) else 1) *
        (if p.1.1 = h.1 then (lam⁻¹ : ℝ) else 1) = 1 := by split_ifs <;> simp
    rw [h_bias]
    linear_combination (θ (Sum.inr s_hid) * walkEdgeProd G θ p.2.2) * h_cancel

/-- Invariance of the path-lifting map `Φ` under the rescaling symmetry group `D`:
`Φ(d * θ) = Φ(θ)` for all `d ∈ rescalingGroup G`. -/
theorem pathLift_rescale (hG : G.IsAcyclic) {d : DagParam G → ℝˣ} (hd : d ∈ rescalingGroup G)
    (θ : DagParam G → ℝ) :
    pathLift G (fun i ↦ (d i : ℝ) * θ i) = pathLift G θ := by
  induction hd using Subgroup.closure_induction generalizing θ with
  | mem x hx =>
    obtain ⟨h, lam, hlam, rfl⟩ := hx
    ext p; exact pathLiftEntry_neuronRescaleUnit G hG h (posUnit lam hlam) p θ
  | one => ext p; simp
  | mul x y _ _ ihx ihy =>
    calc
      pathLift G (fun i ↦ ((x * y) i : ℝ) * θ i)
        = pathLift G (fun i ↦ (x i : ℝ) * ((y i : ℝ) * θ i)) := by
          congr 1; ext i; rw [Pi.mul_apply, Units.val_mul, mul_assoc]
      _ = pathLift G (fun i ↦ (y i : ℝ) * θ i) := ihx _
      _ = pathLift G θ := ihy θ
  | inv x _ ihx =>
    rw [← ihx (fun i ↦ ((x⁻¹ i : ℝˣ) : ℝ) * θ i)]
    congr 1; ext i; rw [Pi.inv_apply]; simp

/-- The set `Φ⁻¹(1)⁺` of strictly positive parameter rescaling vectors whose path-lifting equals
the all-ones vector. -/
def admissibleRescalingSet : Set (DagParam G → ℝ) :=
  { d | (∀ i, 0 < d i) ∧ pathLift G d = fun _ ↦ 1 }

lemma admissibleRescalingSet_def :
    admissibleRescalingSet G = { d | (∀ i, 0 < d i) ∧ pathLift G d = fun _ ↦ 1 } := rfl

@[simp, grind =] theorem mem_admissibleRescalingSet_iff {d : DagParam G → ℝ} :
    d ∈ admissibleRescalingSet G ↔ (∀ i, 0 < d i) ∧ pathLift G d = fun _ ↦ 1 := .rfl

private theorem pathLift_one : pathLift G (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext p; rw [pathLift_apply, pathLiftEntry_def]
  have h1 : walkEdgeProd G (fun _ ↦ 1) p.2.2 = 1 := by
    rw [walkEdgeProd_def]
    exact List.prod_eq_one fun x hx ↦ by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; rfl
  rw [h1, mul_one]; split_ifs <;> rfl

/-- Characterization `D = Φ⁻¹(1)⁺`: a real parameter vector `d` arises from an element of
`rescalingGroup G` if and only if `d` is strictly positive and `pathLift G d = 1`. -/
theorem rescalingGroup_eq_admissibleRescalingSet (hG : G.IsAcyclic) (d : DagParam G → ℝ) :
    (∃ g ∈ rescalingGroup G, (fun i ↦ (g i : ℝ)) = d) ↔ d ∈ admissibleRescalingSet G := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · obtain ⟨lam, hlam, rfl⟩ := (rescalingGroup_eq_prod G).mp hg
      dsimp only; rw [Finset.prod_apply, Units.coe_prod]
      refine Finset.prod_pos fun h _ ↦ ?_
      dsimp only [neuronRescaleUnit]
      split_ifs <;> [exact hlam h; exact inv_pos.mpr (hlam h); exact zero_lt_one]
    · have hresc := pathLift_rescale G hG hg (fun _ ↦ 1)
      simpa only [mul_one, pathLift_one] using hresc
  · rintro ⟨hd_pos, hd_phi⟩
    let lam : HiddenNeuron G → ℝ := fun h ↦ d (Sum.inr h)
    have hlam : ∀ h, 0 < lam h := fun h ↦ hd_pos (Sum.inr h)
    let g : DagParam G → ℝˣ :=
      ∏ h : HiddenNeuron G, neuronRescaleUnit G h (posUnit (lam h) (hlam h))
    refine ⟨g, (rescalingGroup_eq_prod G).mpr ⟨lam, hlam, rfl⟩, ?_⟩
    ext i
    rcases i with ⟨⟨u, v⟩, hadj⟩ | h
    · dsimp only [g]
      rw [prod_neuronRescaleUnit_apply_inl G hG _ hadj]
      rcases mem_inNeurons_or_hiddenNeurons_of_adj G hadj with hu_in | hu_hid <;>
        rcases mem_outNeurons_or_hiddenNeurons_of_adj G hadj with hv_out | hv_hid
      · have hu_not_hid : u ∉ hiddenNeurons G := fun h' ↦
          notMem_inNeurons_of_mem_hiddenNeurons G h' hu_in
        have hv_not_hid : v ∉ hiddenNeurons G := fun h' ↦
          notMem_outNeurons_of_mem_hiddenNeurons G h' hv_out
        rw [dite_eq_right hv_not_hid, dite_eq_right hu_not_hid, mul_one]
        let p : OutputPath G :=
          ⟨⟨u, Or.inl hu_in⟩, ⟨v, hv_out⟩, (TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩⟩
        have hp : pathLift G d p = 1 := congrFun hd_phi p
        simpa [p, pathLift_apply, pathLiftEntry_def, hu_in] using hp.symm
      · have hu_not_hid : u ∉ hiddenNeurons G := fun h' ↦
          notMem_inNeurons_of_mem_hiddenNeurons G h' hu_in
        rw [dite_eq_left hv_hid, dite_eq_right hu_not_hid, mul_one, coe_posUnit]
        obtain ⟨t, ht_out, ⟨q⟩⟩ := exists_mem_outNeurons_arrowWalk G hG v
        let p' : OutputPath G := ⟨⟨v, Or.inr hv_hid⟩, ⟨t, ht_out⟩, q⟩
        have hp' : pathLift G d p' = 1 := congrFun hd_phi p'
        have hv_not_in : v ∉ inNeurons G := notMem_inNeurons_of_mem_hiddenNeurons G hv_hid
        simp only [p', pathLift_apply, pathLiftEntry_def, dite_eq_right hv_not_in] at hp'
        let w := ((TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩).comp q
        let p : OutputPath G := ⟨⟨u, Or.inl hu_in⟩, ⟨t, ht_out⟩, w⟩
        have hp : pathLift G d p = 1 := congrFun hd_phi p
        simp only [p, w, pathLift_apply, pathLiftEntry_def, dite_eq_left hu_in, one_mul,
          walkEdgeProd_comp, walkEdgeProd_cons, walkEdgeProd_nil] at hp
        calc
          lam ⟨v, hv_hid⟩
            = d (Sum.inr ⟨v, hv_hid⟩) * (d (Sum.inl ⟨(u, v), hadj⟩) * walkEdgeProd G d q) := by
              dsimp [lam]; rw [hp, mul_one]
          _ = d (Sum.inl ⟨(u, v), hadj⟩) := by rw [mul_left_comm, hp', mul_one]
      · have hv_not_hid : v ∉ hiddenNeurons G := fun h' ↦
          notMem_outNeurons_of_mem_hiddenNeurons G h' hv_out
        rw [dite_eq_right hv_not_hid, dite_eq_left hu_hid, one_mul]
        let p : OutputPath G :=
          ⟨⟨u, Or.inr hu_hid⟩, ⟨v, hv_out⟩, (TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩⟩
        have hp : pathLift G d p = 1 := congrFun hd_phi p
        have hu_not_in : u ∉ inNeurons G := notMem_inNeurons_of_mem_hiddenNeurons G hu_hid
        simp only [p, pathLift_apply, pathLiftEntry_def, dite_eq_right hu_not_in,
          walkEdgeProd_cons, walkEdgeProd_nil, one_mul] at hp
        simpa [lam] using (eq_inv_of_mul_eq_one_right hp).symm
      · rw [dite_eq_left hv_hid, dite_eq_left hu_hid, coe_posUnit]
        obtain ⟨t, ht_out, ⟨q⟩⟩ := exists_mem_outNeurons_arrowWalk G hG v
        let p' : OutputPath G := ⟨⟨v, Or.inr hv_hid⟩, ⟨t, ht_out⟩, q⟩
        have hp' : pathLift G d p' = 1 := congrFun hd_phi p'
        have hv_not_in : v ∉ inNeurons G := notMem_inNeurons_of_mem_hiddenNeurons G hv_hid
        simp only [p', pathLift_apply, pathLiftEntry_def, dite_eq_right hv_not_in] at hp'
        let w := ((TauCeti.ArrowWalk.nil u).cons ⟨hadj⟩).comp q
        let p : OutputPath G := ⟨⟨u, Or.inr hu_hid⟩, ⟨t, ht_out⟩, w⟩
        have hp : pathLift G d p = 1 := congrFun hd_phi p
        have hu_not_in : u ∉ inNeurons G := notMem_inNeurons_of_mem_hiddenNeurons G hu_hid
        simp only [p, w, pathLift_apply, pathLiftEntry_def, dite_eq_right hu_not_in,
          walkEdgeProd_comp, walkEdgeProd_cons, walkEdgeProd_nil, one_mul] at hp
        have hlam_u_ne : lam ⟨u, hu_hid⟩ ≠ 0 := (hlam ⟨u, hu_hid⟩).ne'
        have hinv : ((posUnit (lam ⟨u, hu_hid⟩) (hlam ⟨u, hu_hid⟩) : ℝˣ) : ℝ)⁻¹ =
            (lam ⟨u, hu_hid⟩)⁻¹ := by simp
        rw [hinv]
        calc
          lam ⟨v, hv_hid⟩ * (lam ⟨u, hu_hid⟩)⁻¹
            = (lam ⟨u, hu_hid⟩)⁻¹ * lam ⟨v, hv_hid⟩ *
                (d (Sum.inr ⟨u, hu_hid⟩) * (d (Sum.inl ⟨(u, v), hadj⟩) * walkEdgeProd G d q)) := by
              rw [hp, mul_one]; ring
          _ = ((lam ⟨u, hu_hid⟩)⁻¹ * lam ⟨u, hu_hid⟩) *
                (d (Sum.inl ⟨(u, v), hadj⟩) * (d (Sum.inr ⟨v, hv_hid⟩) * walkEdgeProd G d q)) := by
              dsimp [lam]; ring
          _ = d (Sum.inl ⟨(u, v), hadj⟩) := by
              rw [inv_mul_cancel₀ hlam_u_ne, one_mul, hp', mul_one]
    · dsimp only [g, lam]; rw [prod_neuronRescaleUnit_apply_inr, coe_posUnit]

/-- Matrix representation of the rescaling symmetry group `D` as diagonal matrices. -/
def rescalingMatrixSet : Set (Matrix (DagParam G) (DagParam G) ℝ) :=
  { M | ∃ g ∈ rescalingGroup G, M = Matrix.diagonal (fun i ↦ (g i : ℝ)) }
lemma rescalingMatrixSet_def :
    rescalingMatrixSet G =
      { M | ∃ g ∈ rescalingGroup G, M = Matrix.diagonal (fun i ↦ (g i : ℝ)) } := rfl

/-- Matrix representation of `Φ⁻¹(1)⁺` as diagonal matrices with strictly positive entries. -/
def admissibleMatrixSet : Set (Matrix (DagParam G) (DagParam G) ℝ) :=
  { M | ∃ d ∈ admissibleRescalingSet G, M = Matrix.diagonal d }
lemma admissibleMatrixSet_def :
    admissibleMatrixSet G = { M | ∃ d ∈ admissibleRescalingSet G, M = Matrix.diagonal d } := rfl

/-- Equality of diagonal matrix sets `D = Φ⁻¹(1)⁺`. -/
theorem rescalingMatrixSet_eq_admissibleMatrixSet (hG : G.IsAcyclic) :
    rescalingMatrixSet G = admissibleMatrixSet G := by
  ext M
  simp only [rescalingMatrixSet_def, admissibleMatrixSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun i ↦ (g i : ℝ),
      (rescalingGroup_eq_admissibleRescalingSet G hG _).mp ⟨g, hg, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (rescalingGroup_eq_admissibleRescalingSet G hG d).mpr hd
    exact ⟨g, hg, rfl⟩

/-- A diagonal matrix `Matrix.diagonal d` belongs to `rescalingMatrixSet G` if and only if
`d ∈ admissibleRescalingSet G`. -/
theorem diagonal_mem_rescalingMatrixSet_iff (hG : G.IsAcyclic) (d : DagParam G → ℝ) :
    Matrix.diagonal d ∈ rescalingMatrixSet G ↔ d ∈ admissibleRescalingSet G := by
  rw [rescalingMatrixSet_eq_admissibleMatrixSet G hG]
  refine ⟨?_, fun hd ↦ ⟨d, hd, rfl⟩⟩
  rintro ⟨d', hd', heq⟩
  have hdiag : d = d' := by
    ext i; simpa using congrArg (fun M : Matrix (DagParam G) (DagParam G) ℝ ↦ M i i) heq
  exact hdiag ▸ hd'

end
end PathLifting

/-! ### 4. DAG ReLU Evaluation, Output Factorization, Jacobian, and NTK Decoupling -/

section WellFoundedAdj

/-- Well-foundedness of the directed adjacency relation `G.Adj` on a finite acyclic digraph. -/
theorem wellFounded_adj {V : Type*} [Finite V] (G : Digraph V) (hG : G.IsAcyclic) :
    WellFounded G.Adj := by
  have : IsTrans V (Relation.TransGen G.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : Std.Irrefl (Relation.TransGen G.Adj) := ⟨hG⟩
  exact Subrelation.wf Relation.TransGen.single
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.Adj))

end WellFoundedAdj

section DagEvaluationAndJacobian

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

noncomputable section

/-- Forward evaluation of a DAG ReLU neural network with parameters `θ` and input `x`. -/
def evalDagNet (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) : V → ℝ :=
  (wellFounded_adj G hG).fix fun v ih ↦
    if v ∈ inNeurons G then x v
    else if hv : v ∈ hiddenNeurons G then
      Real.relu (θ (Sum.inr ⟨v, hv⟩) +
        ∑ u : V, if hadj : G.Adj u v then θ (Sum.inl ⟨(u, v), hadj⟩) * ih u hadj else 0)
    else
      ∑ u : V, if hadj : G.Adj u v then θ (Sum.inl ⟨(u, v), hadj⟩) * ih u hadj else 0

lemma evalDagNet_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) :
    evalDagNet G hG θ x = (wellFounded_adj G hG).fix fun v ih ↦
      if v ∈ inNeurons G then x v
      else if hv : v ∈ hiddenNeurons G then
        Real.relu (θ (Sum.inr ⟨v, hv⟩) +
          ∑ u : V, if hadj : G.Adj u v then θ (Sum.inl ⟨(u, v), hadj⟩) * ih u hadj else 0)
      else
        ∑ u : V, if hadj : G.Adj u v then θ (Sum.inl ⟨(u, v), hadj⟩) * ih u hadj else 0 := rfl

theorem evalDagNet_eq (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) (v : V) :
    evalDagNet G hG θ x v =
      if v ∈ inNeurons G then x v
      else if hv : v ∈ hiddenNeurons G then
        Real.relu (θ (Sum.inr ⟨v, hv⟩) +
          ∑ u : V, if hadj : G.Adj u v then
            θ (Sum.inl ⟨(u, v), hadj⟩) * evalDagNet G hG θ x u else 0)
      else
        ∑ u : V, if hadj : G.Adj u v then
          θ (Sum.inl ⟨(u, v), hadj⟩) * evalDagNet G hG θ x u else 0 :=
  (wellFounded_adj G hG).fix_eq _ v

@[simp] theorem evalDagNet_of_mem_inNeurons (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ)
    {v : V} (hv : v ∈ inNeurons G) : evalDagNet G hG θ x v = x v := by
  rw [evalDagNet_eq, ite_eq_left hv]

@[simp] theorem evalDagNet_of_mem_hiddenNeurons (hG : G.IsAcyclic) (θ : DagParam G → ℝ)
    (x : V → ℝ) {v : V} (hv : v ∈ hiddenNeurons G) :
    evalDagNet G hG θ x v =
      Real.relu (θ (Sum.inr ⟨v, hv⟩) +
        ∑ u : V, if hadj : G.Adj u v then
          θ (Sum.inl ⟨(u, v), hadj⟩) * evalDagNet G hG θ x u else 0) := by
  rw [evalDagNet_eq, ite_eq_right (notMem_inNeurons_of_mem_hiddenNeurons G hv), dite_eq_left hv]

@[simp] theorem evalDagNet_of_mem_outNeurons_sdiff_inNeurons (hG : G.IsAcyclic)
    (θ : DagParam G → ℝ) (x : V → ℝ) {v : V} (hv : v ∈ outNeurons G \ inNeurons G) :
    evalDagNet G hG θ x v =
      ∑ u : V, if hadj : G.Adj u v then
        θ (Sum.inl ⟨(u, v), hadj⟩) * evalDagNet G hG θ x u else 0 := by
  rw [Finset.mem_sdiff] at hv
  rw [evalDagNet_eq, ite_eq_right hv.2,
    dite_eq_right fun h' ↦ notMem_outNeurons_of_mem_hiddenNeurons G h' hv.1]

/-- Rescaling equivariance of DAG ReLU evaluation: rescaling parameters by `d ∈ rescalingGroup G`
multiplies each hidden neuron's activation by `lam h` and leaves non-hidden neurons unchanged. -/
theorem evalDagNet_rescale (hG : G.IsAcyclic) {d : DagParam G → ℝˣ} (hd : d ∈ rescalingGroup G)
    (θ : DagParam G → ℝ) (x : V → ℝ) :
    ∃ (lam : HiddenNeuron G → ℝ), (∀ h, 0 < lam h) ∧
      ∀ v : V, evalDagNet G hG (fun i ↦ (d i : ℝ) * θ i) x v =
        (if hv : v ∈ hiddenNeurons G then lam ⟨v, hv⟩ else 1) * evalDagNet G hG θ x v := by
  obtain ⟨lam, hlam, rfl⟩ := (rescalingGroup_eq_prod G).mp hd
  refine ⟨lam, hlam, fun v ↦ ?_⟩
  let g : DagParam G → ℝˣ := ∏ h : HiddenNeuron G, neuronRescaleUnit G h (posUnit (lam h) (hlam h))
  let θ' : DagParam G → ℝ := fun i ↦ (g i : ℝ) * θ i
  change evalDagNet G hG θ' x v = _
  induction v using (wellFounded_adj G hG).induction with
  | h v ih =>
    have hsum : (∑ u : V, if hadj : G.Adj u v then
        θ' (Sum.inl ⟨(u, v), hadj⟩) * evalDagNet G hG θ' x u else 0) =
        (if hv : v ∈ hiddenNeurons G then lam ⟨v, hv⟩ else 1) *
          (∑ u : V, if hadj : G.Adj u v then
            θ (Sum.inl ⟨(u, v), hadj⟩) * evalDagNet G hG θ x u else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hadj : G.Adj u v
      · rw [dite_eq_left hadj, dite_eq_left hadj, ih u hadj]
        have hd_edge : (g (Sum.inl ⟨(u, v), hadj⟩) : ℝ) =
            (if hv : v ∈ hiddenNeurons G then lam ⟨v, hv⟩ else 1) *
              (if hu : u ∈ hiddenNeurons G then (lam ⟨u, hu⟩)⁻¹ else 1) := by
          dsimp only [g]
          simpa using prod_neuronRescaleUnit_apply_inl G hG
            (fun h ↦ posUnit (lam h) (hlam h)) hadj
        have h_cancel : (if hu : u ∈ hiddenNeurons G then (lam ⟨u, hu⟩)⁻¹ else 1) *
            (if hu : u ∈ hiddenNeurons G then lam ⟨u, hu⟩ else 1) = 1 := by
          split_ifs with hu
          · exact inv_mul_cancel₀ (hlam ⟨u, hu⟩).ne'
          · exact one_mul 1
        dsimp [θ']; rw [hd_edge]
        linear_combination (if hv : v ∈ hiddenNeurons G then lam ⟨v, hv⟩ else 1) *
          (θ (Sum.inl ⟨(u, v), hadj⟩) * evalDagNet G hG θ x u) * h_cancel
      · rw [dite_eq_right hadj, dite_eq_right hadj, mul_zero]
    by_cases hv_in : v ∈ inNeurons G
    · have hv_not_hid : v ∉ hiddenNeurons G := fun h' ↦
        notMem_inNeurons_of_mem_hiddenNeurons G h' hv_in
      rw [evalDagNet_of_mem_inNeurons G hG θ' x hv_in,
        evalDagNet_of_mem_inNeurons G hG θ x hv_in, dite_eq_right hv_not_hid, one_mul]
    · by_cases hv_hid : v ∈ hiddenNeurons G
      · rw [evalDagNet_of_mem_hiddenNeurons G hG θ' x hv_hid,
          evalDagNet_of_mem_hiddenNeurons G hG θ x hv_hid,
          dite_eq_left hv_hid, hsum, dite_eq_left hv_hid]
        have h_bias : θ' (Sum.inr ⟨v, hv_hid⟩) =
            lam ⟨v, hv_hid⟩ * θ (Sum.inr ⟨v, hv_hid⟩) := by
          dsimp only [θ', g]; rw [prod_neuronRescaleUnit_apply_inr, coe_posUnit]
        rw [h_bias, ← mul_add, Real.relu_smul_of_nonneg (hlam ⟨v, hv_hid⟩).le]
      · have hv_out : v ∈ outNeurons G \ inNeurons G := by
          rw [Finset.mem_sdiff]; refine ⟨?_, hv_in⟩
          by_contra hv_not_out; exact hv_hid (by simp [hiddenNeurons_def, hv_in, hv_not_out])
        rw [evalDagNet_of_mem_outNeurons_sdiff_inNeurons G hG θ' x hv_out,
          evalDagNet_of_mem_outNeurons_sdiff_inNeurons G hG θ x hv_out,
          dite_eq_right hv_hid, hsum, dite_eq_right hv_hid, one_mul]

/-- Output invariance of DAG ReLU evaluation under `rescalingGroup G`: for every output neuron
`v ∈ outNeurons G`, `evalDagNet G hG (d * θ) x v = evalDagNet G hG θ x v`. -/
theorem evalDagNet_rescale_of_mem_outNeurons (hG : G.IsAcyclic) {d : DagParam G → ℝˣ}
    (hd : d ∈ rescalingGroup G) (θ : DagParam G → ℝ) (x : V → ℝ) {v : V}
    (hv : v ∈ outNeurons G) :
    evalDagNet G hG (fun i ↦ (d i : ℝ) * θ i) x v = evalDagNet G hG θ x v := by
  obtain ⟨lam, -, h_eq⟩ := evalDagNet_rescale G hG hd θ x
  rw [h_eq v, dite_eq_right (fun h' ↦ notMem_outNeurons_of_mem_hiddenNeurons G h' hv), one_mul]

/-- Pre-activation of a hidden neuron `h` in the DAG ReLU network. -/
def preActivation (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) (h : HiddenNeuron G) : ℝ :=
  θ (Sum.inr h) +
    ∑ u : V, if hadj : G.Adj u h.1 then
      θ (Sum.inl ⟨(u, h.1), hadj⟩) * evalDagNet G hG θ x u else 0
lemma preActivation_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ)
    (h : HiddenNeuron G) :
    preActivation G hG θ x h =
      θ (Sum.inr h) +
        ∑ u : V, if hadj : G.Adj u h.1 then
          θ (Sum.inl ⟨(u, h.1), hadj⟩) * evalDagNet G hG θ x u else 0 := rfl

/-- Active-neuron indicator factor at vertex `u`: `1` if `u` is a hidden neuron with strictly
positive pre-activation, `0` if `u` is a hidden neuron with non-positive pre-activation, and `1`
if `u` is an input or output neuron. -/
def vertexActiveFactor (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) (u : V) : ℝ :=
  if hu : u ∈ hiddenNeurons G then
    if 0 < preActivation G hG θ x ⟨u, hu⟩ then 1 else 0
  else 1
lemma vertexActiveFactor_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) (u : V) :
    vertexActiveFactor G hG θ x u =
      if hu : u ∈ hiddenNeurons G then
        if 0 < preActivation G hG θ x ⟨u, hu⟩ then 1 else 0
      else 1 := rfl

private theorem vertexActiveFactor_mul_preActivation (hG : G.IsAcyclic) (θ : DagParam G → ℝ)
    (x : V → ℝ) (h : HiddenNeuron G) :
    vertexActiveFactor G hG θ x h.1 * preActivation G hG θ x h =
      Real.relu (preActivation G hG θ x h) := by
  rw [vertexActiveFactor_def, dite_eq_left h.2]
  split_ifs with hpos
  · rw [one_mul, Real.relu_of_nonneg hpos.le]
  · push Not at hpos; rw [zero_mul, Real.relu_of_nonpos hpos]

/-- Data-dependent path activation-and-input coefficient for output neuron `v` and path `p`:
equals `0` when `p` does not end at `v`, and otherwise equals the product of active-neuron
indicators along `p` times `(if p.1.1 ∈ inNeurons G then x p.1.1 else 1)`. -/
def pathInputCoeff (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ)
    (v : V) (p : OutputPath G) : ℝ :=
  if p.2.1 = v then
    (p.2.2.vertices.map (vertexActiveFactor G hG θ x)).prod *
      (if p.1.1 ∈ inNeurons G then x p.1.1 else 1)
  else 0

lemma pathInputCoeff_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ)
    (v : V) (p : OutputPath G) :
    pathInputCoeff G hG θ x v p =
      if p.2.1 = v then
        (p.2.2.vertices.map (vertexActiveFactor G hG θ x)).prod *
          (if p.1.1 ∈ inNeurons G then x p.1.1 else 1)
      else 0 := rfl

private abbrev StartWalk (v : V) : Type _ :=
  Σ (s : {u : V // u ∈ inNeurons G ∨ u ∈ hiddenNeurons G}), TauCeti.ArrowWalk G.AdjHom s.1 v

@[instance_reducible]
private def fintypeStartWalk (hG : G.IsAcyclic) (v : V) : Fintype (StartWalk G v) :=
  let _ := fun s ↦ fintypeArrowWalk G hG s v
  inferInstance
private instance (priority := low) instFintypeStartWalk [Fact G.IsAcyclic] (v : V) :
    Fintype (StartWalk G v) := fintypeStartWalk G Fact.out v

private def walkTerm (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) {v : V}
    (sw : StartWalk G v) : ℝ :=
  (if h : sw.1.1 ∈ inNeurons G then 1 else θ (Sum.inr ⟨sw.1.1, sw.1.2.resolve_left h⟩)) *
    walkEdgeProd G θ sw.2 *
    (sw.2.vertices.map (vertexActiveFactor G hG θ x)).prod *
    (if sw.1.1 ∈ inNeurons G then x sw.1.1 else 1)

private def startWalkEquivOfIn (v : V) (hv_in : v ∈ inNeurons G) : StartWalk G v ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨v, Or.inl hv_in⟩, TauCeti.ArrowWalk.nil v⟩
  left_inv := by
    rintro ⟨s, w⟩
    cases w with
    | nil => rfl
    | @cons u _ q e => exact False.elim ((mem_inNeurons_iff G).mp hv_in u e.down)
  right_inv _ := rfl

private def startWalkEquivOfHidden (v : V) (hv_hid : v ∈ hiddenNeurons G) :
    StartWalk G v ≃ Unit ⊕ (Σ e : {u : V // G.Adj u v}, StartWalk G e.1) where
  toFun := by
    rintro ⟨s, w⟩
    cases w with
    | nil => exact Sum.inl ()
    | @cons u _ q e => exact Sum.inr ⟨⟨u, e.down⟩, ⟨s, q⟩⟩
  invFun := by
    rintro (⟨⟩ | ⟨⟨u, hadj⟩, ⟨s, q⟩⟩)
    · exact ⟨⟨v, Or.inr hv_hid⟩, TauCeti.ArrowWalk.nil v⟩
    · exact ⟨s, q.cons ⟨hadj⟩⟩
  left_inv := by rintro ⟨s, w⟩; cases w <;> rfl
  right_inv := by rintro (⟨⟩ | ⟨⟨u, hadj⟩, ⟨s, q⟩⟩) <;> rfl

private def startWalkEquivOfNotHidden (v : V) (hv_in : v ∉ inNeurons G)
    (hv_hid : v ∉ hiddenNeurons G) :
    StartWalk G v ≃ Σ e : {u : V // G.Adj u v}, StartWalk G e.1 where
  toFun := by
    rintro ⟨s, w⟩
    cases w with
    | nil => exact False.elim (s.2.elim hv_in hv_hid)
    | @cons u _ q e => exact ⟨⟨u, e.down⟩, ⟨s, q⟩⟩
  invFun := by rintro ⟨⟨u, hadj⟩, ⟨s, q⟩⟩; exact ⟨s, q.cons ⟨hadj⟩⟩
  left_inv := by
    rintro ⟨s, w⟩
    cases w with
    | nil => exact False.elim (s.2.elim hv_in hv_hid)
    | cons q e => rfl
  right_inv := by rintro ⟨⟨u, hadj⟩, ⟨s, q⟩⟩; rfl

private def outputPathAtEquiv (v : V) (hv_out : v ∈ outNeurons G) :
    { p : OutputPath G // p.2.1 = v } ≃ StartWalk G v where
  toFun := by rintro ⟨⟨s, t, w⟩, ht⟩; exact ⟨s, ht ▸ w⟩
  invFun := by rintro ⟨s, w⟩; exact ⟨⟨s, ⟨v, hv_out⟩, w⟩, rfl⟩
  left_inv := by rintro ⟨⟨s, ⟨t, ht_out⟩, w⟩, ht⟩; dsimp at ht; subst ht; rfl
  right_inv := by rintro ⟨s, w⟩; rfl

private theorem sum_eq_sum_subtype_of_eq_zero {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (f : α → ℝ) (hf : ∀ a, ¬ p a → f a = 0) :
    ∑ a : α, f a = ∑ a : {a : α // p a}, f a.1 := by
  have h1 : ∑ a : α, f a = ∑ a : α, if p a then f a else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by by_cases ha : p a <;> simp [ha, hf a]
  rw [h1, ← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ Finset.mem_filter_univ _) f

private theorem walkTerm_cons (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) {u v : V}
    (hadj : G.Adj u v) (sw : StartWalk G u) :
    walkTerm G hG θ x ⟨sw.1, sw.2.cons ⟨hadj⟩⟩ =
      vertexActiveFactor G hG θ x v * θ (Sum.inl ⟨(u, v), hadj⟩) * walkTerm G hG θ x sw := by
  simp only [walkTerm, walkEdgeProd_cons, TauCeti.ArrowWalk.vertices_cons,
    List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]
  ring

private theorem evalDagNet_eq_sum_startWalk [Fact G.IsAcyclic] (θ : DagParam G → ℝ) (x : V → ℝ)
    (v : V) :
    evalDagNet G Fact.out θ x v = ∑ sw : StartWalk G v, walkTerm G Fact.out θ x sw := by
  induction v using (wellFounded_adj G Fact.out).induction with
  | h v ih =>
    have h_edge_sum : (∑ u : V, if hadj : G.Adj u v then
        θ (Sum.inl ⟨(u, v), hadj⟩) * evalDagNet G Fact.out θ x u else 0) =
        ∑ e : {u : V // G.Adj u v},
          θ (Sum.inl ⟨(e.1, v), e.2⟩) * evalDagNet G Fact.out θ x e.1 := by
      rw [sum_eq_sum_subtype_of_eq_zero (fun u ↦ G.Adj u v) _ (fun u hu ↦ dite_eq_right hu)]
      exact Finset.sum_congr rfl fun e _ ↦ dite_eq_left e.2
    by_cases hv_in : v ∈ inNeurons G
    · have hv_not_hid : v ∉ hiddenNeurons G := fun h' ↦
        notMem_inNeurons_of_mem_hiddenNeurons G h' hv_in
      rw [evalDagNet_of_mem_inNeurons G Fact.out θ x hv_in,
        Fintype.sum_equiv (startWalkEquivOfIn G v hv_in) (walkTerm G Fact.out θ x) (fun _ ↦ x v)
          (fun ⟨s, w⟩ ↦ by
            cases w with
            | nil => simp [walkTerm, vertexActiveFactor_def, hv_in, hv_not_hid]
            | @cons u _ q e => exact False.elim ((mem_inNeurons_iff G).mp hv_in u e.down)),
        Fintype.sum_unique]
    · have h_sub : (∑ e : {u : V // G.Adj u v},
          ∑ sw : StartWalk G e.1, walkTerm G Fact.out θ x ⟨sw.1, sw.2.cons ⟨e.2⟩⟩) =
          vertexActiveFactor G Fact.out θ x v *
            ∑ e : {u : V // G.Adj u v},
              θ (Sum.inl ⟨(e.1, v), e.2⟩) * evalDagNet G Fact.out θ x e.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp_rw [walkTerm_cons G Fact.out θ x e.2, mul_assoc]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ih e.1 e.2]
      by_cases hv_hid : v ∈ hiddenNeurons G
      · rw [Fintype.sum_equiv (startWalkEquivOfHidden G v hv_hid) (walkTerm G Fact.out θ x)
          (fun z ↦ match z with
            | Sum.inl () => vertexActiveFactor G Fact.out θ x v * θ (Sum.inr ⟨v, hv_hid⟩)
            | Sum.inr ⟨e, sw⟩ => walkTerm G Fact.out θ x ⟨sw.1, sw.2.cons ⟨e.2⟩⟩)
          (fun ⟨s, w⟩ ↦ by
            cases w with
            | nil =>
              simp only [startWalkEquivOfHidden, Equiv.coe_fn_mk, walkTerm, dite_eq_right hv_in,
                ite_eq_right hv_in, walkEdgeProd_nil, TauCeti.ArrowWalk.vertices_nil,
                List.map_singleton, List.prod_singleton, mul_one]
              rw [mul_comm]
            | cons q e => rfl)]
        rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma, h_sub,
          ← h_edge_sum, ← mul_add, evalDagNet_of_mem_hiddenNeurons G Fact.out θ x hv_hid,
          ← preActivation_def G Fact.out θ x ⟨v, hv_hid⟩,
          vertexActiveFactor_mul_preActivation G Fact.out θ x ⟨v, hv_hid⟩]
      · have hv_out : v ∈ outNeurons G \ inNeurons G := by
          rw [Finset.mem_sdiff]; refine ⟨?_, hv_in⟩
          by_contra hv_not_out; exact hv_hid (by simp [hiddenNeurons_def, hv_in, hv_not_out])
        rw [Fintype.sum_equiv (startWalkEquivOfNotHidden G v hv_in hv_hid)
          (walkTerm G Fact.out θ x)
          (fun ⟨e, sw⟩ ↦ walkTerm G Fact.out θ x ⟨sw.1, sw.2.cons ⟨e.2⟩⟩)
          (fun ⟨s, w⟩ ↦ by
            cases w with
            | nil => exact False.elim (s.2.elim hv_in hv_hid)
            | cons q e => rfl)]
        rw [Fintype.sum_sigma, h_sub, ← h_edge_sum]
        have hv_act : vertexActiveFactor G Fact.out θ x v = 1 := by
          rw [vertexActiveFactor_def, dite_eq_right hv_hid]
        rw [hv_act, one_mul, evalDagNet_of_mem_outNeurons_sdiff_inNeurons G Fact.out θ x hv_out]

/-- Output factorization of a DAG ReLU neural network: for every output neuron `v ∈ outNeurons G`,
`evalDagNet G hG θ x v = ∑ p : OutputPath G, pathLift G θ p * pathInputCoeff G hG θ x v p`. -/
theorem evalDagNet_out_eq_sum_pathLift (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ)
    {v : V} (hv : v ∈ outNeurons G) :
    let _ := fintypeOutputPath G hG
    evalDagNet G hG θ x v =
      ∑ p : OutputPath G, pathLift G θ p * pathInputCoeff G hG θ x v p := by
  intro _
  have : Fact G.IsAcyclic := ⟨hG⟩
  rw [evalDagNet_eq_sum_startWalk G θ x v]
  have h_filter : (∑ p : OutputPath G, pathLift G θ p * pathInputCoeff G hG θ x v p) =
      ∑ p : { p : OutputPath G // p.2.1 = v },
        pathLift G θ p.1 * pathInputCoeff G hG θ x v p.1 :=
    sum_eq_sum_subtype_of_eq_zero (fun p : OutputPath G ↦ p.2.1 = v) _
      (fun p hp ↦ by simp [pathInputCoeff_def, hp])
  rw [h_filter]; symm
  refine Fintype.sum_equiv (outputPathAtEquiv G v hv)
    (fun p : { p : OutputPath G // p.2.1 = v } ↦
      pathLift G θ p.1 * pathInputCoeff G hG θ x v p.1)
    (walkTerm G hG θ x) ?_
  rintro ⟨⟨s, ⟨t, ht_out⟩, w⟩, ht⟩
  dsimp only at ht; subst ht
  simp only [outputPathAtEquiv, Equiv.coe_fn_mk, pathLift_apply, pathLiftEntry_def,
    pathInputCoeff_def, ↓reduceIte, walkTerm]
  by_cases hs : s.1 ∈ inNeurons G
  · simp only [hs, ↓reduceDIte, ↓reduceIte, one_mul]; ring
  · simp only [hs, ↓reduceDIte, ↓reduceIte, mul_one]

/-- Jacobian matrix `∂Φ(θ) ∈ ℝ^{OutputPath × DagParam}` of the path-lifting map `Φ`. -/
def pathLiftJacobian (θ : DagParam G → ℝ) : Matrix (OutputPath G) (DagParam G) ℝ :=
  fun p i ↦ if i ∈ p.paramFinset G then ∏ k ∈ (p.paramFinset G).erase i, θ k else 0
lemma pathLiftJacobian_def (θ : DagParam G → ℝ) :
    pathLiftJacobian G θ =
      fun p i ↦ if i ∈ p.paramFinset G then ∏ k ∈ (p.paramFinset G).erase i, θ k else 0 := rfl

/-- Fréchet differentiability of the path-lifting map `θ' ↦ pathLift G θ'` with derivative given
by `(pathLiftJacobian G θ).mulVecLin`. -/
theorem pathLift_hasFDerivAt (hG : G.IsAcyclic) (θ : DagParam G → ℝ) :
    let _ := fintypeOutputPath G hG
    HasFDerivAt (fun θ' : DagParam G → ℝ ↦ pathLift G θ')
      (LinearMap.toContinuousLinearMap (pathLiftJacobian G θ).mulVecLin) θ := by
  intro _
  have h_coord : ∀ p : OutputPath G,
      HasFDerivAt (fun θ' : DagParam G → ℝ ↦ pathLift G θ' p)
        (∑ i ∈ p.paramFinset G, (∏ k ∈ (p.paramFinset G).erase i, θ k) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : DagParam G ↦ ℝ) i) θ := by
    intro p
    have h_congr : (fun θ' : DagParam G → ℝ ↦ pathLift G θ' p) =
        fun θ' : DagParam G → ℝ ↦ ∏ i ∈ p.paramFinset G, θ' i := by
      ext θ'; exact pathLiftEntry_eq_prod G hG p θ'
    rw [h_congr]
    exact hasFDerivAt_finsetProd (𝕜 := ℝ) (𝔸' := ℝ) (u := p.paramFinset G)
  refine (hasFDerivAt_pi.mpr h_coord).congr_fderiv ?_
  ext v p
  simp only [ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, FunLike.coe_sum, FunLike.coe_smul,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [pathLiftJacobian_def]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext i; simp) fun i _ ↦ rfl

/-- Jacobian transformation law `∂Φ(d * θ) = ∂Φ(θ) * diag(d⁻¹)` for any admissible rescaling
`d ∈ admissibleRescalingSet G`. -/
theorem pathLiftJacobian_rescale (hG : G.IsAcyclic) {d : DagParam G → ℝ}
    (hd : d ∈ admissibleRescalingSet G) (θ : DagParam G → ℝ) :
    pathLiftJacobian G (fun i ↦ d i * θ i) =
      pathLiftJacobian G θ * Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  ext p j
  rw [Matrix.mul_diagonal]; dsimp only [pathLiftJacobian]
  split_ifs with hj
  · rw [Finset.prod_mul_distrib]
    have h_prod_d : (∏ k ∈ (p.paramFinset G).erase j, d k) = (d j)⁻¹ := by
      have hp : (∏ k ∈ p.paramFinset G, d k) = 1 := by
        rw [← pathLiftEntry_eq_prod G hG p d, ← pathLift_apply, hd.2]
      exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, Finset.mul_prod_erase _ _ hj, hp])
    rw [h_prod_d, mul_comm]
  · rw [zero_mul]

/-- Network output restriction to output neurons `OutNeuron G → ℝ`. -/
def dagNetOut (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) : OutNeuron G → ℝ :=
  fun v ↦ evalDagNet G hG θ x v.1
lemma dagNetOut_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) :
    dagNetOut G hG θ x = fun v ↦ evalDagNet G hG θ x v.1 := rfl
/-- Data-dependent path activation matrix `Z(x, θ) ∈ ℝ^{OutNeuron × OutputPath}`. -/
def activationCoeffMatrix (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) :
    Matrix (OutNeuron G) (OutputPath G) ℝ := fun v p ↦ pathInputCoeff G hG θ x v.1 p
lemma activationCoeffMatrix_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) :
    activationCoeffMatrix G hG θ x = fun v p ↦ pathInputCoeff G hG θ x v.1 p := rfl
/-- Parameter Jacobian `∂_θ f_θ(x) = Z(x, θ) * ∂Φ(θ)` of the DAG network output. -/
def dagNetJacobian (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) :
    Matrix (OutNeuron G) (DagParam G) ℝ :=
  let _ := fintypeOutputPath G hG; activationCoeffMatrix G hG θ x * pathLiftJacobian G θ
lemma dagNetJacobian_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) :
    let _ := fintypeOutputPath G hG
    dagNetJacobian G hG θ x = activationCoeffMatrix G hG θ x * pathLiftJacobian G θ := rfl
/-- The path-kernel matrix `P_θ = ∂Φ(θ) * ∂Φ(θ)ᵀ ∈ ℝ^{OutputPath × OutputPath}`. -/
def dagPathKernel (θ : DagParam G → ℝ) : Matrix (OutputPath G) (OutputPath G) ℝ :=
  pathLiftJacobian G θ * (pathLiftJacobian G θ)ᵀ
lemma dagPathKernel_def (θ : DagParam G → ℝ) :
    dagPathKernel G θ = pathLiftJacobian G θ * (pathLiftJacobian G θ)ᵀ := rfl
/-- The Neural Tangent Kernel (NTK) matrix `K_θ(x, x') = J_θ(x) * J_θ(x')ᵀ`. -/
def dagNTK (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x x' : V → ℝ) :
    Matrix (OutNeuron G) (OutNeuron G) ℝ :=
  dagNetJacobian G hG θ x * (dagNetJacobian G hG θ x')ᵀ
lemma dagNTK_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x x' : V → ℝ) :
    dagNTK G hG θ x x' = dagNetJacobian G hG θ x * (dagNetJacobian G hG θ x')ᵀ := rfl
/-- Predicate stating that all hidden neurons have strictly nonzero pre-activation at `(θ, x)`. -/
def NonZeroPreAct (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) : Prop :=
  ∀ h : HiddenNeuron G, preActivation G hG θ x h ≠ 0
lemma nonZeroPreAct_def (hG : G.IsAcyclic) (θ : DagParam G → ℝ) (x : V → ℝ) :
    NonZeroPreAct G hG θ x = ∀ h : HiddenNeuron G, preActivation G hG θ x h ≠ 0 := rfl

private theorem continuous_evalDagNet (hG : G.IsAcyclic) (x : V → ℝ) (v : V) :
    Continuous (fun θ : DagParam G → ℝ ↦ evalDagNet G hG θ x v) := by
  induction v using (wellFounded_adj G hG).induction with
  | h v ih =>
    by_cases hv_in : v ∈ inNeurons G
    · simp_rw [evalDagNet_of_mem_inNeurons G hG _ x hv_in]; exact continuous_const
    · have hsum : Continuous (fun θ : DagParam G → ℝ ↦
          ∑ u : V, if hadj : G.Adj u v then
            θ (Sum.inl ⟨(u, v), hadj⟩) * evalDagNet G hG θ x u else 0) := by
        refine continuous_finsetSum Finset.univ fun u _ ↦ ?_
        split_ifs with hadj
        · exact (continuous_apply (Sum.inl ⟨(u, v), hadj⟩)).mul (ih u hadj)
        · exact continuous_const
      by_cases hv_hid : v ∈ hiddenNeurons G
      · simp_rw [evalDagNet_of_mem_hiddenNeurons G hG _ x hv_hid]
        exact Real.continuous_relu.comp ((continuous_apply (Sum.inr ⟨v, hv_hid⟩)).add hsum)
      · have hv_out : v ∈ outNeurons G \ inNeurons G := by
          rw [Finset.mem_sdiff]; refine ⟨?_, hv_in⟩
          by_contra hv_not_out; exact hv_hid (by simp [hiddenNeurons_def, hv_in, hv_not_out])
        simp_rw [evalDagNet_of_mem_outNeurons_sdiff_inNeurons G hG _ x hv_out]; exact hsum

private theorem continuous_preActivation (hG : G.IsAcyclic) (x : V → ℝ) (h : HiddenNeuron G) :
    Continuous (fun θ : DagParam G → ℝ ↦ preActivation G hG θ x h) := by
  simp_rw [preActivation_def]
  refine (continuous_apply (Sum.inr h)).add (continuous_finsetSum Finset.univ fun u _ ↦ ?_)
  split_ifs with hadj
  · exact (continuous_apply (Sum.inl ⟨(u, h.1), hadj⟩)).mul (continuous_evalDagNet G hG x u)
  · exact continuous_const

/-- The locus `{ θ | NonZeroPreAct G hG θ x }` where all hidden pre-activations are nonzero is
open in parameter space. -/
theorem isOpen_nonZeroPreAct (hG : G.IsAcyclic) (x : V → ℝ) :
    IsOpen { θ : DagParam G → ℝ | NonZeroPreAct G hG θ x } := by
  have h_eq : { θ : DagParam G → ℝ | NonZeroPreAct G hG θ x } =
      ⋂ h : HiddenNeuron G, (fun θ : DagParam G → ℝ ↦ preActivation G hG θ x h) ⁻¹' {0}ᶜ := by
    ext θ; simp [nonZeroPreAct_def]
  rw [h_eq]
  exact isOpen_iInter_of_finite fun h ↦ isOpen_ne.preimage (continuous_preActivation G hG x h)

/-- On a neighborhood of a `NonZeroPreAct` parameter `θ`, `pathInputCoeff` is locally constant. -/
theorem eventuallyEq_pathInputCoeff_of_nonZeroPreAct (hG : G.IsAcyclic)
    {θ : DagParam G → ℝ} {x : V → ℝ} (hθ : NonZeroPreAct G hG θ x) (v : V) (p : OutputPath G) :
    ∀ᶠ θ' in nhds θ, pathInputCoeff G hG θ' x v p = pathInputCoeff G hG θ x v p := by
  have h_act : ∀ h : HiddenNeuron G, ∀ᶠ θ' in nhds θ,
      (if 0 < preActivation G hG θ' x h then (1 : ℝ) else 0) =
        (if 0 < preActivation G hG θ x h then 1 else 0) := by
    intro h
    rcases lt_or_gt_of_ne (hθ h) with hneg | hpos
    · have hev : ∀ᶠ θ' in nhds θ, preActivation G hG θ' x h < 0 :=
        (continuous_preActivation G hG x h).continuousAt.eventually (gt_mem_nhds hneg)
      filter_upwards [hev] with θ' hlt'
      rw [ite_eq_right (not_lt.mpr hlt'.le), ite_eq_right (not_lt.mpr hneg.le)]
    · have hev : ∀ᶠ θ' in nhds θ, 0 < preActivation G hG θ' x h :=
        (continuous_preActivation G hG x h).continuousAt.eventually (lt_mem_nhds hpos)
      filter_upwards [hev] with θ' hpos'
      rw [ite_eq_left hpos', ite_eq_left hpos]
  rw [← Filter.eventually_all] at h_act
  filter_upwards [h_act] with θ' h_eq
  simp only [pathInputCoeff_def]
  congr 1; congr 1; congr 1
  refine List.map_congr_left fun u _ ↦ ?_
  dsimp only [vertexActiveFactor]
  by_cases hu : u ∈ hiddenNeurons G
  · rw [dite_eq_left hu, dite_eq_left hu, h_eq ⟨u, hu⟩]
  · rw [dite_eq_right hu, dite_eq_right hu]

/-- On the open locus where all hidden pre-activations are nonzero, each output neuron
`evalDagNet G hG · x v` (`v ∈ outNeurons G`) is Fréchet differentiable with derivative factoring
through `(pathLiftJacobian G θ).mulVecLin`. -/
theorem evalDagNet_hasFDerivAt (hG : G.IsAcyclic) {θ : DagParam G → ℝ} {x : V → ℝ}
    (hθ : NonZeroPreAct G hG θ x) {v : V} (hv : v ∈ outNeurons G) :
    let _ := fintypeOutputPath G hG
    HasFDerivAt (fun θ' : DagParam G → ℝ ↦ evalDagNet G hG θ' x v)
      (LinearMap.toContinuousLinearMap
        ((dotProductBilin ℝ ℝ (pathInputCoeff G hG θ x v)).comp
          (pathLiftJacobian G θ).mulVecLin)) θ := by
  intro _
  have hev_all : ∀ᶠ θ' in nhds θ,
      evalDagNet G hG θ' x v =
        ∑ p : OutputPath G, pathLift G θ' p * pathInputCoeff G hG θ x v p := by
    have hev_p : ∀ p : OutputPath G, ∀ᶠ θ' in nhds θ,
        pathInputCoeff G hG θ' x v p = pathInputCoeff G hG θ x v p :=
      eventuallyEq_pathInputCoeff_of_nonZeroPreAct G hG hθ v
    rw [← Filter.eventually_all] at hev_p
    filter_upwards [hev_p] with θ' hp'
    rw [evalDagNet_out_eq_sum_pathLift G hG θ' x hv]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hp' p]
  let L : (OutputPath G → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (pathInputCoeff G hG θ x v))
  have hL : HasFDerivAt (fun θ' : DagParam G → ℝ ↦ L (pathLift G θ'))
      (L.comp (LinearMap.toContinuousLinearMap (pathLiftJacobian G θ).mulVecLin)) θ :=
    L.hasFDerivAt.comp θ (pathLift_hasFDerivAt G hG θ)
  have hL_eq : (fun θ' : DagParam G → ℝ ↦ L (pathLift G θ')) =
      fun θ' : DagParam G → ℝ ↦
        ∑ p : OutputPath G, pathLift G θ' p * pathInputCoeff G hG θ x v p := by
    ext θ'; simp [L, dotProduct, mul_comm]
  rw [hL_eq] at hL
  refine (hL.congr_of_eventuallyEq hev_all).congr_fderiv ?_
  ext u; rfl

/-- On the open locus where all hidden pre-activations are nonzero, the network output map
`dagNetOut G hG · x` is Fréchet differentiable with derivative factoring through
`(pathLiftJacobian G θ).mulVecLin`. -/
theorem dagNetOut_hasFDerivAt (hG : G.IsAcyclic) {θ : DagParam G → ℝ} {x : V → ℝ}
    (hθ : NonZeroPreAct G hG θ x) :
    let _ := fintypeOutputPath G hG
    HasFDerivAt (fun θ' : DagParam G → ℝ ↦ dagNetOut G hG θ' x)
      (LinearMap.toContinuousLinearMap
        ((activationCoeffMatrix G hG θ x).mulVecLin.comp
          (pathLiftJacobian G θ).mulVecLin)) θ := by
  intro _
  refine (hasFDerivAt_pi.mpr fun v ↦ evalDagNet_hasFDerivAt G hG hθ v.2).congr_fderiv ?_
  ext u v; rw [ContinuousLinearMap.pi_apply]; rfl

/-- On the open locus where all hidden pre-activations are nonzero, the Fréchet derivative of
`dagNetOut G hG · x` is given by `dagNetJacobian G hG θ x = activationCoeffMatrix G hG θ x *
pathLiftJacobian G θ`. -/
theorem dagNetOut_hasFDerivAt_jacobian (hG : G.IsAcyclic) {θ : DagParam G → ℝ} {x : V → ℝ}
    (hθ : NonZeroPreAct G hG θ x) :
    let _ := fintypeOutputPath G hG
    HasFDerivAt (fun θ' : DagParam G → ℝ ↦ dagNetOut G hG θ' x)
      (LinearMap.toContinuousLinearMap (dagNetJacobian G hG θ x).mulVecLin) θ := by
  intro _
  refine (dagNetOut_hasFDerivAt G hG hθ).congr_fderiv ?_
  ext u v; simp [dagNetJacobian_def, Matrix.mulVecLin_mul]

/-- Exact algebraic factorization `K_θ(x, x') = Z(x, θ) * P_θ * Z(x', θ)ᵀ` of the DAG NTK
through the path-kernel `P_θ = ∂Φ(θ) * ∂Φ(θ)ᵀ`. -/
theorem dagNTK_eq_activationCoeffMatrix_mul_dagPathKernel (hG : G.IsAcyclic)
    (θ : DagParam G → ℝ) (x x' : V → ℝ) :
    let _ := fintypeOutputPath G hG
    dagNTK G hG θ x x' =
      activationCoeffMatrix G hG θ x * dagPathKernel G θ * (activationCoeffMatrix G hG θ x')ᵀ := by
  intro _
  rw [dagNTK_def, dagNetJacobian_def, dagNetJacobian_def, dagPathKernel_def,
    Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- NTK decoupling on DAG ReLU networks: on the open locus where all hidden pre-activations at
`x` and `x'` are nonzero, `dagNetOut G hG · x` and `dagNetOut G hG · x'` are differentiable at
`θ` with Jacobians `dagNetJacobian G hG θ x` and `dagNetJacobian G hG θ x'`, and the NTK
factorizes as `K_θ(x, x') = Z(x, θ) * P_θ * Z(x', θ)ᵀ`. -/
theorem ntk_decouples_dag (hG : G.IsAcyclic) {θ : DagParam G → ℝ} {x x' : V → ℝ}
    (hx : NonZeroPreAct G hG θ x) (hx' : NonZeroPreAct G hG θ x') :
    let _ := fintypeOutputPath G hG
    HasFDerivAt (fun θ' : DagParam G → ℝ ↦ dagNetOut G hG θ' x)
      (LinearMap.toContinuousLinearMap (dagNetJacobian G hG θ x).mulVecLin) θ ∧
    HasFDerivAt (fun θ' : DagParam G → ℝ ↦ dagNetOut G hG θ' x')
      (LinearMap.toContinuousLinearMap (dagNetJacobian G hG θ x').mulVecLin) θ ∧
    dagNTK G hG θ x x' =
      activationCoeffMatrix G hG θ x * dagPathKernel G θ * (activationCoeffMatrix G hG θ x')ᵀ :=
  ⟨dagNetOut_hasFDerivAt_jacobian G hG hx, dagNetOut_hasFDerivAt_jacobian G hG hx',
    dagNTK_eq_activationCoeffMatrix_mul_dagPathKernel G hG θ x x'⟩

end
end DagEvaluationAndJacobian

/-! ### 5. Non-Vacuity Witness on a Concrete Three-Neuron Chain DAG -/

section Witness

/-- Concrete 3-neuron chain DAG `0 → 1 → 2` on `Fin 3`. -/
def chain3Digraph : Digraph (Fin 3) where Adj u v := u.1 + 1 = v.1
lemma chain3Digraph_def : chain3Digraph = ⟨fun u v : Fin 3 ↦ u.1 + 1 = v.1⟩ := rfl
/-- Decidable adjacency for `chain3Digraph`. -/
instance instDecidableRelChain3DigraphAdj : DecidableRel chain3Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 + 1 = v.1))

theorem isAcyclic_chain3Digraph : chain3Digraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ (h : _ + 1 = _) ↦ Fin.lt_def.mpr (by omega)⟩

/-- Nontriviality and joint non-vacuity witness on `chain3Digraph`: neuron `1` is hidden,
`rescalingGroup chain3Digraph` is nontrivial, and `NonZeroPreAct` is inhabited. -/
theorem witness_chain3Digraph_nonvacuous :
    (1 : Fin 3) ∈ hiddenNeurons chain3Digraph ∧
    (∃ g ∈ rescalingGroup chain3Digraph, g ≠ 1) ∧
    (∃ (θ : DagParam chain3Digraph → ℝ) (x : Fin 3 → ℝ),
      NonZeroPreAct chain3Digraph isAcyclic_chain3Digraph θ x) := by
  have h1 : (1 : Fin 3) ∈ hiddenNeurons chain3Digraph :=
    (mem_hiddenNeurons_iff chain3Digraph).mpr ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩
  refine ⟨h1, ?_, ?_⟩
  · let h : HiddenNeuron chain3Digraph := ⟨1, h1⟩
    let g := neuronRescaleUnit chain3Digraph h (posUnit 2 zero_lt_two)
    refine ⟨g, neuronRescaleUnit_mem_rescalingGroup chain3Digraph h zero_lt_two, fun hge ↦ ?_⟩
    have hval := congrArg (fun d ↦ ((d (Sum.inr h) : ℝˣ) : ℝ)) hge
    dsimp [g] at hval
    rw [neuronRescaleUnit_of_mem_inParamSet chain3Digraph _ ((mem_inParamSet_inr chain3Digraph).mpr
      rfl), coe_posUnit] at hval
    norm_num at hval
  · refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun h ↦ ?_⟩
    have h1_val : ∀ x : Fin 3, x ∈ hiddenNeurons chain3Digraph → x = 1 := by decide
    have hsub : h = ⟨1, h1⟩ := Subtype.ext (h1_val h.1 h.2)
    subst hsub
    have hsum : (∑ u : Fin 3, if hadj : chain3Digraph.Adj u 1 then
        (1 : ℝ) * evalDagNet chain3Digraph isAcyclic_chain3Digraph (fun _ ↦ 1) (fun _ ↦ 1) u
        else 0) = 1 := by
      rw [Fin.sum_univ_three, dite_eq_left (by decide : chain3Digraph.Adj 0 1),
        dite_eq_right (by decide : ¬ chain3Digraph.Adj 1 1),
        dite_eq_right (by decide : ¬ chain3Digraph.Adj 2 1),
        evalDagNet_of_mem_inNeurons chain3Digraph isAcyclic_chain3Digraph _ _
          (by decide : (0 : Fin 3) ∈ inNeurons chain3Digraph)]
      norm_num
    rw [preActivation_def, hsum]; norm_num

end Witness
end Papers.arxiv_2602_19799
