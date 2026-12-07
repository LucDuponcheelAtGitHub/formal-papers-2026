module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Thomassen's proof and
   Filippov's proof of the Weak Jordan Theorem", arXiv:2604.04296 (v4),
   https://arxiv.org/abs/2604.04296. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04296.Basic

import PaperLib.Topology.JordanCurve.Enclosure
import Papers.arxiv_2604_04296.FilippovWJT
import Papers.arxiv_2604_04296.ThomassenSides
import Papers.arxiv_2604_04296.ThomassenWJT
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Topology.JordanCurve.Interval

/-!
# Headline Theorems: Jordan Theorem, Weak Jordan Theorem, and Arc Theorem

Formalization of the three Section 1 theorems of Martin Klazar's *"Thomassen's proof and
Filippov's proof of the Weak Jordan Theorem"* (`arXiv:2604.04296v4`), under standard Lean axioms:

- **Jordan Theorem** (`jordan_theorem`): for any circuit `f` on `[a, b]`,
  the complement `(intervalImage f a b)ᶜ` decomposes as a disjoint union `A ∪ B` of two nonempty
  open connected sets with `A` bounded, `B` unbounded, and `frontier A = frontier B =
  intervalImage f a b` (instantiated via `TauCeti.isJordanCurve_image_Icc`, `TauCeti.jordanInside`,
  and `TauCeti.jordanOutside`).
- **Weak Jordan Theorem** (`weak_jordan_theorem` and cuts form `weak_jordan_theorem_cuts`): the
  complement of any circuit is disconnected (and cut by two open sets),
  proved completely from first principles twice in this formalization — via Thomassen's proof
  (`weak_jordan_theorem_thomassen`, `exists_cuts_compl_circuit_thomassen`) and via Filippov's
  proof (`weak_jordan_theorem_filippov`, `exists_cuts_compl_circuit_filippov`), independently of
  `TauCeti.IsJordanCurve`.
- **Arc Theorem** (`arc_theorem` and cuts form `arc_theorem_not_cuts`): the
  complement of any arc in `Plane` is connected (and not cut by any two open sets), proved via
  `Path.isConnected_compl_range_of_injective`.
- Joint non-vacuity checks applying these theorems to `unitSquareCircuit` and `unitSegArc`.

## Main declarations

- `Papers.arxiv_2604_04296.jordan_theorem`
- `Papers.arxiv_2604_04296.weak_jordan_theorem`,
  `Papers.arxiv_2604_04296.weak_jordan_theorem_cuts`
- `Papers.arxiv_2604_04296.arc_theorem`,
  `Papers.arxiv_2604_04296.arc_theorem_not_cuts`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_intro}`, lines 68–117):
  - Theorem 1.1: `jordan_theorem`
  - Theorem 1.2: `weak_jordan_theorem`, `weak_jordan_theorem_cuts` (via
    `weak_jordan_theorem_thomassen` and `exists_cuts_compl_circuit_thomassen`; see also
    `weak_jordan_theorem_filippov` and `exists_cuts_compl_circuit_filippov`)
  - Theorem 1.3: `arc_theorem`, `arc_theorem_not_cuts`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_04296

open Metric Set Topology

private lemma dist_planeHomeoComplex_symm (z w : ℂ) :
    dist (planeHomeoComplex.symm z) (planeHomeoComplex.symm w) = dist z w := by
  have h := dist_planeHomeoComplex (planeHomeoComplex.symm z) (planeHomeoComplex.symm w)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

private lemma isBounded_image_planeHomeoComplex_symm {S : Set ℂ} :
    Bornology.IsBounded (planeHomeoComplex.symm '' S) ↔ Bornology.IsBounded S := by
  rw [Metric.isBounded_iff, Metric.isBounded_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun {z} hz {w} hw ↦ ?_⟩
    rw [← dist_planeHomeoComplex_symm z w]
    exact hC ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [dist_planeHomeoComplex_symm]
    exact hC hz hw

/-- **Theorem 1.1 (Jordan Theorem, 1887)**: for any circuit `f` on `[a, b]` in `Plane`, the
complement `(intervalImage f a b)ᶜ` is the disjoint union of two nonempty open connected sets `A`
and `B` such that `A` is bounded, `B` is unbounded, and `frontier A = intervalImage f a b` and
`frontier B = intervalImage f a b`. -/
theorem jordan_theorem {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    ∃ A B : Set Plane, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧ A ∪ B = (intervalImage f a b)ᶜ ∧
      Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B ∧
      frontier A = intervalImage f a b ∧ frontier B = intervalImage f a b := by
  let γ : ℝ → Plane := f
  let γℂ : ℝ → ℂ := planeHomeoComplex ∘ γ
  have hγℂ_cont : ContinuousOn γℂ (Icc a b) :=
    planeHomeoComplex.continuous.comp_continuousOn hf.continuousOn
  have hγℂ_closed : γℂ a = γℂ b := congrArg planeHomeoComplex hf.isClosedCurve
  have hγℂ_inj : InjOn γℂ (Ico a b) :=
    fun x hx y hy hxy ↦ hf.injOn_Ico hx hy (planeHomeoComplex.injective hxy)
  have hC_jordan : TauCeti.IsJordanCurve (γℂ '' Icc a b) :=
    TauCeti.isJordanCurve_image_Icc hf.lt hγℂ_cont hγℂ_closed hγℂ_inj
  have hC_eq : γℂ '' Icc a b = planeHomeoComplex '' intervalImage f a b := by
    rw [intervalImage_def, image_image]
    rfl
  let C : Set ℂ := γℂ '' Icc a b
  let A : Set Plane := planeHomeoComplex.symm '' TauCeti.jordanInside C
  let B : Set Plane := planeHomeoComplex.symm '' TauCeti.jordanOutside C
  have h_img_compl : planeHomeoComplex.symm '' Cᶜ = (intervalImage f a b)ᶜ := by
    ext p
    simp only [C, hC_eq, mem_image, mem_compl_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩ hp
      exact hz ⟨planeHomeoComplex.symm z, hp, planeHomeoComplex.apply_symm_apply z⟩
    · intro hp
      refine ⟨planeHomeoComplex p, ?_, planeHomeoComplex.symm_apply_apply p⟩
      rintro ⟨q, hq, hqp⟩
      exact hp (planeHomeoComplex.injective hqp ▸ hq)
  have h_img_C : planeHomeoComplex.symm '' C = intervalImage f a b := by
    dsimp [C]
    rw [hC_eq, image_image, image_congr (fun p _ ↦ planeHomeoComplex.symm_apply_apply p),
      image_id']
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact planeHomeoComplex.symm.isOpen_image.mpr hC_jordan.isOpen_jordanInside
  · exact planeHomeoComplex.symm.isOpen_image.mpr hC_jordan.isOpen_jordanOutside
  · exact hC_jordan.jordanInside_nonempty.image _
  · exact hC_jordan.jordanOutside_nonempty.image _
  · exact hC_jordan.isConnected_jordanInside.image _ planeHomeoComplex.symm.continuous.continuousOn
  · exact hC_jordan.isConnected_jordanOutside.image _ planeHomeoComplex.symm.continuous.continuousOn
  · exact Set.disjoint_image_of_injective planeHomeoComplex.symm.injective
      (TauCeti.disjoint_jordanInside_jordanOutside C)
  · dsimp [A, B]
    rw [← image_union, TauCeti.jordanInside_union_jordanOutside, h_img_compl]
  · exact isBounded_image_planeHomeoComplex_symm.mpr hC_jordan.isBounded_jordanInside
  · rw [isBounded_image_planeHomeoComplex_symm]
    exact hC_jordan.not_isBounded_jordanOutside
  · dsimp [A]
    rw [← planeHomeoComplex.symm.image_frontier, hC_jordan.frontier_jordanInside, h_img_C]
  · dsimp [B]
    rw [← planeHomeoComplex.symm.image_frontier, hC_jordan.frontier_jordanOutside, h_img_C]

/-- **Theorem 1.2 (Weak Jordan Theorem)**: for any circuit `f` on `[a, b]` in `Plane`, the
complement `(intervalImage f a b)ᶜ` is disconnected (proved via Thomassen's proof; see also
`weak_jordan_theorem_filippov` for Filippov's proof). -/
theorem weak_jordan_theorem {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    ¬ IsConnected (intervalImage f a b)ᶜ :=
  weak_jordan_theorem_thomassen hf

/-- **Theorem 1.2 (Weak Jordan Theorem, cuts form)**: for any circuit `f` on `[a, b]` in `Plane`,
there exist two open sets `A, B` cutting `(intervalImage f a b)ᶜ` (proved via Thomassen's proof;
see also `exists_cuts_compl_circuit_filippov` for Filippov's proof). -/
theorem weak_jordan_theorem_cuts {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    ∃ A B : Set Plane, Cuts A B (intervalImage f a b)ᶜ :=
  exists_cuts_compl_circuit_thomassen hf

/-- **Theorem 1.3 (Arc Theorem)**: for any arc `f` on `[a, b]` in `Plane`, the complement
`(intervalImage f a b)ᶜ` is connected. -/
theorem arc_theorem {f : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) :
    IsConnected (intervalImage f a b)ᶜ := by
  let g : ℝ → ℂ := planeHomeoComplex ∘ reparam f a b 0 1
  have hg_arc : IsArc (reparam f a b 0 1) 0 1 := hf.reparam zero_lt_one
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    planeHomeoComplex.continuous.comp_continuousOn hg_arc.continuousOn
  let γ : Path (g 0) (g 1) :=
    { toFun := fun t : unitInterval ↦ g t
      continuous_toFun := hg_cont.comp_continuous continuous_subtype_val fun t ↦ t.2
      source' := rfl
      target' := rfl }
  have hγ_inj : Function.Injective γ := fun t₁ t₂ hEq ↦
    Subtype.ext (hg_arc.injOn t₁.2 t₂.2 (planeHomeoComplex.injective hEq))
  have hconn_C : IsConnected (range γ)ᶜ :=
    Path.isConnected_compl_range_of_injective γ hγ_inj
  have hrange : range γ = planeHomeoComplex '' intervalImage f a b := by
    rw [← intervalImage_reparam f hf.lt zero_lt_one, intervalImage_def]
    ext z
    simp only [mem_range, mem_image, γ, g, Function.comp_apply, Path.coe_mk']
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨reparam f a b 0 1 t, ⟨t, t.2, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hcompl_eq : planeHomeoComplex.symm '' (range γ)ᶜ = (intervalImage f a b)ᶜ := by
    rw [hrange]
    ext p
    simp only [mem_image, mem_compl_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩ hp
      exact hz ⟨planeHomeoComplex.symm z, hp, planeHomeoComplex.apply_symm_apply z⟩
    · intro hp
      refine ⟨planeHomeoComplex p, ?_, planeHomeoComplex.symm_apply_apply p⟩
      rintro ⟨q, hq, hqp⟩
      exact hp (planeHomeoComplex.injective hqp ▸ hq)
  rw [← hcompl_eq]
  exact hconn_C.image _ planeHomeoComplex.symm.continuous.continuousOn

/-- **Theorem 1.3 (Arc Theorem, cuts form)**: for any arc `f` on `[a, b]` in `Plane`, no two
open sets cut `(intervalImage f a b)ᶜ`. -/
theorem arc_theorem_not_cuts {f : ℝ → Plane} {a b : ℝ} (hf : IsArc f a b) :
    ¬ ∃ A B : Set Plane, Cuts A B (intervalImage f a b)ᶜ := by
  rw [exists_cuts_iff_not_isPreconnected, not_not]
  exact (arc_theorem hf).isPreconnected

/-! ### Joint Non-Vacuity Verification on Standard Planar Objects -/

/-- The unit square circuit satisfies both the Jordan Theorem, Thomassen's Weak Jordan Theorem,
Filippov's Weak Jordan Theorem, and the elementary PL Intermediate Jordan Theorem. -/
theorem unitSquareCircuit_jordan_witness :
    (∃ A B : Set Plane, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = (intervalImage unitSquareCircuit 0 1)ᶜ ∧
      Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B ∧
      frontier A = intervalImage unitSquareCircuit 0 1 ∧
      frontier B = intervalImage unitSquareCircuit 0 1) ∧
      ¬ IsConnected (intervalImage unitSquareCircuit 0 1)ᶜ :=
  ⟨jordan_theorem isPLCircuit_unitSquareCircuit.2,
    weak_jordan_theorem isPLCircuit_unitSquareCircuit.2⟩

/-- The unit square circuit also witnesses `weak_jordan_theorem_filippov` and
`intermediate_jt_pl_circuit` simultaneously. -/
theorem unitSquareCircuit_two_proofs_witness :
    ¬ IsConnected (intervalImage unitSquareCircuit 0 1)ᶜ ∧
      (∃ A B : Set Plane, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
        IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
        A ∪ B = (intervalImage unitSquareCircuit 0 1)ᶜ) :=
  ⟨weak_jordan_theorem_filippov isPLCircuit_unitSquareCircuit.2,
    intermediate_jt_pl_circuit isPLCircuit_unitSquareCircuit⟩

/-- The horizontal unit segment arc witnesses `arc_theorem`. -/
theorem unitSegArc_compl_connected : IsConnected (intervalImage unitSegArc 0 1)ᶜ :=
  arc_theorem isPLArc_unitSegArc.2

end Papers.arxiv_2604_04296
