module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernández-Duque, "Dynamic Topological
   Completeness for $\mathbb R^2$", arXiv:2611.12499, https://arxiv.org/abs/2611.12499v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2611_12499.Prerequisites.Logic.Modal.DynamicTopological
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.LocallyConnected

import Mathlib.Analysis.Convex.Topology

/-!
# Topological Bisimulations and Incompleteness of Full $\mathbf{DTL}$ for $\mathbb{R}^2$

Formalization of Sections 2 and 7 of David Fern\'andez-Duque, *Dynamic Topological Completeness
for $\mathbb R^2$* (`arXiv:2611.12499`):

- **Section 2 (Topological bisimulation)**: A continuous open map $\gamma : Z \to Y$ on a subset
  $Z \subseteq X$ commuting with $f_X, f_Y$ and pulling back valuations preserves all
  $\mathbf{DTL}$ formulas on $\mathrm{interior}(Z)$ when $f_X$ preserves
  $\mathrm{interior}(Z)$ (in particular, whenever $Z$ is open).
- **Section 7 (Incompleteness of $\mathbf{DTL}$ for $\mathbb{R}^2$)**: The formula
  $\varphi = \Box(\ast(\Box p \lor \Box \neg p)) \land \ast p \to \Box \ast p$ is valid on every
  locally connected topological space (hence on $\mathbb{R}^2$), but falsified on the locally
  disconnected space $(\{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}) \times \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2611_12499.topological_bisimulation`: preservation of `DTLFormula` satisfaction
  under continuous open semiconjugacies on an $f_X$-invariant interior.
- `Papers.arxiv_2611_12499.topological_bisimulation_isOpen`: specialization when `Z` is open.
- `Papers.arxiv_2611_12499.topological_bisimulation_unimodal`: static `UnimodalFormula`
  specialization needing no dynamics invariance on `interior Z`.
- `Papers.arxiv_2611_12499.dtlIncompletenessFormula`: the locally-connectedness formula.
- `Papers.arxiv_2611_12499.dtlIncompletenessFormula_topValidOn_locallyConnected`: validity on any
  `LocallyConnectedSpace`.
- `Papers.arxiv_2611_12499.dtlIncompletenessFormula_topValidOn_plane`: validity on
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2611_12499.not_dtlIncompletenessFormula_topValid`: countermodel on `Z × ℕ`.

## Source correspondence

- `DTLR2.tex` Section 2: `topological_bisimulation`,
  `topological_bisimulation_isOpen`, `topological_bisimulation_unimodal`.
- `DTLR2.tex` Section 7: `dtlIncompletenessFormula`,
  `dtlIncompletenessFormula_topValidOn_locallyConnected`,
  `dtlIncompletenessFormula_topValidOn_plane`, `not_dtlIncompletenessFormula_topValid`.

## Formalization notes

In `DTLR2.tex` Section 2, $\gamma : Z \subset X \to Y$ is assumed continuous and
open with $f_Y \gamma = \gamma f_X$, and the conclusion is stated for $\mathbf{x} \in Z^\circ$.
If $Z$ is not open and $f_X$ maps a point of $Z^\circ$ to $Z \setminus Z^\circ$, the $\bigcirc$ and
$\Box$ modalities fail to commute; invariance $f_X(Z^\circ) \subseteq Z^\circ$ (automatic when
$Z$ is open, as in Sections 3 and 6) repairs this. In Section 7 (`DTLR2.tex:1223`),
`$(x,0)\not\models\varphi$` refers to $x = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2611_12499

section TopologicalBisimulation

open DTLFormula

private lemma isOpen_inter_interior_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {Z : Set X} {γ : Z → Y} (hγCont : Continuous γ) {W : Set Y} (hWopen : IsOpen W) :
    IsOpen (interior Z ∩ Subtype.val '' (γ ⁻¹' W)) := by
  have h1 : IsOpen (Subtype.val ⁻¹' (interior Z ∩ Subtype.val '' (γ ⁻¹' W)) :
      Set (interior Z)) := by
    have hPre :
        (Subtype.val ⁻¹' (interior Z ∩ Subtype.val '' (γ ⁻¹' W)) : Set (interior Z)) =
          (fun x : interior Z ↦ (⟨x.1, interior_subset x.2⟩ : Z)) ⁻¹' (γ ⁻¹' W) := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨_, a, ha, haW, hax⟩
        have hEq : (⟨x, interior_subset hx⟩ : Z) = ⟨a, ha⟩ := Subtype.ext hax.symm
        simpa [hEq] using haW
      · intro hxW
        exact ⟨hx, x, interior_subset hx, hxW, rfl⟩
    rw [hPre]
    refine (hWopen.preimage hγCont).preimage ?_
    exact continuous_subtype_val.subtype_mk (fun x ↦ interior_subset x.2)
  have hEmb : Topology.IsOpenEmbedding (Subtype.val : interior Z → X) :=
    isOpen_interior.isOpenEmbedding_subtypeVal
  have hImg := hEmb.isOpenMap _ h1
  have hImgEq :
      (Subtype.val '' (Subtype.val ⁻¹' (interior Z ∩ Subtype.val '' (γ ⁻¹' W)) :
        Set (interior Z))) = interior Z ∩ Subtype.val '' (γ ⁻¹' W) := by
    rw [Subtype.image_preimage_coe]
    ext y
    simp only [Set.mem_inter_iff]
    tauto
  simpa [hImgEq] using hImg

private lemma mapsTo_iterate_of_mapsTo {X : Type*} {f : X → X} {S : Set X}
    (hf : Set.MapsTo f S S) : ∀ n : ℕ, Set.MapsTo f^[n] S S
  | 0 => Set.mapsTo_id S
  | n + 1 => fun _ hx ↦ by
    rw [Function.iterate_succ_apply']
    exact hf (mapsTo_iterate_of_mapsTo hf n hx)

private lemma iterate_comm {X Y : Type*} (fX : X → X) (fY : Y → Y)
    {Z : Set X} (γ : Z → Y) (hfMap : Set.MapsTo fX Z Z)
    (hcomm : ∀ z : Z, fY (γ z) = γ ⟨fX z.1, hfMap z.2⟩) :
    ∀ (n : ℕ) (z : Z),
      fY^[n] (γ z) = γ ⟨fX^[n] z.1, mapsTo_iterate_of_mapsTo hfMap n z.2⟩
  | 0, z => rfl
  | n + 1, z => by
    rw [Function.iterate_succ_apply', iterate_comm fX fY γ hfMap hcomm n z,
      hcomm ⟨fX^[n] z.1, mapsTo_iterate_of_mapsTo hfMap n z.2⟩]
    simp only [Function.iterate_succ_apply']

/-- **Topological bisimulation preservation** (`DTLR2.tex`, Section 2, Theorem ):
if $\gamma : Z \to Y$ is continuous and open on $Z \subseteq X$, intertwines $f_X$ on $Z$ with
$f_Y$, pulls back $V_Y$ to $V_X$ on $Z$, and $f_X$ maps $\mathrm{interior}(Z)$ into itself, then
every point $x \in \mathrm{interior}(Z)$ satisfies the same `DTLFormula` formulas as $\gamma(x)$.
-/
theorem topological_bisimulation {P : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (fX : X → X) (fY : Y → Y) (VX : P → Set X) (VY : P → Set Y)
    {Z : Set X} (γ : Z → Y) (hγCont : Continuous γ) (hγOpen : IsOpenMap γ)
    (hfMap : Set.MapsTo fX Z Z) (hfInv : Set.MapsTo fX (interior Z) (interior Z))
    (hcomm : ∀ z : Z, fY (γ z) = γ ⟨fX z.1, hfMap z.2⟩)
    (hval : ∀ (p : P) (z : Z), z.1 ∈ VX p ↔ γ z ∈ VY p)
    (φ : DTLFormula P) :
    ∀ ⦃x : X⦄ (hx : x ∈ interior Z),
      φ.TopSatisfies fX VX x ↔ φ.TopSatisfies fY VY (γ ⟨x, interior_subset hx⟩) := by
  induction φ with
  | var p =>
    intro x hx
    simp only [topSatisfies_var]
    exact hval p ⟨x, interior_subset hx⟩
  | bot =>
    intro x _
    simp
  | imp ψ χ ihψ ihχ =>
    intro x hx
    simp only [topSatisfies_imp]
    rw [ihψ hx, ihχ hx]
  | box ψ ih =>
    intro x hx
    simp only [topSatisfies_box, mem_interior_iff_mem_nhds]
    constructor
    · rintro hnhds
      rw [mem_nhds_iff] at hnhds ⊢
      obtain ⟨U, hUsub, hUopen, hxU⟩ := hnhds
      let Vpre : Set Z := Subtype.val ⁻¹' (U ∩ interior Z)
      have hVpreOpen : IsOpen Vpre :=
        (hUopen.inter isOpen_interior).preimage continuous_subtype_val
      refine ⟨γ '' Vpre, ?_, hγOpen Vpre hVpreOpen, ⟨⟨x, interior_subset hx⟩, ⟨hxU, hx⟩, rfl⟩⟩
      rintro y ⟨z, hz, rfl⟩
      exact (ih hz.2).mp (hUsub hz.1)
    · intro hnhds
      rw [mem_nhds_iff] at hnhds ⊢
      obtain ⟨W, hWsub, hWopen, hxW⟩ := hnhds
      refine ⟨interior Z ∩ Subtype.val '' (γ ⁻¹' W), ?_,
        isOpen_inter_interior_image hγCont hWopen, ⟨hx, ⟨x, interior_subset hx⟩, hxW, rfl⟩⟩
      rintro y ⟨hyInt, z, hzW, rfl⟩
      exact (ih hyInt).mpr (hWsub hzW)
  | next ψ ih =>
    intro x hx
    simp only [topSatisfies_next]
    have hx' : fX x ∈ interior Z := hfInv hx
    have hEq := hcomm ⟨x, interior_subset hx⟩
    rw [hEq]
    exact ih hx'
  | henceforth ψ ih =>
    intro x hx
    simp only [topSatisfies_henceforth]
    constructor
    · intro h n
      have hxn : fX^[n] x ∈ interior Z := mapsTo_iterate_of_mapsTo hfInv n hx
      have hIt := iterate_comm fX fY γ hfMap hcomm n ⟨x, interior_subset hx⟩
      rw [hIt]
      exact (ih hxn).mp (h n)
    · intro h n
      have hxn : fX^[n] x ∈ interior Z := mapsTo_iterate_of_mapsTo hfInv n hx
      have hIt := iterate_comm fX fY γ hfMap hcomm n ⟨x, interior_subset hx⟩
      have hn := h n
      rw [hIt] at hn
      exact (ih hxn).mpr hn

/-- Specialization of `topological_bisimulation` when $Z$ is open in $X$, in which case
$f_X(Z^\circ) \subseteq Z^\circ$ follows immediately from $f_X(Z) \subseteq Z$. -/
theorem topological_bisimulation_isOpen {P : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (fX : X → X) (fY : Y → Y) (VX : P → Set X) (VY : P → Set Y)
    {Z : Set X} (hZ : IsOpen Z) (γ : Z → Y) (hγCont : Continuous γ) (hγOpen : IsOpenMap γ)
    (hfMap : Set.MapsTo fX Z Z)
    (hcomm : ∀ z : Z, fY (γ z) = γ ⟨fX z.1, hfMap z.2⟩)
    (hval : ∀ (p : P) (z : Z), z.1 ∈ VX p ↔ γ z ∈ VY p)
    (φ : DTLFormula P) :
    ∀ ⦃x : X⦄ (hx : x ∈ Z),
      φ.TopSatisfies fX VX x ↔ φ.TopSatisfies fY VY (γ ⟨x, hx⟩) := by
  intro x hx
  have hxInt : x ∈ interior Z := by simpa [hZ.interior_eq] using hx
  have hfInv : Set.MapsTo fX (interior Z) (interior Z) := by
    simpa [hZ.interior_eq] using hfMap
  exact topological_bisimulation fX fY VX VY γ hγCont hγOpen hfMap hfInv hcomm hval φ hxInt

/-- Static (`S4` / `UnimodalFormula`) specialization of `topological_bisimulation`, which needs
no invariance of `interior Z` under dynamics. -/
theorem topological_bisimulation_unimodal {P : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (VX : P → Set X) (VY : P → Set Y)
    {Z : Set X} (γ : Z → Y) (hγCont : Continuous γ) (hγOpen : IsOpenMap γ)
    (hval : ∀ (p : P) (z : Z), z.1 ∈ VX p ↔ γ z ∈ VY p)
    (ψ : UnimodalFormula P) :
    ∀ ⦃x : X⦄ (hx : x ∈ interior Z),
      (DTLFormula.ofUnimodal ψ).TopSatisfies id VX x ↔
        (DTLFormula.ofUnimodal ψ).TopSatisfies id VY (γ ⟨x, interior_subset hx⟩) := by
  intro x hx
  exact topological_bisimulation id id VX VY γ hγCont hγOpen (Set.mapsTo_id Z)
    (Set.mapsTo_id (interior Z)) (fun _ ↦ rfl) hval (DTLFormula.ofUnimodal ψ) hx

/-- Counterexample showing that if $Z \subseteq X$ is not open and $f_X(Z^\circ) \not\subseteq
Z^\circ$, the conclusion of `Theorem ` at $x \in Z^\circ$ can fail for
$\varphi = \bigcirc \Box p$. -/
theorem bisimulation_nonopen_counterexample :
    let X := ℝ
    let Y := Unit
    let Z : Set X := Set.Icc 0 1
    let fX : X → X := fun _ ↦ 0
    let fY : Y → Y := id
    let γ : Z → Y := fun _ ↦ ()
    let VX : Unit → Set X := fun _ ↦ Z
    let VY : Unit → Set Y := fun _ ↦ Set.univ
    let φ : DTLFormula Unit := .next (.box (.var ()))
    Continuous γ ∧ IsOpenMap γ ∧ Set.MapsTo fX Z Z ∧
      (∀ z : Z, fY (γ z) = γ ⟨fX z.1, by simp [fX, Z]⟩) ∧
      (∀ (p : Unit) (z : Z), z.1 ∈ VX p ↔ γ z ∈ VY p) ∧
      ((1 / 2 : ℝ) ∈ interior Z) ∧
      (φ.TopSatisfies fY VY (γ ⟨1 / 2, by simp [Z]; norm_num⟩)) ∧
      ¬ φ.TopSatisfies fX VX (1 / 2 : ℝ) := by
  refine ⟨continuous_const, ?_, ?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro U _
    by_cases hU : U.Nonempty
    · obtain ⟨u, hu⟩ := hU
      have hEq : (fun _ : Set.Icc (0 : ℝ) 1 ↦ ()) '' U = Set.univ := by
        ext ⟨⟩
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨u, hu, rfl⟩⟩
      simp [hEq]
    · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.image_empty]
      exact isOpen_empty
  · intro _ _
    simp [Set.mem_Icc]
  · intro _ z
    simp [z.2]
  · rw [interior_Icc]
    norm_num
  · simp [topSatisfies_next, topSatisfies_box]
  · simp [topSatisfies_next, topSatisfies_box, interior_Icc]

end TopologicalBisimulation

section Incompleteness

open DTLFormula

/-- The dynamic topological formula
$\varphi = \Box(\ast(\Box p \lor \Box \neg p)) \land \ast p \to \Box \ast p$ (`DTLR2.tex`
Section 7), which is valid on all locally connected topological spaces (and in particular
$\mathbb{R}^2$) but not on arbitrary topological spaces. -/
def dtlIncompletenessFormula {P : Type*} (p : P) : DTLFormula P :=
  ((box (henceforth ((box (var p)).or (box (var p).neg)))).and (henceforth (var p))).imp
    (box (henceforth (var p)))

/-- Definitional unfolding of `dtlIncompletenessFormula`. -/
lemma dtlIncompletenessFormula_def {P : Type*} (p : P) :
    dtlIncompletenessFormula p =
      ((box (henceforth ((box (var p)).or (box (var p).neg)))).and (henceforth (var p))).imp
        (box (henceforth (var p))) := rfl

/-- `dtlIncompletenessFormula` is valid in every dynamic topological model on a locally connected
space (`DTLR2.tex` Section 7). -/
theorem dtlIncompletenessFormula_topValidOn_locallyConnected {P : Type*}
    (X : Type*) [TopologicalSpace X] [LocallyConnectedSpace X] (p : P) :
    (dtlIncompletenessFormula p).TopValidOn X := by
  intro f V x
  rw [dtlIncompletenessFormula_def, topSatisfies_imp, topSatisfies_and]
  rintro ⟨hbox, hp⟩
  rw [topSatisfies_box, mem_interior_iff_mem_nhds] at hbox ⊢
  obtain ⟨U, hUsub, hUopen, hxU, hUconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x _ hbox
  refine Filter.mem_of_superset (hUopen.mem_nhds hxU) ?_
  intro y hyU
  change (henceforth (var p)).TopSatisfies f V y
  rw [topSatisfies_henceforth]
  intro n
  have hfnCont : Continuous (f^[n]) := f.continuous.iterate n
  let A : Set X := (f^[n]) ⁻¹' interior (V p)
  let B : Set X := (f^[n]) ⁻¹' interior (V p)ᶜ
  have hAopen : IsOpen A := isOpen_interior.preimage hfnCont
  have hBopen : IsOpen B := isOpen_interior.preimage hfnCont
  have hAB : U ⊆ A ∪ B := by
    intro z hzU
    have hz : ((var p).box.or (var p).neg.box).henceforth.TopSatisfies f V z := hUsub hzU
    rw [topSatisfies_henceforth] at hz
    have hzn := hz n
    rw [topSatisfies_or, topSatisfies_box, topSatisfies_box] at hzn
    simpa [A, B, topSatisfies_neg, topSatisfies_var] using hzn
  have hDisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    have h1 : (f^[n]) z ∈ V p := interior_subset hzA
    have h2 : (f^[n]) z ∈ (V p)ᶜ := interior_subset hzB
    exact h2 h1
  have hxA : x ∈ A := by
    rcases hAB hxU with hxA | hxB
    · exact hxA
    · exfalso
      have hxVp : f^[n] x ∈ V p := by
        rw [topSatisfies_henceforth] at hp
        simpa [topSatisfies_var] using hp n
      exact interior_subset hxB hxVp
  have hUsubA : U ⊆ A :=
    hUconn.isPreconnected.subset_left_of_subset_union hAopen hBopen hDisj hAB ⟨x, hxU, hxA⟩
  exact interior_subset (hUsubA hyU)

/-- `dtlIncompletenessFormula` is valid on the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem dtlIncompletenessFormula_topValidOn_plane {P : Type*} (p : P) :
    (dtlIncompletenessFormula p).TopValidOn (EuclideanSpace ℝ (Fin 2)) :=
  dtlIncompletenessFormula_topValidOn_locallyConnected (EuclideanSpace ℝ (Fin 2)) p

/-- The subspace $\{0\} \cup \{1 / (n + 1) : n \in \mathbb{N}\} \subset \mathbb{R}$ used in the
Section 7 countermodel of `DTLR2.tex`. -/
def countermodelBase : Set ℝ :=
  {x : ℝ | x = 0 ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}

/-- The point $0 \in \mathrm{countermodelBase}$. -/
lemma zero_mem_countermodelBase : (0 : ℝ) ∈ countermodelBase := Or.inl rfl

/-- Each $1 / (n + 1)$ lies in `countermodelBase`. -/
lemma inv_succ_mem_countermodelBase (n : ℕ) : (1 / ((n : ℝ) + 1)) ∈ countermodelBase :=
  Or.inr ⟨n, rfl⟩

private lemma isOpen_singleton_inv_succ (n : ℕ) :
    IsOpen ({⟨1 / ((n : ℝ) + 1), inv_succ_mem_countermodelBase n⟩} : Set countermodelBase) := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  let δ : ℝ := r - 1 / ((n : ℝ) + 2)
  have hrPos : 0 < r := by positivity
  have hδPos : 0 < δ := by
    dsimp [δ, r]
    rw [sub_pos, one_div_lt_one_div] <;> linarith
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨x, hx⟩ hEq
  simp only [Set.mem_singleton_iff, Subtype.mk.injEq] at hEq
  subst hEq
  rw [nhds_induced, Filter.mem_comap]
  refine ⟨Metric.ball r δ, Metric.ball_mem_nhds r hδPos, ?_⟩
  rintro ⟨y, hy⟩ hyBall
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, Set.mem_singleton_iff,
    Subtype.mk.injEq] at hyBall ⊢
  rcases hy with rfl | ⟨m, rfl⟩
  · exfalso
    have : r < δ := by simpa [abs_of_pos hrPos] using hyBall
    dsimp [δ] at this
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  · by_cases hmn : m = n
    · simp [hmn]
    · exfalso
      rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
      · have hle : m + 1 ≤ n := hlt
        have hstep : 1 / ((m : ℝ) + 1) - r ≥ r - 1 / ((n : ℝ) + 2) := by
          have h1 : (n : ℝ) ≥ 1 := by exact_mod_cast Nat.one_le_of_lt hlt
          dsimp [r]
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hle
          have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hcomp : 1 / ((m : ℝ) + 1) ≥ 1 / (n : ℝ) :=
            one_div_le_one_div_of_le (by positivity) this
          have hmid : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) ≥ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
            field_simp
            nlinarith
          linarith
        have habs : |1 / ((m : ℝ) + 1) - r| = 1 / ((m : ℝ) + 1) - r :=
          abs_of_nonneg (by
            dsimp [r]
            have hm_le_n : (m : ℝ) ≤ n := by exact_mod_cast hlt.le
            rw [sub_nonneg, one_div_le_one_div] <;> linarith)
        rw [habs] at hyBall
        dsimp [δ] at hyBall
        linarith
      · have hge : n + 2 ≤ m + 1 := by omega
        have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) := by
          rw [one_div_le_one_div] <;> [exact_mod_cast hge; positivity; positivity]
        have habs : |1 / ((m : ℝ) + 1) - r| = r - 1 / ((m : ℝ) + 1) := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (by
            dsimp [r]
            have hn_le_m : (n : ℝ) ≤ m := by exact_mod_cast hgt.le
            rw [sub_nonneg, one_div_le_one_div] <;> linarith)
        rw [habs] at hyBall
        dsimp [δ] at hyBall
        linarith

/-- `dtlIncompletenessFormula` is not valid on arbitrary topological spaces, as witnessed by the
countermodel `countermodelBase × ℕ` (`DTLR2.tex` Section 7). -/
theorem not_dtlIncompletenessFormula_topValid :
    ¬ (dtlIncompletenessFormula ()).TopValid.{0, 0} := by
  intro hValid
  let X := countermodelBase × ℕ
  let f : C(X, X) := ⟨fun ⟨z, n⟩ ↦ ⟨z, n + 1⟩,
    continuous_fst.prodMk (continuous_of_discreteTopology.comp continuous_snd)⟩
  let V : Unit → Set X := fun _ ↦ {⟨z, n⟩ : X | n = 0 ∨ (z.1 : ℝ) < 1 / (n : ℝ)}
  let x₀ : X := (⟨0, zero_mem_countermodelBase⟩, 0)
  have hSat := hValid X f V x₀
  rw [dtlIncompletenessFormula_def, topSatisfies_imp, topSatisfies_and] at hSat
  have hBoxDisj :
      ((box (henceforth ((box (var ())).or (box (var ()).neg)))).TopSatisfies f V x₀) := by
    rw [topSatisfies_box, mem_interior_iff_mem_nhds, mem_nhds_iff]
    refine ⟨Set.univ ×ˢ ({0} : Set ℕ), ?_, isOpen_univ.prod (isOpen_discrete _), ⟨trivial, rfl⟩⟩
    rintro ⟨⟨z, hz⟩, k⟩ ⟨_, hk0⟩
    simp only [Set.mem_singleton_iff] at hk0
    subst hk0
    change ((var ()).box.or (var ()).neg.box).henceforth.TopSatisfies f V (⟨z, hz⟩, 0)
    rw [topSatisfies_henceforth]
    intro n
    have hfn : f^[n] (⟨z, hz⟩, 0) = (⟨z, hz⟩, n) := by
      clear * -
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
    rw [topSatisfies_or, topSatisfies_box, topSatisfies_box, hfn]
    simp only [mem_interior_iff_mem_nhds, mem_nhds_iff]
    by_cases hn0 : n = 0
    · left
      subst hn0
      refine ⟨Set.univ ×ˢ ({0} : Set ℕ), ?_, isOpen_univ.prod (isOpen_discrete _), ⟨trivial, rfl⟩⟩
      rintro ⟨w, m⟩ ⟨_, hm⟩
      simp only [Set.mem_singleton_iff] at hm
      exact Or.inl hm
    · rcases hz with rfl | ⟨m, rfl⟩
      · left
        let S : Set countermodelBase := Subtype.val ⁻¹' Set.Iio (1 / (n : ℝ))
        have hSopen : IsOpen S := isOpen_Iio.preimage continuous_subtype_val
        refine ⟨S ×ˢ ({n} : Set ℕ), ?_, hSopen.prod (isOpen_discrete _), ?_⟩
        · rintro ⟨w, k⟩ ⟨hwS, hk⟩
          simp only [Set.mem_singleton_iff] at hk
          subst hk
          exact Or.inr hwS
        · refine ⟨?_, rfl⟩
          change (0 : ℝ) < 1 / (n : ℝ)
          exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
      · by_cases hlt : 1 / ((m : ℝ) + 1) < 1 / (n : ℝ)
        · left
          refine ⟨{⟨1 / ((m : ℝ) + 1), inv_succ_mem_countermodelBase m⟩} ×ˢ ({n} : Set ℕ), ?_,
            (isOpen_singleton_inv_succ m).prod (isOpen_discrete _), ⟨rfl, rfl⟩⟩
          rintro ⟨w, k⟩ ⟨hw, hk⟩
          simp only [Set.mem_singleton_iff] at hw hk
          subst hk
          exact Or.inr (by simpa [hw] using hlt)
        · right
          refine ⟨{⟨1 / ((m : ℝ) + 1), inv_succ_mem_countermodelBase m⟩} ×ˢ ({n} : Set ℕ), ?_,
            (isOpen_singleton_inv_succ m).prod (isOpen_discrete _), ⟨rfl, rfl⟩⟩
          rintro ⟨w, k⟩ ⟨hw, hk⟩
          simp only [Set.mem_singleton_iff] at hw hk
          subst hk
          change (w, k) ∈ topEval (⇑f) V (var ()).neg
          rw [topEval_neg, Set.mem_compl_iff, topEval_var]
          change ¬ (k = 0 ∨ (w.1 : ℝ) < 1 / (k : ℝ))
          push Not
          refine ⟨hn0, ?_⟩
          simpa [hw] using le_of_not_gt hlt
  have hAstP : (henceforth (var ())).TopSatisfies f V x₀ := by
    rw [topSatisfies_henceforth]
    intro n
    have hfn : f^[n] x₀ = (⟨0, zero_mem_countermodelBase⟩, n) := by
      clear * -
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl
    rw [topSatisfies_var, hfn]
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    · right
      exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
  have hConcl := hSat ⟨hBoxDisj, hAstP⟩
  rw [topSatisfies_box, mem_interior_iff_mem_nhds, mem_nhds_iff] at hConcl
  obtain ⟨U, hUsub, hUopen, hx₀U⟩ := hConcl
  have hU0 : (⟨0, zero_mem_countermodelBase⟩ : countermodelBase) ∈
      (fun z : countermodelBase ↦ (z, 0)) ⁻¹' U := hx₀U
  have hPreOpen : IsOpen ((fun z : countermodelBase ↦ (z, 0)) ⁻¹' U) :=
    hUopen.preimage (continuous_id.prodMk continuous_const)
  rw [isOpen_iff_mem_nhds] at hPreOpen
  have hNhds := hPreOpen _ hU0
  rw [nhds_induced, Filter.mem_comap] at hNhds
  obtain ⟨W, hWnhds, hWsub⟩ := hNhds
  rw [Metric.mem_nhds_iff] at hWnhds
  obtain ⟨ε, hεPos, hεSub⟩ := hWnhds
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hεPos
  let y : countermodelBase := ⟨1 / ((N : ℝ) + 1), inv_succ_mem_countermodelBase N⟩
  have hyBall : (y.1 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact hN
  have hyU : (y, 0) ∈ U := hWsub (hεSub hyBall)
  have hySat : (var ()).henceforth.TopSatisfies f V (y, 0) := hUsub hyU
  rw [topSatisfies_henceforth] at hySat
  have hyN1 := hySat (N + 1)
  have hfn : f^[N + 1] (y, 0) = (y, N + 1) := by
    clear * -
    induction (N + 1) with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  rw [topSatisfies_var, hfn] at hyN1
  rcases hyN1 with hzero | hlt
  · omega
  · simp only [y, Nat.cast_add, Nat.cast_one] at hlt
    exact lt_irrefl _ hlt

end Incompleteness

end Papers.arxiv_2611_12499
