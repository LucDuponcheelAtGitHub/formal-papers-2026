module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness
   or uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import Papers.arxiv_2603_26503.Defs

import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.arxiv_2603_26503.DefinableConservative

/-!
# O-Minimal Definable Set-Valued Toolkit and Castaing Representation

Establishes closure properties of o-minimal definability under continuous linear maps, composition,
inner products, pointwise closure, pointwise convex hull, Fréchet derivative adjoints, and the
definable Castaing representation theorem (Lemma A.4, `paper.tex:1096–1100`,
`[Pauwels 2023, Lemma 8]`) for `arXiv:2603.26503` (2026-04-22 snapshot) under standard Lean axioms.

## Main declarations

- `isDefinableMapIn_continuousLinearMap`, `IsDefinableMapIn.comp`, `IsDefinableFunIn.comp_map`,
  `IsDefinableMapIn.inner`: definable map and inner-product closure.
- `IsDefinableSetValuedIn.closure`, `IsDefinableSetValuedIn.convexHull`: closure and convex-hull
  stability of definable set-valued maps.
- `IsDefinableMapIn.fderiv_of_contDiff`, `isDefinableMapIn_gradient_of_contDiff`: definability of
  `C¹` Fréchet derivative adjoints and Euclidean gradients.
- `exists_definable_castaing`: definable Castaing representation (Lemma A.4, `paper.tex:1096–1100`).

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Definition 3.4 (`paper.tex:639–643`), Lemma A.4 (`paper.tex:1096–1100`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

section DefinableToolkit

/-- Finite sums of definable scalar functions on a definable domain are definable. -/
theorem isDefinableFun_finset_sum {O : Real.OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : O.IsDefinable U) {ι : Type*} (s : Finset ι)
    {g : ι → (Fin n → ℝ) → ℝ} (hg : ∀ i ∈ s, O.IsDefinableFun U (g i)) :
    O.IsDefinableFun U (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Real.OMinimalStructure.IsDefinableFun.const hU 0
  | @insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (hg i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma splitLeft_eq {p n : ℕ} (z : Fin (p + n) → ℝ) (i : Fin p) :
    Real.OMinimalStructure.splitLeft z i = z (Fin.castAdd n i) := rfl

private lemma splitRight_eq {p n : ℕ} (z : Fin (p + n) → ℝ) (j : Fin n) :
    Real.OMinimalStructure.splitRight z j = z (Fin.natAdd p j) := rfl

/-- Global definable maps are characterized by the definability of their coordinate graphs. -/
theorem isDefinableMap_iff_graph {O : Real.OMinimalStructure} {p m : ℕ}
    {f : (Fin p → ℝ) → (Fin m → ℝ)} :
    O.IsDefinableMap Set.univ f ↔
      O.IsDefinable {z : Fin (p + m) → ℝ |
        Real.OMinimalStructure.splitRight z = f (Real.OMinimalStructure.splitLeft z)} := by
  constructor
  · intro hf
    rw [Real.OMinimalStructure.isDefinableMap_iff] at hf
    have hU := Real.OMinimalStructure.IsDefinable.univ O (p + m)
    have hL : O.IsDefinableMap Set.univ
        (fun z : Fin (p + m) → ℝ ↦ Real.OMinimalStructure.splitLeft z) :=
      ⟨hU, fun i ↦ (Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd m i)).congr
        fun z _ ↦ (splitLeft_eq z i).symm⟩
    refine (Real.OMinimalStructure.IsDefinable.iInter_fin (k := m) fun j ↦
      Real.OMinimalStructure.IsDefinable.eq_fun
        ((Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.natAdd p j)).congr
          fun z _ ↦ (splitRight_eq z j).symm)
        ((hf.2 j).comp_map hL (Set.mapsTo_univ _ _))).of_eq ?_
    ext z
    simp [funext_iff]
  · intro hG
    rw [Real.OMinimalStructure.isDefinableMap_iff]
    refine ⟨Real.OMinimalStructure.IsDefinable.univ O p, fun j ↦ ?_⟩
    rw [Real.OMinimalStructure.isDefinableFun_iff]
    let σ : Fin (p + m) → Fin ((p + 1) + m) :=
      Fin.addCases (fun i ↦ Fin.castAdd m (Fin.castSucc i)) (fun k ↦ Fin.natAdd (p + 1) k)
    have hpre : O.IsDefinable {w : Fin ((p + 1) + m) → ℝ |
        w ∘ σ ∈ {z : Fin (p + m) → ℝ |
          Real.OMinimalStructure.splitRight z = f (Real.OMinimalStructure.splitLeft z)} ∧
        w (Fin.natAdd (p + 1) j) = w (Fin.castAdd m (Fin.last p))} :=
      (hG.preimage_coord σ).inter
        (Real.OMinimalStructure.IsDefinable.eq_coord O
          (Fin.natAdd (p + 1) j) (Fin.castAdd m (Fin.last p)))
    refine hpre.exists_append.of_eq ?_
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    constructor
    · rintro ⟨y, h₁, h₂⟩
      have hleft : Real.OMinimalStructure.splitLeft (Fin.append z y ∘ σ) = Fin.init z := by
        ext i
        rw [splitLeft_eq, Function.comp_apply]
        dsimp only [σ]
        rw [Fin.addCases_left, Fin.append_left]
        rfl
      have hright : Real.OMinimalStructure.splitRight (Fin.append z y ∘ σ) = y := by
        ext k
        rw [splitRight_eq, Function.comp_apply]
        dsimp only [σ]
        rw [Fin.addCases_right, Fin.append_right]
      have hlast : Fin.append z y (Fin.castAdd m (Fin.last p)) = z (Fin.last p) := by
        simp [Fin.append_left]
      have hnat : Fin.append z y (Fin.natAdd (p + 1) j) = y j := by
        simp [Fin.append_right]
      rw [hleft, hright] at h₁
      rw [hnat, hlast] at h₂
      rw [← h₂, h₁]
    · intro hz
      refine ⟨f (Fin.init z), ?_, ?_⟩
      · have hleft : Real.OMinimalStructure.splitLeft (Fin.append z (f (Fin.init z)) ∘ σ) =
            Fin.init z := by
          ext i
          rw [splitLeft_eq, Function.comp_apply]
          dsimp only [σ]
          rw [Fin.addCases_left, Fin.append_left]
          rfl
        have hright : Real.OMinimalStructure.splitRight (Fin.append z (f (Fin.init z)) ∘ σ) =
            f (Fin.init z) := by
          ext k
          rw [splitRight_eq, Function.comp_apply]
          dsimp only [σ]
          rw [Fin.addCases_right, Fin.append_right]
        rw [hleft, hright]
      · simp [Fin.append_left, Fin.append_right, hz]

/-- Every continuous linear map `L : E →L[ℝ] F` is definable in every o-minimal structure `O`. -/
theorem isDefinableMapIn_continuousLinearMap {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    (O : Real.OMinimalStructure) {d₁ d₂ : ℕ}
    (e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)) (e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)) (L : E →L[ℝ] F) :
    IsDefinableMapIn O e₁ e₂ L := by
  rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
  have hU := Real.OMinimalStructure.IsDefinable.univ O d₁
  refine ⟨hU, fun j ↦ ?_⟩
  have hsum : O.IsDefinableFun Set.univ
      (fun v : Fin d₁ → ℝ ↦ ∑ i : Fin d₁, v i * e₂ (L (e₁.symm (Pi.single i 1))) j) :=
    isDefinableFun_finset_sum hU Finset.univ fun i _ ↦
      (Real.OMinimalStructure.IsDefinableFun.proj hU i).mul
        (Real.OMinimalStructure.IsDefinableFun.const hU _)
  refine hsum.congr fun v _ ↦ ?_
  have hv : v = ∑ i : Fin d₁, v i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Composition of definable maps preserves `IsDefinableMapIn`. -/
theorem IsDefinableMapIn.comp {E F G : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace G] [AddCommMonoid G]
    [Module ℝ G] {O : Real.OMinimalStructure} {d₁ d₂ d₃ : ℕ}
    {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)} {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)} {e₃ : G ≃L[ℝ] (Fin d₃ → ℝ)}
    {g : F → G} {f : E → F} (hg : IsDefinableMapIn O e₂ e₃ g) (hf : IsDefinableMapIn O e₁ e₂ f) :
    IsDefinableMapIn O e₁ e₃ (g ∘ f) := by
  rw [isDefinableMapIn_iff] at hg hf ⊢
  have hcomp := hg.comp hf (Set.mapsTo_univ _ _)
  refine ⟨hcomp.1, fun j ↦ (hcomp.2 j).congr fun v _ ↦ ?_⟩
  simp [Function.comp_apply]

/-- Composition of a definable scalar function with a definable map preserves `IsDefinableFunIn`. -/
theorem IsDefinableFunIn.comp_map {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {O : Real.OMinimalStructure} {d₁ d₂ : ℕ} {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)}
    {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)} {g : F → ℝ} {f : E → F}
    (hg : IsDefinableFunIn O e₂ g) (hf : IsDefinableMapIn O e₁ e₂ f) :
    IsDefinableFunIn O e₁ (g ∘ f) := by
  rw [isDefinableFunIn_iff] at hg ⊢
  rw [isDefinableMapIn_iff] at hf
  exact (hg.comp_map hf (Set.mapsTo_univ _ _)).congr fun v _ ↦ by simp [Function.comp_apply]

/-- Inner product of two definable maps into a real inner product space is definable. -/
theorem IsDefinableMapIn.inner {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {O : Real.OMinimalStructure} {d₁ d₂ : ℕ}
    {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)} {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)} {f g : E → F}
    (hf : IsDefinableMapIn O e₁ e₂ f) (hg : IsDefinableMapIn O e₁ e₂ g) :
    IsDefinableFunIn O e₁ (fun x ↦ ⟪f x, g x⟫_ℝ) := by
  rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff] at hf hg
  rw [isDefinableFunIn_iff]
  have hU := Real.OMinimalStructure.IsDefinable.univ O d₁
  have hsum : O.IsDefinableFun Set.univ (fun v : Fin d₁ → ℝ ↦
      ∑ i : Fin d₂, ∑ j : Fin d₂,
        (e₂ (f (e₁.symm v)) i * e₂ (g (e₁.symm v)) j) *
          ⟪e₂.symm (Pi.single i 1), e₂.symm (Pi.single j 1)⟫_ℝ) :=
    isDefinableFun_finset_sum hU Finset.univ fun i _ ↦
      isDefinableFun_finset_sum hU Finset.univ fun j _ ↦
        ((hf.2 i).mul (hg.2 j)).mul (Real.OMinimalStructure.IsDefinableFun.const hU _)
  refine hsum.congr fun v _ ↦ ?_
  have hdecomp : ∀ y : F, y = ∑ i : Fin d₂, e₂ y i • e₂.symm (Pi.single i 1) := fun y ↦ by
    apply e₂.injective
    have hy : e₂ y = ∑ i : Fin d₂, e₂ y i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  conv_rhs => rw [hdecomp (f (e₁.symm v)), hdecomp (g (e₁.symm v))]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (e₂.symm (Pi.single j 1)) (e₂.symm (Pi.single i 1))]; ring

/-- Pointwise closure preserves `IsDefinableSetValuedIn`. -/
theorem IsDefinableSetValuedIn.closure {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {O : Real.OMinimalStructure} {d₁ d₂ : ℕ}
    {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)} {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)} {J : E → Set F}
    (hJ : IsDefinableSetValuedIn O e₁ e₂ J) :
    IsDefinableSetValuedIn O e₁ e₂ (fun x ↦ _root_.closure (J x)) := by
  rw [isDefinableSetValuedIn_iff] at hJ ⊢
  refine hJ.closure_fiber.of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq]
  have hfib : {y : Fin d₂ → ℝ |
      e₂.symm (fun j ↦ Fin.append (Real.OMinimalStructure.splitLeft z) y (Fin.natAdd d₁ j)) ∈
        J (e₁.symm (fun i ↦
          Fin.append (Real.OMinimalStructure.splitLeft z) y (Fin.castAdd d₂ i)))} =
      e₂ '' J (e₁.symm (Real.OMinimalStructure.splitLeft z)) := by
    ext y
    simp only [Fin.append_left, Fin.append_right, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun h ↦ ⟨e₂.symm y, h, e₂.apply_symm_apply y⟩,
      fun ⟨w, hw, hwy⟩ ↦ by simpa [← hwy] using hw⟩
  have himg_cl : (⇑e₂ '' _root_.closure (J (e₁.symm (Real.OMinimalStructure.splitLeft z)))) =
      _root_.closure (⇑e₂ '' J (e₁.symm (Real.OMinimalStructure.splitLeft z))) :=
    e₂.toHomeomorph.image_closure _
  rw [hfib, ← himg_cl]
  change Real.OMinimalStructure.splitRight z ∈
      e₂ '' _root_.closure (J (e₁.symm (Real.OMinimalStructure.splitLeft z))) ↔
    e₂.symm (fun j ↦ z (Fin.natAdd d₁ j)) ∈
      _root_.closure (J (e₁.symm (fun i ↦ z (Fin.castAdd d₂ i))))
  have hL : (fun i ↦ z (Fin.castAdd d₂ i)) = Real.OMinimalStructure.splitLeft z :=
    funext fun i ↦ (splitLeft_eq z i).symm
  have hR : (fun j ↦ z (Fin.natAdd d₁ j)) = Real.OMinimalStructure.splitRight z :=
    funext fun j ↦ (splitRight_eq z j).symm
  rw [hL, hR, Set.mem_image]
  exact ⟨fun ⟨w, hw, hwy⟩ ↦ by rwa [← hwy, e₂.symm_apply_apply],
    fun h ↦ ⟨e₂.symm (Real.OMinimalStructure.splitRight z), h, e₂.apply_symm_apply _⟩⟩

/-- Pointwise convex hull preserves `IsDefinableSetValuedIn`. -/
theorem IsDefinableSetValuedIn.convexHull {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Real.OMinimalStructure} {d₁ d₂ : ℕ}
    {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)} {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)} {J : E → Set F}
    (hJ : IsDefinableSetValuedIn O e₁ e₂ J) :
    IsDefinableSetValuedIn O e₁ e₂ (fun x ↦ _root_.convexHull ℝ (J x)) := by
  rw [isDefinableSetValuedIn_iff] at hJ ⊢
  let r := Module.finrank ℝ (Fin d₂ → ℝ)
  let eqV : (Fin (r + 1) × Fin d₂) ≃ Fin ((r + 1) * d₂) := finProdFinEquiv
  let M := (d₁ + d₂) + ((r + 1) + (r + 1) * d₂)
  have hU := Real.OMinimalStructure.IsDefinable.univ O M
  let zCoord : (Fin M → ℝ) → Fin (d₁ + d₂) → ℝ := Real.OMinimalStructure.splitLeft
  let wCoord : (Fin M → ℝ) → Fin (r + 1) → ℝ := fun u ↦
    Real.OMinimalStructure.splitLeft (Real.OMinimalStructure.splitRight u)
  let vCoord : (Fin M → ℝ) → Fin (r + 1) → Fin d₂ → ℝ := fun u k j ↦
    Real.OMinimalStructure.splitRight (Real.OMinimalStructure.splitRight u) (eqV (k, j))
  have hw_fun : ∀ k : Fin (r + 1), O.IsDefinableFun Set.univ (fun u : Fin M → ℝ ↦ wCoord u k) :=
    fun k ↦ Real.OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (d₁ + d₂) (Fin.castAdd ((r + 1) * d₂) k))
  have hv_fun : ∀ (k : Fin (r + 1)) (j : Fin d₂),
      O.IsDefinableFun Set.univ (fun u : Fin M → ℝ ↦ vCoord u k j) :=
    fun k j ↦ Real.OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (d₁ + d₂) (Fin.natAdd (r + 1) (eqV (k, j))))
  have hzR_fun : ∀ j : Fin d₂,
      O.IsDefinableFun Set.univ
        (fun u : Fin M → ℝ ↦ Real.OMinimalStructure.splitRight (zCoord u) j) :=
    fun j ↦ Real.OMinimalStructure.IsDefinableFun.proj hU
      (Fin.castAdd ((r + 1) + (r + 1) * d₂) (Fin.natAdd d₁ j))
  have h1 : O.IsDefinable {u : Fin M → ℝ | ∀ k : Fin (r + 1), 0 ≤ wCoord u k} := by
    refine (Real.OMinimalStructure.IsDefinable.iInter_fin (k := r + 1) fun k ↦
      Real.OMinimalStructure.IsDefinable.le_fun
        (Real.OMinimalStructure.IsDefinableFun.const hU 0) (hw_fun k)).of_eq ?_
    ext u; simp
  have h2 : O.IsDefinable {u : Fin M → ℝ | ∑ k : Fin (r + 1), wCoord u k = 1} := by
    refine (Real.OMinimalStructure.IsDefinable.eq_fun
      (isDefinableFun_finset_sum hU Finset.univ fun k _ ↦ hw_fun k)
      (Real.OMinimalStructure.IsDefinableFun.const hU 1)).of_eq ?_
    ext u; simp
  have h3 : O.IsDefinable {u : Fin M → ℝ | ∀ k : Fin (r + 1),
      wCoord u k = 0 ∨
        Fin.append (Real.OMinimalStructure.splitLeft (zCoord u)) (vCoord u k) ∈
          {z : Fin (d₁ + d₂) → ℝ |
            e₂.symm (fun j ↦ z (Fin.natAdd d₁ j)) ∈
              J (e₁.symm (fun i ↦ z (Fin.castAdd d₂ i)))}} := by
    let Fk : Fin (r + 1) → Set (Fin M → ℝ) := fun k ↦
      {u : Fin M → ℝ | wCoord u k = 0 ∨
        Fin.append (Real.OMinimalStructure.splitLeft (zCoord u)) (vCoord u k) ∈
          {z : Fin (d₁ + d₂) → ℝ |
            e₂.symm (fun j ↦ z (Fin.natAdd d₁ j)) ∈
              J (e₁.symm (fun i ↦ z (Fin.castAdd d₂ i)))}}
    refine (Real.OMinimalStructure.IsDefinable.iInter_fin (F := Fk) fun k ↦ ?_).of_eq ?_
    · have hzero : O.IsDefinable {u : Fin M → ℝ | wCoord u k = 0} :=
        (Real.OMinimalStructure.IsDefinable.eq_fun (hw_fun k)
          (Real.OMinimalStructure.IsDefinableFun.const hU 0)).of_eq (by ext u; simp)
      let σ_k : Fin (d₁ + d₂) → Fin M :=
        Fin.addCases
          (fun i ↦ Fin.castAdd ((r + 1) + (r + 1) * d₂) (Fin.castAdd d₂ i))
          (fun j ↦ Fin.natAdd (d₁ + d₂) (Fin.natAdd (r + 1) (eqV (k, j))))
      have hmem_k : O.IsDefinable {u : Fin M → ℝ |
          Fin.append (Real.OMinimalStructure.splitLeft (zCoord u)) (vCoord u k) ∈
            {z : Fin (d₁ + d₂) → ℝ |
              e₂.symm (fun j ↦ z (Fin.natAdd d₁ j)) ∈
                J (e₁.symm (fun i ↦ z (Fin.castAdd d₂ i)))}} := by
        refine (hJ.preimage_coord σ_k).of_eq ?_
        ext u
        have heq_coord : u ∘ σ_k =
            Fin.append (Real.OMinimalStructure.splitLeft (zCoord u)) (vCoord u k) := by
          ext idx
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
          · rw [Function.comp_apply, Fin.append_left]
            dsimp only [zCoord, σ_k]
            rw [splitLeft_eq, splitLeft_eq, Fin.addCases_left]
          · rw [Function.comp_apply, Fin.append_right]
            dsimp only [vCoord, σ_k]; rw [Fin.addCases_right, splitRight_eq, splitRight_eq]
        change u ∘ σ_k ∈ {z : Fin (d₁ + d₂) → ℝ |
            e₂.symm (fun j ↦ z (Fin.natAdd d₁ j)) ∈
              J (e₁.symm (fun i ↦ z (Fin.castAdd d₂ i)))} ↔
          Fin.append (Real.OMinimalStructure.splitLeft (zCoord u)) (vCoord u k) ∈
            {z : Fin (d₁ + d₂) → ℝ |
              e₂.symm (fun j ↦ z (Fin.natAdd d₁ j)) ∈
                J (e₁.symm (fun i ↦ z (Fin.castAdd d₂ i)))}
        rw [heq_coord]
      exact (hzero.union hmem_k).of_eq (by ext u; rfl)
    · ext u; simp [Fk]
  have h4 : O.IsDefinable {u : Fin M → ℝ |
      Real.OMinimalStructure.splitRight (zCoord u) =
        ∑ k : Fin (r + 1), wCoord u k • vCoord u k} := by
    refine (Real.OMinimalStructure.IsDefinable.iInter_fin (k := d₂) fun j ↦
      Real.OMinimalStructure.IsDefinable.eq_fun (hzR_fun j)
        (isDefinableFun_finset_sum hU Finset.univ fun k _ ↦
          (hw_fun k).mul (hv_fun k j))).of_eq ?_
    ext u
    simp [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcore : O.IsDefinable {u : Fin M → ℝ |
      (∀ k, 0 ≤ wCoord u k) ∧ (∑ k, wCoord u k = 1) ∧
      (∀ k, wCoord u k = 0 ∨
        Fin.append (Real.OMinimalStructure.splitLeft (zCoord u)) (vCoord u k) ∈
          {z : Fin (d₁ + d₂) → ℝ |
            e₂.symm (fun j ↦ z (Fin.natAdd d₁ j)) ∈
              J (e₁.symm (fun i ↦ z (Fin.castAdd d₂ i)))}) ∧
      Real.OMinimalStructure.splitRight (zCoord u) = ∑ k, wCoord u k • vCoord u k} :=
    ((h1.inter h2).inter (h3.inter h4)).of_eq (by ext u; simp [and_assoc])
  refine hcore.exists_append.of_eq ?_
  ext z
  simp only [Set.mem_ofPred_eq]
  have himg : e₂.symm (Real.OMinimalStructure.splitRight z) ∈
      _root_.convexHull ℝ (J (e₁.symm (Real.OMinimalStructure.splitLeft z))) ↔
      Real.OMinimalStructure.splitRight z ∈
        _root_.convexHull ℝ (⇑e₂ '' J (e₁.symm (Real.OMinimalStructure.splitLeft z))) := by
    have hlin : _root_.convexHull ℝ (⇑e₂ '' J (e₁.symm (Real.OMinimalStructure.splitLeft z))) =
        ⇑e₂ '' _root_.convexHull ℝ (J (e₁.symm (Real.OMinimalStructure.splitLeft z))) :=
      (LinearMap.image_convexHull (e₂.toLinearEquiv : F →ₗ[ℝ] (Fin d₂ → ℝ)) _).symm
    rw [hlin]
    simp only [Set.mem_image]
    exact ⟨fun h ↦ ⟨_, h, e₂.apply_symm_apply _⟩,
      fun ⟨w, hw, hwy⟩ ↦ by simpa [← hwy] using hw⟩
  change _ ↔ e₂.symm (Real.OMinimalStructure.splitRight z) ∈
    _root_.convexHull ℝ (J (e₁.symm (Real.OMinimalStructure.splitLeft z)))
  rw [himg, mem_convexHull_fin_iff]
  constructor
  · rintro ⟨wv, hnn, hsum, hor, heq⟩
    refine ⟨Real.OMinimalStructure.splitLeft wv,
      fun k j ↦ Real.OMinimalStructure.splitRight wv (eqV (k, j)),
      by simpa [wCoord, zCoord] using hnn,
      by simpa [wCoord, zCoord] using hsum,
      fun k ↦ ?_, by simpa [zCoord, wCoord, vCoord] using heq⟩
    rcases hor k with h0 | hmem
    · exact Or.inl (by simpa [wCoord] using h0)
    · right
      simp only [zCoord, vCoord, Real.OMinimalStructure.splitLeft_append,
        Real.OMinimalStructure.splitRight_append, Fin.append_left, Fin.append_right] at hmem
      exact ⟨_, hmem, e₂.apply_symm_apply _⟩
  · rintro ⟨w, v, hnn, hsum, hor, heq⟩
    let vFlat : Fin ((r + 1) * d₂) → ℝ := fun idx ↦ v (eqV.symm idx).1 (eqV.symm idx).2
    refine ⟨Fin.append w vFlat, ?_, ?_, fun k ↦ ?_, ?_⟩
    · simpa [wCoord, zCoord] using hnn
    · simpa [wCoord, zCoord] using hsum
    · rcases hor k with h0 | ⟨y₀, hy₀, hy₀_eq⟩
      · left; simp [wCoord, h0]
      · right
        have hv_eq : vCoord (Fin.append z (Fin.append w vFlat)) k = v k := by
          ext j
          simp [vCoord, vFlat]
        simp only [zCoord, Real.OMinimalStructure.splitLeft_append, hv_eq,
          Fin.append_left, Fin.append_right]
        rwa [← hy₀_eq, e₂.symm_apply_apply]
    · have hv_eq : ∀ k, vCoord (Fin.append z (Fin.append w vFlat)) k = v k := fun k ↦ by
        ext j; simp [vCoord, vFlat]
      simpa [zCoord, wCoord, hv_eq] using heq

private lemma isDefinableMapIn_fderiv_apply_of_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Real.OMinimalStructure} {d₁ d₂ : ℕ}
    {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)} {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)}
    {C : E → F} (hC_cd : ContDiff ℝ 1 C) (hC_def : IsDefinableMapIn O e₁ e₂ C) (dx : E) :
    IsDefinableMapIn O e₁ e₂ (fun x ↦ fderiv ℝ C x dx) := by
  rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff] at hC_def ⊢
  have hU := Real.OMinimalStructure.IsDefinable.univ O d₁
  refine ⟨hU, fun j ↦ ?_⟩
  let C_pi : (Fin d₁ → ℝ) → ℝ := fun u ↦ e₂ (C (e₁.symm u)) j
  have hCj_cd : ContDiff ℝ 1 C_pi :=
    ((ContinuousLinearMap.proj (R := ℝ) j : (Fin d₂ → ℝ) →L[ℝ] ℝ).contDiff.comp
      (e₂.contDiff.comp (hC_cd.comp e₁.symm.contDiff)))
  have hpd_eq : ∀ (i : Fin d₁) (u : Fin d₁ → ℝ),
      HasDerivAt (fun t : ℝ ↦ C_pi (Function.update u i t))
        (fderiv ℝ C_pi u (Pi.single i 1)) (u i) := by
    intro i u
    have hupd_eq : (fun t : ℝ ↦ Function.update u i t) =
        fun t : ℝ ↦ Function.update u i 0 + t • Pi.single i (1 : ℝ) := by
      ext t k
      by_cases hik : k = i
      · subst hik; simp [Function.update_self, Pi.single_eq_same]
      · simp [Function.update_of_ne hik, Pi.single_eq_of_ne hik]
    have hupd : HasDerivAt (fun t : ℝ ↦ Function.update u i t) (Pi.single i 1) (u i) := by
      rw [hupd_eq]
      simpa using ((hasDerivAt_id (u i)).smul_const (Pi.single i (1 : ℝ))).const_add
        (Function.update u i 0)
    have hfu : HasFDerivAt C_pi (fderiv ℝ C_pi u) (Function.update u i (u i)) := by
      simpa [Function.update_eq_self] using (hCj_cd.differentiable one_ne_zero u).hasFDerivAt
    exact hfu.comp_hasDerivAt (u i) hupd
  have hpd_def : ∀ i : Fin d₁,
      O.IsDefinableFun Set.univ (fun u ↦ fderiv ℝ C_pi u (Pi.single i 1)) := by
    intro i
    have hp := Real.OMinimalStructure.IsDefinableFun.partialDeriv isOpen_univ (hC_def.2 j) i
    have hdom : {u : Fin d₁ → ℝ | u ∈ Set.univ ∧
        DifferentiableAt ℝ (fun t : ℝ ↦ C_pi (Function.update u i t)) (u i)} = Set.univ := by
      ext u; simp [(hpd_eq i u).differentiableAt]
    have hp_univ : O.IsDefinableFun Set.univ (Real.OMinimalStructure.partialDeriv i C_pi) :=
      hp.mono hU (hdom.symm ▸ Subset.rfl)
    exact hp_univ.congr fun u _ ↦ (hpd_eq i u).deriv
  have hsum : O.IsDefinableFun Set.univ
      (fun u : Fin d₁ → ℝ ↦ ∑ i : Fin d₁, e₁ dx i * fderiv ℝ C_pi u (Pi.single i 1)) :=
    isDefinableFun_finset_sum hU Finset.univ fun i _ ↦
      (Real.OMinimalStructure.IsDefinableFun.const hU (e₁ dx i)).mul (hpd_def i)
  refine hsum.congr fun u _ ↦ ?_
  have hchain : fderiv ℝ C_pi u =
      ((ContinuousLinearMap.proj j).comp e₂.toContinuousLinearMap).comp
        ((fderiv ℝ C (e₁.symm u)).comp e₁.symm.toContinuousLinearMap) := by
    have h1 : HasFDerivAt (fun v : Fin d₁ → ℝ ↦ e₂ (C (e₁.symm v)))
        (e₂.toContinuousLinearMap.comp
          ((fderiv ℝ C (e₁.symm u)).comp e₁.symm.toContinuousLinearMap)) u :=
      e₂.hasFDerivAt.comp u
        (((hC_cd.differentiable one_ne_zero (e₁.symm u)).hasFDerivAt).comp u e₁.symm.hasFDerivAt)
    exact ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp u h1).fderiv
  have hdx_sum : e₁ dx = ∑ i : Fin d₁, e₁ dx i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have happ := congrArg (fun L : (Fin d₁ → ℝ) →L[ℝ] ℝ ↦ L (e₁ dx)) hchain
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.proj_apply] at happ
  rw [e₁.symm_apply_apply] at happ
  rw [← happ]
  conv_rhs => rw [hdx_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Definability of the Fréchet derivative adjoint `(fderiv ℝ C (g₁ p)).adjoint (g₂ p)` for a
`C¹` definable map `C : E → F` between complete real Hilbert spaces. -/
theorem IsDefinableMapIn.fderiv_of_contDiff {P E F : Type*}
    [TopologicalSpace P] [AddCommMonoid P] [Module ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O : Real.OMinimalStructure} {dP d₁ d₂ : ℕ}
    {eP : P ≃L[ℝ] (Fin dP → ℝ)} {e₁ : E ≃L[ℝ] (Fin d₁ → ℝ)} {e₂ : F ≃L[ℝ] (Fin d₂ → ℝ)}
    {C : E → F} {g₁ : P → E} {g₂ : P → F}
    (hC_def : IsDefinableMapIn O e₁ e₂ C) (hC_cd : ContDiff ℝ 1 C)
    (hg₁ : IsDefinableMapIn O eP e₁ g₁) (hg₂ : IsDefinableMapIn O eP e₂ g₂) :
    IsDefinableMapIn O eP e₁ (fun p ↦ (fderiv ℝ C (g₁ p)).adjoint (g₂ p)) := by
  rw [isDefinableMapIn_iff, isDefinableMap_iff_graph]
  have hU := Real.OMinimalStructure.IsDefinable.univ O (dP + d₁)
  have hcoord : ∀ i : Fin d₁, O.IsDefinable {z : Fin (dP + d₁) → ℝ |
      ⟪e₁.symm (Real.OMinimalStructure.splitRight z), e₁.symm (Pi.single i 1)⟫_ℝ =
        ⟪g₂ (eP.symm (Real.OMinimalStructure.splitLeft z)),
          fderiv ℝ C (g₁ (eP.symm (Real.OMinimalStructure.splitLeft z)))
            (e₁.symm (Pi.single i 1))⟫_ℝ} := by
    intro i
    let idZ : (Fin (dP + d₁) → ℝ) ≃L[ℝ] (Fin (dP + d₁) → ℝ) := ContinuousLinearEquiv.refl ℝ _
    have h_v : IsDefinableMapIn O idZ e₁
        (fun z ↦ e₁.symm (Real.OMinimalStructure.splitRight z)) := by
      rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
      refine ⟨hU, fun k ↦ (Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.natAdd dP k)).congr
        fun z _ ↦ ?_⟩
      simp [idZ, splitRight_eq]
    have h_bi : IsDefinableMapIn O idZ e₁ (fun _ ↦ e₁.symm (Pi.single i 1)) := by
      rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
      exact ⟨hU, fun k ↦ Real.OMinimalStructure.IsDefinableFun.const hU _⟩
    have h_p : IsDefinableMapIn O idZ eP
        (fun z ↦ eP.symm (Real.OMinimalStructure.splitLeft z)) := by
      rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
      refine ⟨hU, fun k ↦ (Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd d₁ k)).congr
        fun z _ ↦ ?_⟩
      simp [idZ, splitLeft_eq]
    have hlhs : O.IsDefinableFun Set.univ
        (fun z : Fin (dP + d₁) → ℝ ↦
          ⟪e₁.symm (Real.OMinimalStructure.splitRight z), e₁.symm (Pi.single i 1)⟫_ℝ) := by
      simpa [isDefinableFunIn_iff, idZ] using h_v.inner h_bi
    have hfd_i := (isDefinableMapIn_fderiv_apply_of_contDiff hC_cd hC_def
      (e₁.symm (Pi.single i 1))).comp (hg₁.comp h_p)
    have hrhs : O.IsDefinableFun Set.univ
        (fun z : Fin (dP + d₁) → ℝ ↦
          ⟪g₂ (eP.symm (Real.OMinimalStructure.splitLeft z)),
            fderiv ℝ C (g₁ (eP.symm (Real.OMinimalStructure.splitLeft z)))
              (e₁.symm (Pi.single i 1))⟫_ℝ) := by
      simpa [isDefinableFunIn_iff, idZ] using (hg₂.comp h_p).inner hfd_i
    exact (Real.OMinimalStructure.IsDefinable.eq_fun hlhs hrhs).of_eq (by ext z; simp)
  refine (Real.OMinimalStructure.IsDefinable.iInter_fin hcoord).of_eq ?_
  ext z
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hall
    apply e₁.symm.injective
    rw [e₁.symm_apply_apply]
    apply ext_inner_right ℝ
    intro u
    have hu : u = ∑ i : Fin d₁, e₁ u i • e₁.symm (Pi.single i 1) := by
      apply e₁.injective
      have h1 : e₁ u = ∑ i : Fin d₁, e₁ u i • Pi.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h1]
      simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    rw [ContinuousLinearMap.adjoint_inner_left, hu, inner_sum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_right, real_inner_smul_right, hall i]
  · intro heq i
    rw [heq, e₁.symm_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Definability of the Euclidean gradient `x ↦ gradient f x` for a `C¹` definable scalar
function `f : E → ℝ` on a complete real Hilbert space. -/
theorem isDefinableMapIn_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {O : Real.OMinimalStructure} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) {f : E → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_def : IsDefinableFunIn O e f) :
    IsDefinableMapIn O e e (gradient f) := by
  let f_vec : E → EuclideanSpace ℝ (Fin 1) := fun x ↦ (euclToFin 1).symm ![f x]
  have hf_vec_cd : ContDiff ℝ 1 f_vec :=
    (euclToFin 1).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ by fin_cases i; exact hf_cd)
  have hf_vec_def : IsDefinableMapIn O e (euclToFin 1) f_vec := by
    rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
    refine ⟨Real.OMinimalStructure.IsDefinable.univ O d, fun i ↦ ?_⟩
    fin_cases i
    simpa [f_vec, isDefinableFunIn_iff] using hf_def
  have hadj := hf_vec_def.fderiv_of_contDiff hf_vec_cd
    (isDefinableMapIn_continuousLinearMap O e e (ContinuousLinearMap.id ℝ E))
    (g₂ := fun _ ↦ (euclToFin 1).symm ![1])
    (by
      rw [isDefinableMapIn_iff, Real.OMinimalStructure.isDefinableMap_iff]
      exact ⟨Real.OMinimalStructure.IsDefinable.univ O d,
        fun _ ↦ Real.OMinimalStructure.IsDefinableFun.const
          (Real.OMinimalStructure.IsDefinable.univ O d) _⟩)
  have heq : (fun p : E ↦ (fderiv ℝ f_vec ((ContinuousLinearMap.id ℝ E) p)).adjoint
      ((euclToFin 1).symm ![1])) = gradient f := by
    ext x : 1
    apply ext_inner_right ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_left, inner_gradient_left]
    have hfd : fderiv ℝ f_vec x =
        ((euclToFin 1).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦ fderiv ℝ f x)) := by
      have h1 : HasFDerivAt (fun y : E ↦ ![f y])
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦ fderiv ℝ f x) x :=
        hasFDerivAt_pi.mpr fun i ↦ by
          fin_cases i; exact (hf_cd.differentiable one_ne_zero x).hasFDerivAt
      exact ((euclToFin 1).symm.hasFDerivAt.comp x h1).fderiv
    rw [ContinuousLinearMap.id_apply, hfd]
    simp [PiLp.inner_apply]
  rwa [heq] at hadj

/-- Definable Castaing representation theorem (Lemma A.4, `paper.tex:1096–1100`,
`[Pauwels 2023, Lemma 8]`): every nonempty compact-valued definable set-valued map `J : E → Set F`
admits a sequence of definable selections `V : ℕ → E → F` whose pointwise range is dense in
`J x` for every `x : E`. -/
theorem exists_definable_castaing {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {O : Real.OMinimalStructure} {s r : ℕ}
    (e₁ : E ≃L[ℝ] (Fin s → ℝ)) (e₂ : F ≃L[ℝ] (Fin r → ℝ)) {J : E → Set F}
    (hJ_def : IsDefinableSetValuedIn O e₁ e₂ J) (hJ_cpt : ∀ x : E, IsCompact (J x))
    (hJ_ne : ∀ x : E, (J x).Nonempty) :
    ∃ V : ℕ → E → F, (∀ ℓ : ℕ, IsDefinableMapIn O e₁ e₂ (V ℓ)) ∧
      (∀ (ℓ : ℕ) (x : E), V ℓ x ∈ J x) ∧
      ∀ x : E, J x = _root_.closure (Set.range fun ℓ : ℕ ↦ V ℓ x) := by
  rw [isDefinableSetValuedIn_iff] at hJ_def
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat ((Fin r → ℚ) × ℕ)
  have hsel : ∀ ℓ : ℕ, ∃ s_ℓ : (Fin s → ℝ) → (Fin r → ℝ),
      O.IsDefinableMap Set.univ s_ℓ ∧
      ∀ u : Fin s → ℝ,
        e₂.symm (s_ℓ u) ∈ J (e₁.symm u) ∧
        ((∃ y : Fin r → ℝ, e₂.symm y ∈ J (e₁.symm u) ∧
            ∀ j : Fin r, |y j - ((enum ℓ).1 j : ℝ)| ≤ 1 / (((enum ℓ).2 : ℝ) + 1)) →
          ∀ j : Fin r, |s_ℓ u j - ((enum ℓ).1 j : ℝ)| ≤ 1 / (((enum ℓ).2 : ℝ) + 1)) := by
    intro ℓ
    let c : Fin r → ℝ := fun j ↦ ((enum ℓ).1 j : ℝ)
    let rad : ℝ := 1 / (((enum ℓ).2 : ℝ) + 1)
    have hbox : O.IsDefinable {z : Fin (s + r) → ℝ |
        ∀ j : Fin r, |Real.OMinimalStructure.splitRight z j - c j| ≤ rad} := by
      have hU := Real.OMinimalStructure.IsDefinable.univ O (s + r)
      refine (Real.OMinimalStructure.IsDefinable.iInter_fin (k := r) fun j ↦
        Real.OMinimalStructure.IsDefinable.le_fun
          (((Real.OMinimalStructure.IsDefinableFun.proj hU (Fin.natAdd s j)).sub
            (Real.OMinimalStructure.IsDefinableFun.const hU (c j))).abs)
          (Real.OMinimalStructure.IsDefinableFun.const hU rad)).of_eq ?_
      ext z; simp [splitRight_eq]
    have hex_base : O.IsDefinable {u : Fin s → ℝ |
        ∃ y : Fin r → ℝ, Fin.append u y ∈
          ({z : Fin (s + r) → ℝ |
              e₂.symm (fun j ↦ z (Fin.natAdd s j)) ∈ J (e₁.symm (fun i ↦ z (Fin.castAdd r i)))} ∩
            {z : Fin (s + r) → ℝ |
              ∀ j : Fin r, |Real.OMinimalStructure.splitRight z j - c j| ≤ rad})} :=
      (hJ_def.inter hbox).exists_append
    have hrel : O.IsDefinable {z : Fin (s + r) → ℝ |
        e₂.symm (Real.OMinimalStructure.splitRight z) ∈
          J (e₁.symm (Real.OMinimalStructure.splitLeft z)) ∧
        (Real.OMinimalStructure.splitLeft z ∈ {u : Fin s → ℝ |
          ∃ y : Fin r → ℝ, Fin.append u y ∈
            ({z' : Fin (s + r) → ℝ |
                e₂.symm (fun j ↦ z' (Fin.natAdd s j)) ∈
                  J (e₁.symm (fun i ↦ z' (Fin.castAdd r i)))} ∩
              {z' : Fin (s + r) → ℝ |
                ∀ j : Fin r, |Real.OMinimalStructure.splitRight z' j - c j| ≤ rad})} →
          ∀ j : Fin r, |Real.OMinimalStructure.splitRight z j - c j| ≤ rad)} := by
      refine (hJ_def.inter (hex_base.compl.preimage_splitLeft.union hbox)).of_eq ?_
      ext z
      have hL : Real.OMinimalStructure.splitLeft z = fun i ↦ z (Fin.castAdd r i) := rfl
      have hR : Real.OMinimalStructure.splitRight z = fun j ↦ z (Fin.natAdd s j) := rfl
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, hL, hR]
      exact and_congr_right fun _ ↦ imp_iff_not_or.symm
    obtain ⟨s_ℓ, hs_map, hs_spec⟩ := Real.OMinimalStructure.exists_definableMap_skolem hrel
    refine ⟨s_ℓ, hs_map, fun u ↦ ?_⟩
    have hne_u : ∃ y : Fin r → ℝ,
        e₂.symm y ∈ J (e₁.symm u) ∧
        ((∃ y' : Fin r → ℝ, e₂.symm y' ∈ J (e₁.symm u) ∧ ∀ j, |y' j - c j| ≤ rad) →
          ∀ j, |y j - c j| ≤ rad) := by
      by_cases hex : ∃ y' : Fin r → ℝ, e₂.symm y' ∈ J (e₁.symm u) ∧ ∀ j, |y' j - c j| ≤ rad
      · obtain ⟨y', hy'1, hy'2⟩ := hex
        exact ⟨y', hy'1, fun _ ↦ hy'2⟩
      · obtain ⟨w, hw⟩ := hJ_ne (e₁.symm u)
        exact ⟨e₂ w, by simpa using hw, fun h ↦ absurd h hex⟩
    obtain ⟨y₀, hy₀1, hy₀2⟩ := hne_u
    have happ := hs_spec u ⟨y₀, by
      simp only [Set.mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
        Real.OMinimalStructure.splitRight_append]
      refine ⟨by simpa [Fin.append_left, Fin.append_right] using hy₀1, fun hex' ↦ ?_⟩
      apply hy₀2
      obtain ⟨y', hy'1, hy'2⟩ := hex'
      exact ⟨y', by simpa [Fin.append_left, Fin.append_right] using hy'1,
        fun j ↦ by simpa [Real.OMinimalStructure.splitRight_append] using hy'2 j⟩⟩
    simp only [Set.mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
      Real.OMinimalStructure.splitRight_append] at happ
    refine ⟨happ.1, fun ⟨y', hy'1, hy'2⟩ ↦ happ.2 ⟨y', ?_, ?_⟩⟩
    · simpa [Fin.append_left, Fin.append_right] using hy'1
    · intro j; simpa [c, rad, Real.OMinimalStructure.splitRight_append] using hy'2 j
  choose sSeq hs_map hs_prop using hsel
  refine ⟨fun ℓ x ↦ e₂.symm (sSeq ℓ (e₁ x)), fun ℓ ↦ ?_, fun ℓ x ↦ ?_, fun x ↦ ?_⟩
  · rw [isDefinableMapIn_iff]
    exact ⟨(hs_map ℓ).1, fun j ↦ ((hs_map ℓ).2 j).congr fun u _ ↦ by simp⟩
  · simpa using (hs_prop ℓ (e₁ x)).1
  · apply e₂.toHomeomorph.injective.image_injective
    have himg_cl :
        (⇑e₂.toHomeomorph '' _root_.closure (Set.range fun ℓ : ℕ ↦ e₂.symm (sSeq ℓ (e₁ x)))) =
        _root_.closure (⇑e₂.toHomeomorph ''
          (Set.range fun ℓ : ℕ ↦ e₂.symm (sSeq ℓ (e₁ x)))) :=
      e₂.toHomeomorph.image_closure _
    rw [himg_cl]
    have hK_closed : IsClosed (⇑e₂.toHomeomorph '' J x) :=
      ((hJ_cpt x).image e₂.toHomeomorph.continuous).isClosed
    apply Subset.antisymm
    · intro w₀ hw₀
      rcases hw₀ with ⟨y₀, hy₀, rfl⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
      have hrat : ∀ j : Fin r, ∃ q : ℚ, |e₂ y₀ j - (q : ℝ)| ≤ 1 / ((k : ℝ) + 1) := by
        intro j
        obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt (e₂ y₀ j)
          (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
        exact ⟨q, by simpa [Real.dist_eq, abs_sub_comm] using hq.le⟩
      choose q hq using hrat
      obtain ⟨ℓ, hℓ⟩ := henum_surj (q, k)
      have hhit : ∀ j : Fin r,
          |sSeq ℓ (e₁ x) j - ((enum ℓ).1 j : ℝ)| ≤ 1 / (((enum ℓ).2 : ℝ) + 1) := by
        refine (hs_prop ℓ (e₁ x)).2 ⟨e₂ y₀, by simpa using hy₀, fun j ↦ ?_⟩
        simpa [hℓ] using hq j
      refine ⟨sSeq ℓ (e₁ x), ⟨e₂.symm (sSeq ℓ (e₁ x)), ⟨ℓ, rfl⟩, e₂.apply_symm_apply _⟩, ?_⟩
      have hdist_le : dist (e₂ y₀) (sSeq ℓ (e₁ x)) ≤ 2 * (1 / ((k : ℝ) + 1)) := by
        rw [dist_pi_le_iff (by positivity)]
        intro j
        have hj1 := hq j
        have hj2 : |sSeq ℓ (e₁ x) j - (q j : ℝ)| ≤ 1 / ((k : ℝ) + 1) := by simpa [hℓ] using hhit j
        rw [Real.dist_eq]
        calc |e₂ y₀ j - sSeq ℓ (e₁ x) j|
            ≤ |e₂ y₀ j - (q j : ℝ)| + |(q j : ℝ) - sSeq ℓ (e₁ x) j| := abs_sub_le _ _ _
          _ = |e₂ y₀ j - (q j : ℝ)| + |sSeq ℓ (e₁ x) j - (q j : ℝ)| := by
              rw [abs_sub_comm (q j : ℝ)]
          _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add hj1 hj2
          _ = 2 * (1 / ((k : ℝ) + 1)) := by ring
      exact hdist_le.trans_lt (by linarith)
    · refine closure_minimal ?_ hK_closed
      rintro _ ⟨_, ⟨ℓ, rfl⟩, rfl⟩
      exact ⟨e₂.symm (sSeq ℓ (e₁ x)), by simpa using (hs_prop ℓ (e₁ x)).1, rfl⟩


end DefinableToolkit

end Papers.arxiv_2603_26503
