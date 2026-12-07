module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Reza Haj Saeedi Sadegh, Jody Trout,
   "Fredholm Δ-Filtrations of Fredholm Groups", arXiv:2608.15823,
   https://arxiv.org/abs/2608.15823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.FlagFiltration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Topology
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Trivialization
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Complement
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Coordinates
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Transition

/-!
# Fredholm Maps, Transversality, and Fredholm Δ-Filtrations of Fredholm Groups

This module formalizes Definition 5 of `arXiv:2608.15823` and constructs
the smooth submanifold, normal-bundle, density, and transversality geometry of the finite
general linear filtration `GL(1) ⊂ GL(2) ⊂ ⋯ ⊂ GL_P(E)` associated with an `ℕ`-flag on a real
Banach space `E`.

1. **Fredholm maps, transversality, and trivial normal bundles**:
   `IsFredholmMap`, `IsFredholmMapOfIndex`, `IsTransverseToSubspace`, `IsTransverseToDeltaFlag`,
   `HasTrivialNormalBundleWith`, and `HasTrivialNormalBundle` using Mathlib's `IsFredholm`,
   `mvfderiv`, `Manifold.IsSmoothEmbedding`, `TauCeti.SmoothEmbedding`, and `TauCeti`'s intrinsic
   normal bundle `NormalSpace` / `Trivialization` (requiring `C^∞`-smooth transitions with all
   complementary normal charts).
2. **Fredholm `Δ`-filtrations**:
   `FredholmDeltaFiltrationWith` and `FredholmDeltaFiltration`, capturing conditions (a)–(f) of
   Definition 5.
3. **Finite-dimensional general linear submanifolds `GL(n)`**:
   Explicit global open-embedding charts `glChartMap F P n : GL(n) → EuclideanSpace ℝ (Fin (n^2))`,
   smooth submanifold structures `glChartedSpace`, smooth embeddings `GL(n) ↪ GL(n+1)` and
   `GL(n) ↪ GL_P(E)`, global `C^∞`-smooth linear normal-bundle trivializations via
   `TauCeti.SmoothEmbedding.normalSpaceTrivializationOfComplement`, density when `M(∞)` is dense
   in `P.Carrier`, strict filtration inclusions `GL(n) < GL(n+1)`, and Fredholmness (index `0`)
   plus flag transversality of `toOffset : GL_P(E) → P.Carrier`.

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open Bundle Filter Set Topology
open scoped ContinuousMap Manifold ContDiff

namespace Papers.arxiv_2608_15823

/-! ### Section 1: Fredholm Maps, Transversality, and Trivial Normal Bundles -/

section FredholmMaps

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]

/-- A smooth map `f : M → N` between smooth manifolds is a **Fredholm map** if its differential
`mfderiv I J f x` is a Fredholm operator at every point `x : M`. -/
def IsFredholmMap (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F G)
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N] (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ ∀ x : M, (mfderiv I J f x).IsFredholm

/-- Unfolding characterization of `IsFredholmMap`. -/
theorem isFredholmMap_iff (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F G)
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N] (f : M → N) :
    IsFredholmMap I J f ↔ ContMDiff I J ∞ f ∧ ∀ x : M, (mfderiv I J f x).IsFredholm :=
  Iff.rfl

/-- A smooth map `f : M → N` is a **Fredholm map of index `m`** if it is a Fredholm map whose
differential has constant Fredholm index `m : ℤ` at every point `x : M`. -/
def IsFredholmMapOfIndex (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F G)
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N] (f : M → N) (m : ℤ) : Prop :=
  IsFredholmMap I J f ∧ ∀ x : M, (mfderiv I J f x).index = m

/-- Unfolding characterization of `IsFredholmMapOfIndex`. -/
theorem isFredholmMapOfIndex_iff (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F G)
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N] (f : M → N) (m : ℤ) :
    IsFredholmMapOfIndex I J f m ↔
      ContMDiff I J ∞ f ∧
      (∀ x : M, (mfderiv I J f x).IsFredholm) ∧
      (∀ x : M, (mfderiv I J f x).index = m) :=
  ⟨fun ⟨⟨hc, hf⟩, hi⟩ ↦ ⟨hc, hf, hi⟩, fun ⟨hc, hf, hi⟩ ↦ ⟨⟨hc, hf⟩, hi⟩⟩

/-- Any smooth map whose differential is invertible at every point is a Fredholm map of index
`0`. -/
theorem isFredholmMapOfIndex_zero_of_isInvertible_mfderiv
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F G)
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace G N] {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinv : ∀ x : M, (mfderiv I J f x).IsInvertible) :
    IsFredholmMapOfIndex I J f 0 := by
  refine ⟨⟨hf, fun x ↦ (hinv x).isFredholm⟩, fun x ↦ ?_⟩
  obtain ⟨e, he⟩ := hinv x
  rw [← he]
  exact ContinuousLinearEquiv.index_eq_zero e

end FredholmMaps

section Transversality

variable {E H E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A smooth map `f : M → E'` into a Banach space is **transverse to a subspace `W ≤ E'`** if at
every `x : M` with `f x ∈ W`, the sum of `range (Df(x))` and `W` spans `E'` and the preimage
`(Df(x))⁻¹(W)` is topologically complemented in `T_x M`. -/
def IsTransverseToSubspace (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → E') (W : Submodule ℝ E') : Prop :=
  ContMDiff I 𝓘(ℝ, E') ∞ f ∧
  ∀ x : M, f x ∈ W →
    (mvfderiv I f x).toLinearMap.range ⊔ W = ⊤ ∧
    (W.comap (mvfderiv I f x).toLinearMap).ClosedComplemented

/-- Unfolding characterization of `IsTransverseToSubspace`. -/
theorem isTransverseToSubspace_iff (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → E') (W : Submodule ℝ E') :
    IsTransverseToSubspace I f W ↔
      ContMDiff I 𝓘(ℝ, E') ∞ f ∧
      ∀ x : M, f x ∈ W →
        (mvfderiv I f x).toLinearMap.range ⊔ W = ⊤ ∧
        (W.comap (mvfderiv I f x).toLinearMap).ClosedComplemented :=
  Iff.rfl

/-- A smooth map `f : M → E'` is **transverse to a `Δ`-flag `G`** if it is transverse to every
step subspace `G.subspace n`. -/
def IsTransverseToDeltaFlag (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Δ : ℕ+ → ℕ}
    (f : M → E') (G : ContinuousLinearMap.DeltaFlag ℝ E' Δ) : Prop :=
  ContMDiff I 𝓘(ℝ, E') ∞ f ∧ ∀ n : ℕ+, IsTransverseToSubspace I f (G.subspace n)

/-- Unfolding characterization of `IsTransverseToDeltaFlag`. -/
theorem isTransverseToDeltaFlag_iff (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Δ : ℕ+ → ℕ}
    (f : M → E') (G : ContinuousLinearMap.DeltaFlag ℝ E' Δ) :
    IsTransverseToDeltaFlag I f G ↔
      ContMDiff I 𝓘(ℝ, E') ∞ f ∧ ∀ n : ℕ+, IsTransverseToSubspace I f (G.subspace n) :=
  Iff.rfl

/-- Any smooth map `f : M → E'` whose differential is invertible everywhere is transverse to every
`Δ`-flag `G` on `E'`. -/
theorem isTransverseToDeltaFlag_of_isInvertible_mfderiv (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Δ : ℕ+ → ℕ}
    {f : M → E'} (hf : ContMDiff I 𝓘(ℝ, E') ∞ f)
    (hinv : ∀ x : M, (mfderiv I 𝓘(ℝ, E') f x).IsInvertible)
    (G : ContinuousLinearMap.DeltaFlag ℝ E' Δ) :
    IsTransverseToDeltaFlag I f G := by
  refine ⟨hf, fun n ↦ ⟨hf, fun x _ ↦ ?_⟩⟩
  obtain ⟨e, he⟩ := hinv x
  let d : TangentSpace I x ≃L[ℝ] E' := e.trans (NormedSpace.fromTangentSpace (f x))
  have hd : (d : TangentSpace I x →L[ℝ] E') = mvfderiv I f x := by
    ext v
    change NormedSpace.fromTangentSpace (f x) (e v) =
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, E') f x v)
    exact congrArg (NormedSpace.fromTangentSpace (f x))
      (congrArg (fun T : _ →L[ℝ] _ ↦ T v) he)
  have hrange : (mvfderiv I f x).toLinearMap.range = ⊤ := by
    rw [← hd]
    exact LinearMap.range_eq_top.mpr d.surjective
  have hcompl : (G.subspace n).ClosedComplemented := (G.isTopCompl n).closedComplemented
  obtain ⟨p, hp⟩ := hcompl
  have hcomap_compl : ((G.subspace n).comap (mvfderiv I f x).toLinearMap).ClosedComplemented := by
    let q : Submodule ℝ (TangentSpace I x) := (G.subspace n).comap (mvfderiv I f x).toLinearMap
    let hq : TangentSpace I x →L[ℝ] q :=
      { toLinearMap :=
          { toFun := fun v ↦
              ⟨d.symm ((p (d v) : G.subspace n) : E'), by
                change mvfderiv I f x (d.symm ((p (d v) : G.subspace n) : E')) ∈ G.subspace n
                rw [← hd]
                change d (d.symm ((p (d v) : G.subspace n) : E')) ∈ G.subspace n
                rw [d.apply_symm_apply]
                exact (p (d v)).2⟩
            map_add' := fun u v ↦ Subtype.ext (by simp)
            map_smul' := fun c v ↦ Subtype.ext (by simp) }
        cont := by fun_prop }
    refine ⟨hq, fun ⟨v, hv⟩ ↦ Subtype.ext ?_⟩
    have hvG : d v ∈ G.subspace n := by
      have : mvfderiv I f x v ∈ G.subspace n := hv
      rwa [← hd] at this
    change d.symm ((p (d v) : G.subspace n) : E') = v
    rw [hp ⟨d v, hvG⟩]
    exact d.symm_apply_apply v
  exact ⟨by rw [hrange, top_sup_eq], hcomap_compl⟩

end Transversality

section TrivialNormalBundle

universe u

/-- A smooth embedding `ι : M → N` has a **smoothly trivial normal bundle with fiber model `P`**
if its intrinsic normal bundle `TotalSpace P (fun x ↦ ι.NormalSpace x ...)` admits a global
fiberwise-linear vector bundle trivialization over `Set.univ` whose transition operators with
every local complementary normal chart are `C^∞` in both directions. -/
def HasTrivialNormalBundleWith
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} {F : Type*} {H G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (P : Type*) [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    (ι : TauCeti.SmoothEmbedding I J ∞ M N) : Prop :=
  let hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  let _ := ι.instTopologicalSpaceNormalBundle (K := P) hinf
  ∃ (e : Trivialization P (π P (fun x ↦ ι.NormalSpace x hinf))) (he : e.IsLinear 𝕜),
    let _ := he
    e.baseSet = Set.univ ∧
    ∀ (x₀ : M) (U : Set M) (hUopen : IsOpen U)
      (hU : U ⊆ (chartAt H x₀).source ∩ ι ⁻¹' (chartAt G (ι x₀)).source)
      (B : P →L[𝕜] F)
      (hB : ∀ x ∈ U, ((inTangentCoordinates I J _root_.id (ι : M → N)
        (mfderiv I J (ι : M → N)) x₀ x).coprod B).IsInvertible)
      (hcoord : Continuous (fun p : U × F ↦
        (inTangentCoordinates I J _root_.id (ι : M → N)
          (mfderiv I J (ι : M → N)) x₀ p.1).quotientRangeCoordinate B p.2)),
      let e' := ι.normalSpaceTrivializationOfComplement hinf x₀ U hUopen hU B hB hcoord
      ContMDiffOn I 𝓘(𝕜, P →L[𝕜] P) ∞
        (fun x ↦ (e.coordChangeL 𝕜 e' x : P →L[𝕜] P)) U ∧
      ContMDiffOn I 𝓘(𝕜, P →L[𝕜] P) ∞
        (fun x ↦ (e'.coordChangeL 𝕜 e x : P →L[𝕜] P)) U

/-- Unfolding characterization of `HasTrivialNormalBundleWith`. -/
theorem hasTrivialNormalBundleWith_iff
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} {F : Type*} {H G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (P : Type*) [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    (ι : TauCeti.SmoothEmbedding I J ∞ M N) :
    HasTrivialNormalBundleWith P ι ↔
      let hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
      let _ := ι.instTopologicalSpaceNormalBundle (K := P) hinf
      ∃ (e : Trivialization P (π P (fun x ↦ ι.NormalSpace x hinf))) (he : e.IsLinear 𝕜),
        let _ := he
        e.baseSet = Set.univ ∧
        ∀ (x₀ : M) (U : Set M) (hUopen : IsOpen U)
          (hU : U ⊆ (chartAt H x₀).source ∩ ι ⁻¹' (chartAt G (ι x₀)).source)
          (B : P →L[𝕜] F)
          (hB : ∀ x ∈ U, ((inTangentCoordinates I J _root_.id (ι : M → N)
            (mfderiv I J (ι : M → N)) x₀ x).coprod B).IsInvertible)
          (hcoord : Continuous (fun p : U × F ↦
            (inTangentCoordinates I J _root_.id (ι : M → N)
              (mfderiv I J (ι : M → N)) x₀ p.1).quotientRangeCoordinate B p.2)),
          let e' := ι.normalSpaceTrivializationOfComplement hinf x₀ U hUopen hU B hB hcoord
          ContMDiffOn I 𝓘(𝕜, P →L[𝕜] P) ∞
            (fun x ↦ (e.coordChangeL 𝕜 e' x : P →L[𝕜] P)) U ∧
          ContMDiffOn I 𝓘(𝕜, P →L[𝕜] P) ∞
            (fun x ↦ (e'.coordChangeL 𝕜 e x : P →L[𝕜] P)) U :=
  Iff.rfl

/-- A smooth embedding `ι : M → N` has a **trivial normal bundle** if there exists a normed fiber
model `P` (in the universe of the ambient model space) for which `ι` admits a global smooth linear
normal bundle trivialization. -/
def HasTrivialNormalBundle
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} {F : Type u} {H G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (ι : TauCeti.SmoothEmbedding I J ∞ M N) : Prop :=
  ∃ (P : Type u) (_ : NormedAddCommGroup P) (_ : NormedSpace 𝕜 P),
    HasTrivialNormalBundleWith P ι

/-- Unfolding characterization of `HasTrivialNormalBundle`. -/
theorem hasTrivialNormalBundle_iff
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} {F : Type u} {H G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    (ι : TauCeti.SmoothEmbedding I J ∞ M N) :
    HasTrivialNormalBundle ι ↔
      ∃ (P : Type u) (_ : NormedAddCommGroup P) (_ : NormedSpace 𝕜 P),
        HasTrivialNormalBundleWith P ι :=
  Iff.rfl

/-- Introduce `HasTrivialNormalBundle` from an explicit trivializing fiber model `P`. -/
theorem hasTrivialNormalBundle_of_with
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} {F : Type u} {H G : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    {P : Type u} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    {ι : TauCeti.SmoothEmbedding I J ∞ M N}
    (h : HasTrivialNormalBundleWith P ι) :
    HasTrivialNormalBundle ι :=
  ⟨P, inferInstance, inferInstance, h⟩

end TrivialNormalBundle

/-! ### Section 2: Fredholm Δ-Filtrations (Definition 5) -/

section FredholmDeltaFiltration

universe u

/-- **Definition 5**: A sequence `sub : ℕ+ → Set M` equipped with
`Δ n`-dimensional smooth submanifold charts
`cs : ∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (Δ n))) (sub n)` is a **Fredholm `Δ`-filtration**
of the smooth Banach manifold `M` if:
- (a) `Δ` is strictly increasing and each `sub n` is a smooth manifold of dimension `Δ n`;
- (b) `sub n ⊆ sub (n + 1)`;
- (c) the embeddings `sub n ↪ sub (n + 1)` and `sub n ↪ M` have trivial normal bundles;
- (d) `⋃ n, sub n` is dense in `M`;
- (e) under the inductive limit topology, `i_∞ : ⋃ n, sub n ↪ M` is a homotopy equivalence;
- (f) there exists a Fredholm map `f : M → E'` of index `0` to a Banach space `E'` transverse to a
  `Δ`-flag `G` of `E'` with `sub n = f ⁻¹' G_n` for all `n ≥ 1`. -/
structure FredholmDeltaFiltrationWith
    (EM : Type u) [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    (M : Type*) [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (Δ : ℕ+ → ℕ) (sub : ℕ+ → Set M)
    (cs : ∀ n : ℕ+, ChartedSpace (EuclideanSpace ℝ (Fin (Δ n))) (sub n)) : Prop where
  /-- Strictly increasing dimension sequence `Δ`. -/
  strictMono_dim : StrictMono Δ
  /-- Smooth manifold structure of dimension `Δ n` on each filtration step `M_n`. -/
  isManifold_step : ∀ n : ℕ+, let _ := cs n; IsManifold (𝓡 (Δ n)) ∞ (sub n)
  /-- Each inclusion `M_n ↪ M` is a smooth embedding. -/
  isSmoothEmbedding_ambient : ∀ n : ℕ+,
    let _ := cs n
    Manifold.IsSmoothEmbedding (𝓡 (Δ n)) 𝓘(ℝ, EM) ∞ (Subtype.val : sub n → M)
  /-- Increasing chain condition `M_n ⊆ M_{n+1}`. -/
  sub_mono : ∀ n : ℕ+, sub n ⊆ sub (n + 1)
  /-- Each step inclusion `M_n ↪ M_{n+1}` is a smooth embedding. -/
  isSmoothEmbedding_step : ∀ n : ℕ+,
    let _ := cs n
    let _ := cs (n + 1)
    Manifold.IsSmoothEmbedding (𝓡 (Δ n)) (𝓡 (Δ (n + 1))) ∞ (Set.inclusion (sub_mono n))
  /-- Each step embedding `M_n ↪ M_{n+1}` has trivial normal bundle. -/
  trivialNormal_step : ∀ n : ℕ+,
    let _ := cs n
    let _ := cs (n + 1)
    let _ := isManifold_step n
    let _ := isManifold_step (n + 1)
    HasTrivialNormalBundle
      (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _ (isSmoothEmbedding_step n))
  /-- Each ambient embedding `M_n ↪ M` has trivial normal bundle. -/
  trivialNormal_ambient : ∀ n : ℕ+,
    let _ := cs n
    let _ := isManifold_step n
    HasTrivialNormalBundle
      (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _ (isSmoothEmbedding_ambient n))
  /-- Density of `M_∞ = ⋃ n, M_n` in `M`. -/
  dense_iUnion : Dense (⋃ n : ℕ+, sub n)
  /-- Homotopy equivalence `M_∞ ↪ M` for the inductive limit topology. -/
  homotopyEquiv_inductiveLimit :
    ∃ e : Topology.InductiveLimitUnion sub ≃ₕ M,
      e.toFun = Topology.InductiveLimitUnion.valContinuousMap sub
  /-- Witnessing Fredholm map of index `0` into a Banach space transverse to a `Δ`-flag. -/
  exists_fredholm_flag :
    ∃ (E' : Type u) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E') (_ : CompleteSpace E')
      (f : M → E') (G : ContinuousLinearMap.DeltaFlag ℝ E' Δ),
      IsFredholmMapOfIndex 𝓘(ℝ, EM) 𝓘(ℝ, E') f 0 ∧
      IsTransverseToDeltaFlag 𝓘(ℝ, EM) f G ∧
      ∀ n : ℕ+, sub n = f ⁻¹' (G.subspace n : Set E')

/-- **Definition 5**: A sequence `sub : ℕ+ → Set M` is a **Fredholm
`Δ`-filtration** of the smooth Banach manifold `M` if it admits smooth `Δ n`-dimensional
submanifold charts satisfying conditions (a)–(f). -/
def FredholmDeltaFiltration
    (EM : Type u) [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    (M : Type*) [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (Δ : ℕ+ → ℕ) (sub : ℕ+ → Set M) : Prop :=
  ∃ cs : ∀ n : ℕ+, ChartedSpace (EuclideanSpace ℝ (Fin (Δ n))) (sub n),
    FredholmDeltaFiltrationWith EM M Δ sub cs

/-- Unfolding characterization of `FredholmDeltaFiltration`. -/
theorem fredholmDeltaFiltration_iff
    (EM : Type u) [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    (M : Type*) [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (Δ : ℕ+ → ℕ) (sub : ℕ+ → Set M) :
    FredholmDeltaFiltration EM M Δ sub ↔
      ∃ cs : ∀ n : ℕ+, ChartedSpace (EuclideanSpace ℝ (Fin (Δ n))) (sub n),
        FredholmDeltaFiltrationWith EM M Δ sub cs :=
  Iff.rfl

/-- Every step `sub n` of a Fredholm `Δ`-filtration has tangent space dimension `Δ n`. -/
theorem FredholmDeltaFiltrationWith.finrank_tangentSpace
    {EM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    {Δ : ℕ+ → ℕ} {sub : ℕ+ → Set M}
    {cs : ∀ n : ℕ+, ChartedSpace (EuclideanSpace ℝ (Fin (Δ n))) (sub n)}
    (_h : FredholmDeltaFiltrationWith EM M Δ sub cs) (n : ℕ+) (x : sub n) :
    let _ := cs n
    Module.finrank ℝ (TangentSpace (𝓡 (Δ n)) x) = Δ n := by
  let _ := cs n
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin (Δ n))) = Δ n
  exact finrank_euclideanSpace_fin

end FredholmDeltaFiltration

/-! ### Section 3: Singleton-Charted Smooth Embeddings and Global Normal Trivializations -/

section SingletonEmbeddings

private lemma singleton_smoothEmbedding
    {EM EN : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace EM M] [ChartedSpace EN N]
    [IsManifold 𝓘(ℝ, EM) ∞ M] [IsManifold 𝓘(ℝ, EN) ∞ N]
    {φM : M → EM} (hφM_eq : ∀ x₀ x : M, chartAt EM x₀ x = φM x)
    {φN : N → EN} (hφN_eq : ∀ y₀ y : N, chartAt EN y₀ y = φN y)
    {ι : M → N} (hι_emb : Topology.IsEmbedding ι)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L : EM →L[ℝ] EN) (B : P →L[ℝ] EN)
    (hinv : (L.coprod B).IsInvertible)
    (hcomm : ∀ x : M, φN (ι x) = L (φM x)) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, EM) 𝓘(ℝ, EN) ∞ ι := by
  obtain ⟨equiv, hequiv⟩ := hinv
  have hcont_ι : Continuous ι := hι_emb.continuous
  have himm : Manifold.IsImmersionOfComplement P 𝓘(ℝ, EM) 𝓘(ℝ, EN) ∞ ι := by
    intro x₀
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
      hcont_ι.continuousAt equiv ?_
    intro y hy
    simp only [Function.comp_apply]
    have heq_ext :
        extChartAt 𝓘(ℝ, EN) (ι x₀) (ι ((extChartAt 𝓘(ℝ, EM) x₀).symm y)) =
          φN (ι ((extChartAt 𝓘(ℝ, EM) x₀).symm y)) :=
      hφN_eq (ι x₀) _
    rw [heq_ext, hcomm]
    have hback : φM ((extChartAt 𝓘(ℝ, EM) x₀).symm y) = y := by
      rw [← hφM_eq x₀]
      change extChartAt 𝓘(ℝ, EM) x₀ ((extChartAt 𝓘(ℝ, EM) x₀).symm y) = y
      exact (extChartAt 𝓘(ℝ, EM) x₀).right_inv hy
    rw [hback]
    have hev : equiv (y, (0 : P)) = (L.coprod B) (y, (0 : P)) :=
      congrArg (fun f : EM × P →L[ℝ] EN ↦ f (y, 0)) hequiv
    rw [hev, ContinuousLinearMap.coprod_apply, map_zero, add_zero]
  exact ⟨himm.isImmersion, hι_emb⟩

private lemma singleton_smoothEmbedding_and_trivialNormal
    {EM EN : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {M N : Type*} [TopologicalSpace M] [Nonempty M] [TopologicalSpace N]
    [ChartedSpace EM M] [ChartedSpace EN N]
    [IsManifold 𝓘(ℝ, EM) ∞ M] [IsManifold 𝓘(ℝ, EN) ∞ N]
    {φM : M → EM} (hφM_cont : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ φM)
    (hφM_eq : ∀ x₀ x : M, chartAt EM x₀ x = φM x)
    (hφM_src : ∀ x₀ : M, (chartAt EM x₀).source = Set.univ)
    (hφM_mfderiv : ∀ x : M, mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) φM x = ContinuousLinearMap.id ℝ EM)
    {φN : N → EN} (hφN_cont : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EN) ∞ φN)
    (hφN_eq : ∀ y₀ y : N, chartAt EN y₀ y = φN y)
    (hφN_src : ∀ y₀ : N, (chartAt EN y₀).source = Set.univ)
    (hφN_mfderiv : ∀ y : N, mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) φN y = ContinuousLinearMap.id ℝ EN)
    {ι : M → N} (hι_emb : Topology.IsEmbedding ι)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (L : EM →L[ℝ] EN) (B : P →L[ℝ] EN)
    (hinv : (L.coprod B).IsInvertible)
    (hcomm : ∀ x : M, φN (ι x) = L (φM x)) :
    ∃ (hse : Manifold.IsSmoothEmbedding 𝓘(ℝ, EM) 𝓘(ℝ, EN) ∞ ι),
      HasTrivialNormalBundleWith P
        (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding ι hse) := by
  obtain ⟨equiv, hequiv⟩ := hinv
  have hse : Manifold.IsSmoothEmbedding 𝓘(ℝ, EM) 𝓘(ℝ, EN) ∞ ι :=
    singleton_smoothEmbedding hφM_eq hφN_eq hι_emb L B ⟨equiv, hequiv⟩ hcomm
  refine ⟨hse, ?_⟩
  let f := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding ι hse
  let x₀ : M := Classical.arbitrary M
  have hUsub :
      Set.univ ⊆ (chartAt EM x₀).source ∩ (f : M → N) ⁻¹' (chartAt EN (f x₀)).source := by
    intro x _
    simp only [f, TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding]
    exact ⟨(hφM_src x₀).symm ▸ Set.mem_univ x, (hφN_src (ι x₀)).symm ▸ Set.mem_univ (ι x)⟩
  have hmfderiv_ι : ∀ x : M, mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) (f : M → N) x = L := by
    intro x
    have hcomp_eq : φN ∘ (f : M → N) = (L : EM → EN) ∘ φM := by
      funext z
      simpa [f] using hcomm z
    have hf_cont : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EN) ∞ (f : M → N) := f.contMDiff
    have hL : mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) (φN ∘ (f : M → N)) x =
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) (f : M → N) x := by
      rw [mfderiv_comp x ((hφN_cont (f x)).mdifferentiableAt (by simp))
          ((hf_cont x).mdifferentiableAt (by simp)),
        hφN_mfderiv (f x)]
      ext v
      rfl
    have hR : mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) ((L : EM → EN) ∘ φM) x = L := by
      rw [mfderiv_comp x (ContinuousLinearMap.mdifferentiableAt L)
          ((hφM_cont x).mdifferentiableAt (by simp)),
        ContinuousLinearMap.mfderiv_eq, hφM_mfderiv x]
      ext v
      rfl
    rw [← hL, hcomp_eq, hR]
  have hinCoord : ∀ x : M,
      inTangentCoordinates 𝓘(ℝ, EM) 𝓘(ℝ, EN) _root_.id (f : M → N)
        (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) (f : M → N)) x₀ x = L := by
    intro x
    have hx_src : x ∈ (chartAt EM x₀).source := by
      rw [hφM_src x₀]
      exact Set.mem_univ x
    have hy_src : (f : M → N) x ∈ (chartAt EN ((f : M → N) x₀)).source := by
      rw [hφN_src ((f : M → N) x₀)]
      exact Set.mem_univ ((f : M → N) x)
    rw [inTangentCoordinates_eq_mfderiv_comp_abuse (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EN))
      (f := _root_.id) (g := (f : M → N)) hx_src hy_src]
    dsimp only [id_eq]
    have h_extN : (extChartAt 𝓘(ℝ, EN) ((f : M → N) x₀) : N → EN) = φN :=
      funext fun y ↦ hφN_eq ((f : M → N) x₀) y
    have h_dN : mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) (extChartAt 𝓘(ℝ, EN) ((f : M → N) x₀)) ((f : M → N) x) =
        ContinuousLinearMap.id ℝ EN := by
      rw [h_extN, hφN_mfderiv ((f : M → N) x)]
    have h_extM : (extChartAt 𝓘(ℝ, EM) x₀ : M → EM) = φM := funext fun y ↦ hφM_eq x₀ y
    have h_dM_inv :
        mfderiv[Set.range 𝓘(ℝ, EM)] (extChartAt 𝓘(ℝ, EM) x₀).symm (extChartAt 𝓘(ℝ, EM) x₀ x) =
          ContinuousLinearMap.id ℝ EM := by
      have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
        (I := 𝓘(ℝ, EM)) (x := x₀) (y := x) (by simpa using hx_src)
      rw [show mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) (extChartAt 𝓘(ℝ, EM) x₀) x =
          ContinuousLinearMap.id ℝ EM from by rw [h_extM, hφM_mfderiv x]] at hcomp
      ext (v : EM)
      exact congrArg (fun T : EM →L[ℝ] EM ↦ T v) hcomp
    rw [h_dN, hmfderiv_ι x, h_dM_inv]
    ext v
    rfl
  have hB : ∀ x ∈ (Set.univ : Set M),
      ((inTangentCoordinates 𝓘(ℝ, EM) 𝓘(ℝ, EN) _root_.id (f : M → N)
        (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) (f : M → N)) x₀ x).coprod B).IsInvertible := by
    intro x _
    rw [hinCoord x]
    exact ⟨equiv, hequiv⟩
  have hcoord : Continuous (fun p : (↥(Set.univ : Set M)) × EN ↦
      (inTangentCoordinates 𝓘(ℝ, EM) 𝓘(ℝ, EN) _root_.id (f : M → N)
        (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) (f : M → N)) x₀ p.1).quotientRangeCoordinate B p.2) := by
    have hfun : (fun p : (↥(Set.univ : Set M)) × EN ↦
        (inTangentCoordinates 𝓘(ℝ, EM) 𝓘(ℝ, EN) _root_.id (f : M → N)
          (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EN) (f : M → N)) x₀ p.1).quotientRangeCoordinate B p.2) =
        fun p ↦ L.quotientRangeCoordinate B p.2 := by
      funext p
      rw [hinCoord p.1]
    rw [hfun]
    exact (L.quotientRangeCoordinate B).continuous.comp continuous_snd
  dsimp [HasTrivialNormalBundleWith]
  refine ⟨f.normalSpaceTrivializationOfComplement _ x₀ Set.univ isOpen_univ hUsub B hB hcoord,
    f.instIsLinearNormalSpaceTrivializationOfComplement _ x₀ Set.univ isOpen_univ hUsub B hB
      hcoord,
    f.normalSpaceTrivializationOfComplement_baseSet _ x₀ Set.univ isOpen_univ hUsub B hB hcoord,
    fun x₁ U hUopen hU C hC hcoordC ↦ ?_⟩
  have hinf_add : (∞ : ℕ∞ω) + 1 = ∞ := by simp
  have : IsManifold 𝓘(ℝ, EM) ((∞ : ℕ∞ω) + 1) M := hinf_add ▸ ‹IsManifold 𝓘(ℝ, EM) ∞ M›
  have : IsManifold 𝓘(ℝ, EN) ((∞ : ℕ∞ω) + 1) N := hinf_add ▸ ‹IsManifold 𝓘(ℝ, EN) ∞ N›
  have h12 := f.contMDiffOn_normalSpaceTrivializationOfComplement_coordChangeL
    x₀ x₁ Set.univ U isOpen_univ hUopen hUsub hU B C (m := ∞) (by simp) hB hC hcoord hcoordC
  have h21 := f.contMDiffOn_normalSpaceTrivializationOfComplement_coordChangeL
    x₁ x₀ U Set.univ hUopen isOpen_univ hU hUsub C B (m := ∞) (by simp) hC hB hcoordC hcoord
  rw [Set.univ_inter] at h12
  rw [Set.inter_univ] at h21
  exact ⟨h12, h21⟩

end SingletonEmbeddings

/-! ### Section 4: Smooth Submanifold and Transversality Geometry of `GL(n)` -/

section FiniteGLFiltration

open ContinuousLinearMap (DeltaFlag NatFlag NormedPerturbationClass PerturbationClass sqDimSeq)

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical linear homeomorphism `M(n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n^2))` for a real
`ℕ`-flag `F` and normed perturbation class `P`. -/
def matrixSubmoduleEuclideanEquiv (F : NatFlag ℝ E) (P : NormedPerturbationClass ℝ E)
    (n : ℕ+) :
    F.matrixSubmodule P n ≃L[ℝ] EuclideanSpace ℝ (Fin (sqDimSeq n)) :=
  have : FiniteDimensional ℝ (F.matrixSubmodule P n) := F.finiteDimensional_matrixSubmodule P n
  (LinearEquiv.ofFinrankEq (F.matrixSubmodule P n) (EuclideanSpace ℝ (Fin (sqDimSeq n))) (by
    rw [F.finrank_matrixSubmodule P n, finrank_euclideanSpace_fin,
      ContinuousLinearMap.sqDimSeq_apply])).toContinuousLinearEquiv

/-- Global coordinate map `GL(n) → EuclideanSpace ℝ (Fin (n^2))` sending `T` to the coordinate of
`T - I ∈ M(n)`. -/
def glChartMap (F : NatFlag ℝ E) (P : NormedPerturbationClass ℝ E) (n : ℕ+)
    (T : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup)) :
    EuclideanSpace ℝ (Fin (sqDimSeq n)) :=
  matrixSubmoduleEuclideanEquiv F P n ⟨T.1.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 T.2⟩

/-- Evaluation formula for `glChartMap`. -/
@[simp]
theorem glChartMap_apply (F : NatFlag ℝ E) (P : NormedPerturbationClass ℝ E) (n : ℕ+)
    (T : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup)) :
    glChartMap F P n T =
      matrixSubmoduleEuclideanEquiv F P n
        ⟨T.1.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 T.2⟩ := by
  rfl

/-- `glChartMap F P n` is an open embedding of `GL(n)` into `ℝ^{n^2}`. -/
theorem isOpenEmbedding_glChartMap [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    Topology.IsOpenEmbedding (glChartMap F P n) := by
  let φ : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup) → F.matrixSubmodule P n :=
    fun T ↦ ⟨T.1.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 T.2⟩
  have hcont_φ : Continuous φ :=
    ((NormedPerturbationClass.FredholmGroup.continuous_toOffset P).comp
      continuous_subtype_val).subtype_mk _
  have hcomp_emb :
      Topology.IsEmbedding ((Subtype.val : F.matrixSubmodule P n → P.Carrier) ∘ φ) := by
    have hfun : (Subtype.val : F.matrixSubmodule P n → P.Carrier) ∘ φ =
        NormedPerturbationClass.FredholmGroup.toOffset ∘ Subtype.val := rfl
    rw [hfun]
    exact (NormedPerturbationClass.FredholmGroup.isOpenEmbedding_toOffset
      P).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hφ_emb : Topology.IsEmbedding φ :=
    Topology.IsEmbedding.of_comp hcont_φ continuous_subtype_val hcomp_emb
  have hrange : Set.range φ =
      (Subtype.val : F.matrixSubmodule P n → P.Carrier) ⁻¹' P.openUnitOffset := by
    ext K
    constructor
    · rintro ⟨T, hT⟩
      rw [← hT]
      exact T.1.toOffset_mem_openUnitOffset
    · intro hK
      let T : P.FredholmGroup := NormedPerturbationClass.FredholmGroup.ofOffset ⟨K.1, hK⟩
      have hTK : T ∈ (F.finiteGLSubgroup P n : Set P.FredholmGroup) := by
        rw [SetLike.mem_coe, F.mem_finiteGLSubgroup_iff P n]
        change (NormedPerturbationClass.FredholmGroup.ofOffset ⟨K.1, hK⟩).toOffset ∈
          F.matrixSubmodule P n
        rw [NormedPerturbationClass.FredholmGroup.toOffset_ofOffset]
        exact K.2
      refine ⟨⟨T, hTK⟩, Subtype.ext ?_⟩
      exact NormedPerturbationClass.FredholmGroup.toOffset_ofOffset ⟨K.1, hK⟩
  have hφ_open : Topology.IsOpenEmbedding φ := by
    refine ⟨hφ_emb, ?_⟩
    rw [hrange]
    exact P.isOpen_openUnitOffset.preimage continuous_subtype_val
  have hgl : glChartMap F P n = (matrixSubmoduleEuclideanEquiv F P n) ∘ φ := rfl
  rw [hgl]
  exact (matrixSubmoduleEuclideanEquiv F P n).toHomeomorph.isOpenEmbedding.comp hφ_open

/-- Global singleton-chart `ChartedSpace` structure on `GL(n)` over `ℝ^{n^2}`. -/
@[instance_reducible]
def glChartedSpace [CompleteSpace E] (F : NatFlag ℝ E) (P : NormedPerturbationClass ℝ E)
    (n : ℕ+) :
    ChartedSpace (EuclideanSpace ℝ (Fin (sqDimSeq n)))
      ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup) :=
  (isOpenEmbedding_glChartMap F P n).singletonChartedSpace

private lemma glChartedSpace_chartAt_apply [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+)
    (x₀ x : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup)) :
    let _ := glChartedSpace F P n
    chartAt (EuclideanSpace ℝ (Fin (sqDimSeq n))) x₀ x = glChartMap F P n x :=
  congrFun (Topology.IsOpenEmbedding.singletonChartedSpace_chartAt_eq
    (isOpenEmbedding_glChartMap F P n)) x

private lemma glChartedSpace_chartAt_source [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+)
    (x₀ : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup)) :
    let _ := glChartedSpace F P n
    (chartAt (EuclideanSpace ℝ (Fin (sqDimSeq n))) x₀).source = Set.univ :=
  OpenPartialHomeomorph.singletonChartedSpace_chartAt_source
    (e := (isOpenEmbedding_glChartMap F P n).toOpenPartialHomeomorph _)
    (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _)

/-- Each finite-dimensional subgroup `GL(n)` is a smooth (`C^∞`) manifold of dimension `n^2`. -/
theorem isManifold_finiteGLSubgroup [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    let _ := glChartedSpace F P n
    IsManifold (𝓡 (sqDimSeq n)) ∞ ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup) := by
  let _ := glChartedSpace F P n
  have : Nonempty ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup) :=
    ⟨⟨1, (F.finiteGLSubgroup P n).one_mem⟩⟩
  exact (isOpenEmbedding_glChartMap F P n).isManifold_singleton

private lemma contMDiff_glChartMap [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    let _ := glChartedSpace F P n
    ContMDiff (𝓡 (sqDimSeq n)) (𝓡 (sqDimSeq n)) ∞ (glChartMap F P n) := by
  let _ := glChartedSpace F P n
  have : Nonempty ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup) :=
    ⟨⟨1, (F.finiteGLSubgroup P n).one_mem⟩⟩
  exact contMDiff_isOpenEmbedding (isOpenEmbedding_glChartMap F P n)

private lemma mfderiv_glChartMap [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+)
    (x : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup)) :
    let _ := glChartedSpace F P n
    mfderiv (𝓡 (sqDimSeq n)) (𝓡 (sqDimSeq n)) (glChartMap F P n) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (sqDimSeq n))) := by
  let _ := glChartedSpace F P n
  let _ := isManifold_finiteGLSubgroup F P n
  have hEq : glChartMap F P n = extChartAt (𝓡 (sqDimSeq n)) x := by
    funext y
    exact (glChartedSpace_chartAt_apply F P n x y).symm
  rw [hEq]
  exact mfderiv_extChartAt_self

private lemma finiteGL_ambient_embedding_and_normal [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) [CompleteSpace P.Carrier] (n : ℕ+) :
    let _ := glChartedSpace F P n
    let _ := isManifold_finiteGLSubgroup F P n
    ∃ hse : Manifold.IsSmoothEmbedding (𝓡 (sqDimSeq n)) 𝓘(ℝ, P.Carrier) ∞
        (Subtype.val : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup) → P.FredholmGroup),
      HasTrivialNormalBundleWith (F.matrixCompl P n)
        (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _ hse) := by
  let _ := glChartedSpace F P n
  let _ := isManifold_finiteGLSubgroup F P n
  have : Nonempty ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup) :=
    ⟨⟨1, (F.finiteGLSubgroup P n).one_mem⟩⟩
  have : CompleteSpace (F.matrixCompl P n) := (F.isClosed_matrixCompl P n).completeSpace_coe
  let e_n := matrixSubmoduleEuclideanEquiv F P n
  let L : EuclideanSpace ℝ (Fin (sqDimSeq n)) →L[ℝ] P.Carrier :=
    (F.matrixSubmodule P n).subtypeL.comp e_n.symm.toContinuousLinearMap
  let B : F.matrixCompl P n →L[ℝ] P.Carrier := (F.matrixCompl P n).subtypeL
  let equiv : (EuclideanSpace ℝ (Fin (sqDimSeq n)) × F.matrixCompl P n) ≃L[ℝ] P.Carrier :=
    (e_n.symm.prodCongr (ContinuousLinearEquiv.refl ℝ (F.matrixCompl P n))).trans
      (Submodule.prodEquivOfIsTopCompl (F.matrixSubmodule P n) (F.matrixCompl P n)
        (F.isTopCompl_matrixSubmodule_matrixCompl P n))
  have hequiv : (equiv : _ →L[ℝ] P.Carrier) = L.coprod B := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, w⟩
    change (e_n.symm v : P.Carrier) + (w : P.Carrier) =
      (L v : P.Carrier) + (B w : P.Carrier)
    rfl
  have hcomm : ∀ x : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup),
      NormedPerturbationClass.FredholmGroup.toOffset (x : P.FredholmGroup) =
        L (glChartMap F P n x) := by
    intro x
    change x.1.toOffset =
      ((e_n.symm (e_n ⟨x.1.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 x.2⟩) :
        F.matrixSubmodule P n) : P.Carrier)
    rw [e_n.symm_apply_apply]
  exact singleton_smoothEmbedding_and_trivialNormal
    (contMDiff_glChartMap F P n) (glChartedSpace_chartAt_apply F P n)
    (glChartedSpace_chartAt_source F P n) (mfderiv_glChartMap F P n)
    (NormedPerturbationClass.FredholmGroup.contMDiff_toOffset P ∞)
    NormedPerturbationClass.FredholmGroup.chartAt_apply
    NormedPerturbationClass.FredholmGroup.chartAt_source
    NormedPerturbationClass.FredholmGroup.mfderiv_toOffset
    Topology.IsEmbedding.subtypeVal L B ⟨equiv, hequiv⟩ hcomm

/-- The ambient inclusion `GL(n) ↪ GL_P(E)` is a smooth embedding. -/
theorem isSmoothEmbedding_finiteGL_ambient [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    let _ := glChartedSpace F P n
    Manifold.IsSmoothEmbedding (𝓡 (sqDimSeq n)) 𝓘(ℝ, P.Carrier) ∞
      (Subtype.val : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup) → P.FredholmGroup) := by
  let _ := glChartedSpace F P n
  let _ := isManifold_finiteGLSubgroup F P n
  let e_n := matrixSubmoduleEuclideanEquiv F P n
  let L : EuclideanSpace ℝ (Fin (sqDimSeq n)) →L[ℝ] P.Carrier :=
    (F.matrixSubmodule P n).subtypeL.comp e_n.symm.toContinuousLinearMap
  let B : F.matrixCompl P n →L[ℝ] P.Carrier := (F.matrixCompl P n).subtypeL
  let equiv : (EuclideanSpace ℝ (Fin (sqDimSeq n)) × F.matrixCompl P n) ≃L[ℝ] P.Carrier :=
    (e_n.symm.prodCongr (ContinuousLinearEquiv.refl ℝ (F.matrixCompl P n))).trans
      (Submodule.prodEquivOfIsTopCompl (F.matrixSubmodule P n) (F.matrixCompl P n)
        (F.isTopCompl_matrixSubmodule_matrixCompl P n))
  have hequiv : (equiv : _ →L[ℝ] P.Carrier) = L.coprod B := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, w⟩
    change (e_n.symm v : P.Carrier) + (w : P.Carrier) =
      (L v : P.Carrier) + (B w : P.Carrier)
    rfl
  have hcomm : ∀ x : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup),
      NormedPerturbationClass.FredholmGroup.toOffset (x : P.FredholmGroup) =
        L (glChartMap F P n x) := by
    intro x
    change x.1.toOffset =
      ((e_n.symm (e_n ⟨x.1.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 x.2⟩) :
        F.matrixSubmodule P n) : P.Carrier)
    rw [e_n.symm_apply_apply]
  exact singleton_smoothEmbedding (glChartedSpace_chartAt_apply F P n)
    NormedPerturbationClass.FredholmGroup.chartAt_apply
    Topology.IsEmbedding.subtypeVal L B ⟨equiv, hequiv⟩ hcomm

/-- The ambient smooth embedding `GL(n) ↪ GL_P(E)` has trivial normal bundle with fiber
`M^{\infty - n}`. -/
theorem hasTrivialNormalBundleWith_finiteGL_ambient [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) [CompleteSpace P.Carrier] (n : ℕ+) :
    let _ := glChartedSpace F P n
    let _ := isManifold_finiteGLSubgroup F P n
    HasTrivialNormalBundleWith (F.matrixCompl P n)
      (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _
        (isSmoothEmbedding_finiteGL_ambient F P n)) := by
  let _ := glChartedSpace F P n
  let _ := isManifold_finiteGLSubgroup F P n
  exact (finiteGL_ambient_embedding_and_normal F P n).2

/-- The ambient smooth embedding `GL(n) ↪ GL_P(E)` has trivial normal bundle. -/
theorem hasTrivialNormalBundle_finiteGL_ambient [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) [CompleteSpace P.Carrier] (n : ℕ+) :
    let _ := glChartedSpace F P n
    let _ := isManifold_finiteGLSubgroup F P n
    HasTrivialNormalBundle
      (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _
        (isSmoothEmbedding_finiteGL_ambient F P n)) := by
  let _ := glChartedSpace F P n
  let _ := isManifold_finiteGLSubgroup F P n
  exact hasTrivialNormalBundle_of_with (hasTrivialNormalBundleWith_finiteGL_ambient F P n)

private lemma finiteGL_step_embedding_and_normal [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    let _ := glChartedSpace F P n
    let _ := glChartedSpace F P (n + 1)
    let _ := isManifold_finiteGLSubgroup F P n
    let _ := isManifold_finiteGLSubgroup F P (n + 1)
    ∃ hse : Manifold.IsSmoothEmbedding (𝓡 (sqDimSeq n)) (𝓡 (sqDimSeq (n + 1))) ∞
        (Set.inclusion (F.finiteGLSubgroup_mono P n)),
      HasTrivialNormalBundleWith
        (EuclideanSpace ℝ (Fin (sqDimSeq (n + 1) - sqDimSeq n)))
        (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _ hse) := by
  let _ := glChartedSpace F P n
  let _ := glChartedSpace F P (n + 1)
  let _ := isManifold_finiteGLSubgroup F P n
  let _ := isManifold_finiteGLSubgroup F P (n + 1)
  have : Nonempty ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup) :=
    ⟨⟨1, (F.finiteGLSubgroup P n).one_mem⟩⟩
  let Mn := F.matrixSubmodule P n
  let Mn1 := F.matrixSubmodule P (n + 1)
  let Mn_sub : Submodule ℝ Mn1 := Mn.comap Mn1.subtype
  let C : Submodule ℝ Mn1 := (F.matrixCompl P n).comap Mn1.subtype
  have hCompl : IsCompl Mn_sub C := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · ext ⟨x, hx⟩
      simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
        Mn_sub, C]
      refine ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext
        ((F.isCompl_matrixSubmodule_matrixCompl P n).disjoint.le_bot ⟨h1, h2⟩), fun h ↦ ?_⟩
      obtain rfl : x = 0 := congrArg Subtype.val h
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · ext ⟨x, hx⟩
      simp only [Submodule.mem_sup, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_top,
        iff_true, Mn_sub, C]
      have hproj_in_Mn : F.matrixProj P n x ∈ Mn := by
        rw [F.mem_matrixSubmodule_iff_proj P n]
        have hidem := congrArg (fun f : P.Carrier →L[ℝ] P.Carrier ↦ f x)
          (F.matrixProj_idem P n)
        simpa [ContinuousLinearMap.comp_apply] using hidem
      have hproj_mem : F.matrixProj P n x ∈ Mn1 :=
        F.mono_matrixSubmodule P n hproj_in_Mn
      have hsub_compl : x - F.matrixProj P n x ∈ F.matrixCompl P n := by
        rw [F.mem_matrixCompl_iff_proj P n, map_sub]
        have hidem := congrArg (fun f : P.Carrier →L[ℝ] P.Carrier ↦ f x)
          (F.matrixProj_idem P n)
        rw [ContinuousLinearMap.comp_apply] at hidem
        rw [hidem, sub_self]
      refine ⟨⟨F.matrixProj P n x, hproj_mem⟩, hproj_in_Mn,
        ⟨x - F.matrixProj P n x, Mn1.sub_mem hx hproj_mem⟩, hsub_compl, ?_⟩
      ext
      simp
  have : FiniteDimensional ℝ Mn := F.finiteDimensional_matrixSubmodule P n
  have : FiniteDimensional ℝ Mn1 := F.finiteDimensional_matrixSubmodule P (n + 1)
  have hClosed_Mn_sub : IsClosed (Mn_sub : Set Mn1) := Mn_sub.isClosed_of_finiteDimensional
  have hTopCompl : Submodule.IsTopCompl Mn_sub C :=
    Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hCompl hClosed_Mn_sub
  let i_n_lin : Mn ≃ₗ[ℝ] Mn_sub :=
    { toFun := fun x ↦ ⟨⟨x.1, F.mono_matrixSubmodule P n x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin_C : Module.finrank ℝ C = sqDimSeq (n + 1) - sqDimSeq n := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hCompl
    have h1 : Module.finrank ℝ Mn_sub = sqDimSeq n := by
      rw [← i_n_lin.finrank_eq, F.finrank_matrixSubmodule P n, ContinuousLinearMap.sqDimSeq_apply]
    have h2 : Module.finrank ℝ Mn1 = sqDimSeq (n + 1) := by
      rw [F.finrank_matrixSubmodule P (n + 1), ContinuousLinearMap.sqDimSeq_apply]
    omega
  let PFiber := EuclideanSpace ℝ (Fin (sqDimSeq (n + 1) - sqDimSeq n))
  let eC : PFiber ≃L[ℝ] C :=
    (LinearEquiv.ofFinrankEq PFiber C
      (by rw [finrank_euclideanSpace_fin, hfin_C])).toContinuousLinearEquiv
  let i_n : Mn ≃L[ℝ] Mn_sub := i_n_lin.toContinuousLinearEquiv
  let e_n := matrixSubmoduleEuclideanEquiv F P n
  let e_n1 := matrixSubmoduleEuclideanEquiv F P (n + 1)
  let L : EuclideanSpace ℝ (Fin (sqDimSeq n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (sqDimSeq (n + 1))) :=
    e_n1.toContinuousLinearMap.comp
      (Mn_sub.subtypeL.comp (i_n.toContinuousLinearMap.comp e_n.symm.toContinuousLinearMap))
  let B : PFiber →L[ℝ] EuclideanSpace ℝ (Fin (sqDimSeq (n + 1))) :=
    e_n1.toContinuousLinearMap.comp (C.subtypeL.comp eC.toContinuousLinearMap)
  let equiv : (EuclideanSpace ℝ (Fin (sqDimSeq n)) × PFiber) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (sqDimSeq (n + 1))) :=
    ((e_n.symm.trans i_n).prodCongr eC).trans
      ((Submodule.prodEquivOfIsTopCompl Mn_sub C hTopCompl).trans e_n1)
  have hequiv : (equiv : _ →L[ℝ] EuclideanSpace ℝ (Fin (sqDimSeq (n + 1)))) = L.coprod B := by
    apply ContinuousLinearMap.ext
    rintro ⟨v, w⟩
    change e_n1 ((i_n (e_n.symm v) : Mn1) + (eC w : Mn1)) =
      e_n1 (i_n (e_n.symm v) : Mn1) + e_n1 (eC w : Mn1)
    exact map_add e_n1 _ _
  have hι_emb : Topology.IsEmbedding (Set.inclusion (F.finiteGLSubgroup_mono P n)) :=
    Topology.IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      Topology.IsEmbedding.subtypeVal
  have hcomm : ∀ x : ↥(F.finiteGLSubgroup P n : Set P.FredholmGroup),
      glChartMap F P (n + 1) (Set.inclusion (F.finiteGLSubgroup_mono P n) x) =
        L (glChartMap F P n x) := by
    intro x
    simp only [glChartMap_apply]
    have hx :
        (i_n (e_n.symm (e_n ⟨x.1.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 x.2⟩)) : Mn1) =
        ⟨x.1.toOffset,
          F.mono_matrixSubmodule P n ((F.mem_finiteGLSubgroup_iff P n).1 x.2)⟩ := by
      rw [e_n.symm_apply_apply]
      rfl
    change e_n1 ⟨x.1.toOffset, _⟩ =
      e_n1 (i_n (e_n.symm (e_n ⟨x.1.toOffset, (F.mem_finiteGLSubgroup_iff P n).1 x.2⟩)) : Mn1)
    rw [hx]
  exact singleton_smoothEmbedding_and_trivialNormal
    (contMDiff_glChartMap F P n) (glChartedSpace_chartAt_apply F P n)
    (glChartedSpace_chartAt_source F P n) (mfderiv_glChartMap F P n)
    (contMDiff_glChartMap F P (n + 1)) (glChartedSpace_chartAt_apply F P (n + 1))
    (glChartedSpace_chartAt_source F P (n + 1)) (mfderiv_glChartMap F P (n + 1))
    hι_emb L B ⟨equiv, hequiv⟩ hcomm

/-- Each step inclusion `GL(n) ↪ GL(n+1)` is a smooth embedding. -/
theorem isSmoothEmbedding_finiteGL_step [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    let _ := glChartedSpace F P n
    let _ := glChartedSpace F P (n + 1)
    Manifold.IsSmoothEmbedding (𝓡 (sqDimSeq n)) (𝓡 (sqDimSeq (n + 1))) ∞
      (Set.inclusion (F.finiteGLSubgroup_mono P n)) := by
  let _ := glChartedSpace F P n
  let _ := glChartedSpace F P (n + 1)
  exact (finiteGL_step_embedding_and_normal F P n).1

/-- Each step smooth embedding `GL(n) ↪ GL(n+1)` has trivial normal bundle with fiber
`ℝ^{(n+1)^2 - n^2}`. -/
theorem hasTrivialNormalBundleWith_finiteGL_step [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    let _ := glChartedSpace F P n
    let _ := glChartedSpace F P (n + 1)
    let _ := isManifold_finiteGLSubgroup F P n
    let _ := isManifold_finiteGLSubgroup F P (n + 1)
    HasTrivialNormalBundleWith
      (EuclideanSpace ℝ (Fin (sqDimSeq (n + 1) - sqDimSeq n)))
      (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _ (isSmoothEmbedding_finiteGL_step F P n)) := by
  let _ := glChartedSpace F P n
  let _ := glChartedSpace F P (n + 1)
  let _ := isManifold_finiteGLSubgroup F P n
  let _ := isManifold_finiteGLSubgroup F P (n + 1)
  exact (finiteGL_step_embedding_and_normal F P n).2

/-- Each step smooth embedding `GL(n) ↪ GL(n+1)` has trivial normal bundle. -/
theorem hasTrivialNormalBundle_finiteGL_step [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    let _ := glChartedSpace F P n
    let _ := glChartedSpace F P (n + 1)
    let _ := isManifold_finiteGLSubgroup F P n
    let _ := isManifold_finiteGLSubgroup F P (n + 1)
    HasTrivialNormalBundle
      (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _ (isSmoothEmbedding_finiteGL_step F P n)) := by
  let _ := glChartedSpace F P n
  let _ := glChartedSpace F P (n + 1)
  let _ := isManifold_finiteGLSubgroup F P n
  let _ := isManifold_finiteGLSubgroup F P (n + 1)
  exact hasTrivialNormalBundle_of_with (hasTrivialNormalBundleWith_finiteGL_step F P n)

/-- If `⋃ n, M(n)` is dense in `P.Carrier`, then `GL(∞) = ⋃ n, GL(n)` is dense in `GL_P(E)`. -/
theorem dense_iUnion_finiteGLSubgroup [CompleteSpace E] {Δ : ℕ+ → ℕ} (F : DeltaFlag ℝ E Δ)
    (P : NormedPerturbationClass ℝ E)
    (hdense : Dense (⋃ n : ℕ+, (F.matrixSubmodule P n : Set P.Carrier))) :
    Dense (⋃ n : ℕ+, (F.finiteGLSubgroup P n : Set P.FredholmGroup)) := by
  have hpre : NormedPerturbationClass.FredholmGroup.toOffset (P := P) ⁻¹'
      (⋃ n : ℕ+, (F.matrixSubmodule P n : Set P.Carrier)) =
      ⋃ n : ℕ+, (F.finiteGLSubgroup P n : Set P.FredholmGroup) := by
    ext T
    simp [Set.mem_iUnion, F.mem_finiteGLSubgroup_iff P]
  rw [← hpre]
  exact hdense.preimage (NormedPerturbationClass.FredholmGroup.isOpenEmbedding_toOffset P).isOpenMap

/-- Each filtration inclusion `GL(n) ⊂ GL(n + 1)` is strict. -/
theorem finiteGLSubgroup_ssubset_succ [CompleteSpace E] (F : NatFlag ℝ E)
    (P : NormedPerturbationClass ℝ E) (n : ℕ+) :
    (F.finiteGLSubgroup P n : Set P.FredholmGroup) ⊂
      (F.finiteGLSubgroup P (n + 1) : Set P.FredholmGroup) := by
  refine ssubset_iff_subset_ne.2 ⟨F.finiteGLSubgroup_mono P n, fun heq ↦ ?_⟩
  have hnot : ¬ F.matrixSubmodule P (n + 1) ≤ F.matrixSubmodule P n := by
    intro hle
    have : FiniteDimensional ℝ (F.matrixSubmodule P n) := F.finiteDimensional_matrixSubmodule P n
    have hfin := Submodule.finrank_mono hle
    rw [F.finrank_matrixSubmodule P n, F.finrank_matrixSubmodule P (n + 1)] at hfin
    have hlt : (n : ℕ) ^ 2 < ((n + 1 : ℕ+) : ℕ) ^ 2 := by
      have hn : (n : ℕ) < (n + 1 : ℕ+) := Nat.lt_succ_self (n : ℕ)
      exact Nat.pow_lt_pow_left hn (by decide)
    omega
  obtain ⟨K₀, hK₀_mem, hK₀_not⟩ := IsConcreteLE.not_le_iff_exists.1 hnot
  let c : ℝ := (2 * (‖P.inclL‖ + 1) * (‖K₀‖ + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_norm : ‖P.inclL (c • K₀)‖ < 1 := by
    have h1 : ‖P.inclL (c • K₀)‖ ≤ ‖P.inclL‖ * (c * ‖K₀‖) := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hc_pos.le]
      calc ‖P.inclL‖ * (c * ‖K₀‖)
          = c * (‖P.inclL‖ * ‖K₀‖) := by ring
        _ ≥ c * ‖P.inclL K₀‖ := by gcongr; exact P.inclL.le_opNorm K₀
    have h2 : ‖P.inclL‖ * (c * ‖K₀‖) < 1 := by
      dsimp [c]
      have hden : 0 < 2 * (‖P.inclL‖ + 1) * (‖K₀‖ + 1) := by positivity
      have hlt_num : ‖P.inclL‖ * ‖K₀‖ < 2 * (‖P.inclL‖ + 1) * (‖K₀‖ + 1) := by
        nlinarith [norm_nonneg P.inclL, norm_nonneg K₀]
      calc ‖P.inclL‖ * ((2 * (‖P.inclL‖ + 1) * (‖K₀‖ + 1))⁻¹ * ‖K₀‖)
          = (‖P.inclL‖ * ‖K₀‖) / (2 * (‖P.inclL‖ + 1) * (‖K₀‖ + 1)) := by ring
        _ < (2 * (‖P.inclL‖ + 1) * (‖K₀‖ + 1)) / (2 * (‖P.inclL‖ + 1) * (‖K₀‖ + 1)) := by
            exact div_lt_div_of_pos_right hlt_num hden
        _ = 1 := div_self hden.ne'
    exact h1.trans_lt h2
  have hunit : IsUnit (1 + P.inclL (c • K₀)) := by
    have hneg : ‖-(P.inclL (c • K₀))‖ < 1 := by simpa [norm_neg] using hc_norm
    simpa [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hneg
  let T : P.FredholmGroup :=
    NormedPerturbationClass.FredholmGroup.ofOffset
      ⟨c • K₀, (NormedPerturbationClass.mem_openUnitOffset_iff).2 hunit⟩
  have hTn1 : T ∈ (F.finiteGLSubgroup P (n + 1) : Set P.FredholmGroup) := by
    rw [SetLike.mem_coe, F.mem_finiteGLSubgroup_iff P (n + 1)]
    change (NormedPerturbationClass.FredholmGroup.ofOffset ⟨c • K₀, _⟩).toOffset ∈
      F.matrixSubmodule P (n + 1)
    rw [NormedPerturbationClass.FredholmGroup.toOffset_ofOffset]
    exact (F.matrixSubmodule P (n + 1)).smul_mem c hK₀_mem
  have hTn : T ∈ (F.finiteGLSubgroup P n : Set P.FredholmGroup) := heq ▸ hTn1
  rw [SetLike.mem_coe, F.mem_finiteGLSubgroup_iff P n] at hTn
  have hcK : c • K₀ ∈ F.matrixSubmodule P n := by
    simpa [T] using hTn
  have hK₀ : K₀ ∈ F.matrixSubmodule P n := by
    have hsm := (F.matrixSubmodule P n).smul_mem c⁻¹ hcK
    simpa [smul_smul, hc_pos.ne'] using hsm
  exact hK₀_not hK₀

/-- The global chart offset map `toOffset : GL_P(E) → P.Carrier` (`T ↦ T - I`) is a smooth
Fredholm map of index `0`. -/
theorem isFredholmMapOfIndex_toOffset [CompleteSpace E] (P : NormedPerturbationClass ℝ E) :
    IsFredholmMapOfIndex 𝓘(ℝ, P.Carrier) 𝓘(ℝ, P.Carrier)
      (NormedPerturbationClass.FredholmGroup.toOffset (P := P)) 0 := by
  refine isFredholmMapOfIndex_zero_of_isInvertible_mfderiv _ _
    (NormedPerturbationClass.FredholmGroup.contMDiff_toOffset P ∞) fun T ↦ ?_
  rw [NormedPerturbationClass.FredholmGroup.mfderiv_toOffset]
  exact ⟨ContinuousLinearEquiv.refl ℝ P.Carrier, rfl⟩

/-- The offset map `toOffset : GL_P(E) → P.Carrier` is transverse to every `Δ`-flag `G` on
`P.Carrier`. -/
theorem isTransverseToDeltaFlag_toOffset [CompleteSpace E] (P : NormedPerturbationClass ℝ E)
    {Δ : ℕ+ → ℕ} (G : DeltaFlag ℝ P.Carrier Δ) :
    IsTransverseToDeltaFlag 𝓘(ℝ, P.Carrier)
      (NormedPerturbationClass.FredholmGroup.toOffset (P := P)) G := by
  refine isTransverseToDeltaFlag_of_isInvertible_mfderiv _
    (NormedPerturbationClass.FredholmGroup.contMDiff_toOffset P ∞) (fun T ↦ ?_) G
  rw [NormedPerturbationClass.FredholmGroup.mfderiv_toOffset]
  exact ⟨ContinuousLinearEquiv.refl ℝ P.Carrier, rfl⟩

end FiniteGLFiltration

end Papers.arxiv_2608_15823

end

end
