module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Burgin, Anastasios Fragkos, David
   Kruzel, Michael Lacey, Amelia Stokolosa, "Reasonable bounds for Restricted Polynomial
   Progressions in $\mathbb F^n_p$", arXiv:2610.12831, https://arxiv.org/abs/2610.12831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12831.Prerequisites.Probability.Concentration.EfronSteinNoise
public import Mathlib.Algebra.Group.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Abelian Embeddings of Finite Product Supports and BKLM Inverse Hypothesis

This module develops the general theory of abelian embeddings of subset/support configurations in
finite product alphabets $\prod_{i < k} \alpha_i$, together with the quantitative inverse
parameter `Additive.bklmDelta` and the canonical open-preprint predicate
`Additive.BKLMAbelianEmbeddingInverseHypothesis` for the Bhangale--Khot--Liu--Minzer inverse
theorem on product distributions without nontrivial abelian embeddings.

## Main declarations

* `Additive.IsAbelianEmbedding`, `Additive.isAbelianEmbedding_def`,
  `Additive.isAbelianEmbedding_iff`, `Additive.IsAbelianEmbedding.comp_addMonoidHom`,
  `Additive.IsAbelianEmbedding.mono`: abelian embeddings of subsets of $\prod_{i < k} \alpha_i$
  into additive commutative groups, homomorphism pushforward, and subset antitonicity.
* `Additive.IsTrivialAbelianEmbedding`, `Additive.isTrivialAbelianEmbedding_def`,
  `Additive.isTrivialAbelianEmbedding_iff`,
  `Additive.isTrivialAbelianEmbedding_iff_exists_const`,
  `Additive.isTrivialAbelianEmbedding_iff_exists_constFun`,
  `Additive.IsTrivialAbelianEmbedding.comp`: trivial (coordinatewise constant) embeddings and
  constant-family characterizations.
* `Additive.AdmitsNontrivialAbelianEmbedding`, `Additive.admitsNontrivialAbelianEmbedding_def`,
  `Additive.admitsNontrivialAbelianEmbedding_iff`,
  `Additive.AdmitsNontrivialAbelianEmbedding.mono`,
  `Additive.admitsNontrivialAbelianEmbedding_of_exists`,
  `Additive.admitsNontrivialAbelianEmbedding_comp_piCongrLeft`,
  `Additive.admitsNontrivialAbelianEmbedding_image_piCongrLeft`,
  `Additive.admitsNontrivialAbelianEmbedding_comp_piCongrRight`,
  `Additive.admitsNontrivialAbelianEmbedding_image_piCongrRight`: admission of nontrivial abelian
  embeddings, universe-free quotient transfer via `FreeAbelianGroup`, and coordinate/alphabet
  equivalence invariance.
* `Additive.bklmDelta`, `Additive.bklmDelta_def`, `Additive.bklmDelta_pos`,
  `Additive.bklmDelta_lt_one`, `Additive.one_sub_bklmDelta_nonneg`,
  `Additive.one_sub_bklmDelta_le_one`, `Additive.bklmDelta_lt_half_of_pos`,
  `Additive.bklmDelta_anti_iter`, `Additive.bklmDelta_anti_exponent`: iterated-exponential
  stability parameter $\delta = \exp(-\exp^{(K)}(\varepsilon^{-b}))$ and its `[0, 1]` bounds.
* `Additive.BKLMAbelianEmbeddingInverseHypothesis`,
  `Additive.bklmAbelianEmbeddingInverseHypothesis_def`: canonical `Prop` formulation of the
  Bhangale--Khot--Liu--Minzer inverse theorem.
* `Additive.exists_admitsNontrivialAbelianEmbedding_witness`,
  `Additive.exists_noAbelianEmbedding_witness`: concrete nontrivial positive and negative
  witnesses.
-/

public section

open scoped BigOperators
open Finset

namespace Additive

/-! ### 1. Abelian Embeddings and Triviality -/

section AbelianEmbeddingDefs

/-- Maps $\sigma_i : \alpha_i \to G$ ($i \in \mathrm{Fin}\,k$) into an additive commutative group
$G$ form an **abelian embedding** of $S \subseteq \prod_{i < k} \alpha_i$ if
$\sum_{i < k} \sigma_i(a_i) = 0$ for every $a \in S$. -/
def IsAbelianEmbedding {k : ℕ} {α : Fin k → Type*} {G : Type*} [AddCommGroup G]
    (S : Set (∀ i : Fin k, α i)) (σ : ∀ i : Fin k, α i → G) : Prop :=
  ∀ a ∈ S, ∑ i : Fin k, σ i (a i) = 0

/-- Definitional unfolding of `Additive.IsAbelianEmbedding`. -/
theorem isAbelianEmbedding_def {k : ℕ} {α : Fin k → Type*} {G : Type*} [AddCommGroup G]
    (S : Set (∀ i : Fin k, α i)) (σ : ∀ i : Fin k, α i → G) :
    IsAbelianEmbedding S σ = (∀ a ∈ S, ∑ i : Fin k, σ i (a i) = 0) := by
  rfl

/-- Characterization of `Additive.IsAbelianEmbedding`. -/
@[simp, grind =]
theorem isAbelianEmbedding_iff {k : ℕ} {α : Fin k → Type*} {G : Type*} [AddCommGroup G]
    (S : Set (∀ i : Fin k, α i)) (σ : ∀ i : Fin k, α i → G) :
    IsAbelianEmbedding S σ ↔ ∀ a ∈ S, ∑ i : Fin k, σ i (a i) = 0 := by
  rfl

/-- Postcomposing an abelian embedding with an additive group homomorphism yields an abelian
embedding into the target group. -/
theorem IsAbelianEmbedding.comp_addMonoidHom {k : ℕ} {α : Fin k → Type*} {G G' : Type*}
    [AddCommGroup G] [AddCommGroup G'] {S : Set (∀ i : Fin k, α i)}
    {σ : ∀ i : Fin k, α i → G} (h : IsAbelianEmbedding S σ) (φ : G →+ G') :
    IsAbelianEmbedding S (fun i x ↦ φ (σ i x)) := by
  rw [isAbelianEmbedding_iff] at h ⊢
  intro a ha
  rw [← map_sum, h a ha, map_zero]

/-- Any abelian embedding of a larger set restricts to an abelian embedding of any subset. -/
theorem IsAbelianEmbedding.mono {k : ℕ} {α : Fin k → Type*} {G : Type*} [AddCommGroup G]
    {S₁ S₂ : Set (∀ i : Fin k, α i)} {σ : ∀ i : Fin k, α i → G}
    (h : IsAbelianEmbedding S₂ σ) (hsub : S₁ ⊆ S₂) :
    IsAbelianEmbedding S₁ σ :=
  fun a ha ↦ h a (hsub ha)

/-- A family of maps $\sigma_i : \alpha_i \to G$ is a **trivial abelian embedding** if each
$\sigma_i$ is constant on $\alpha_i$ (i.e., $\sigma_i(x) = \sigma_i(y)$ for all $x, y$). -/
def IsTrivialAbelianEmbedding {k : ℕ} {α : Fin k → Type*} {G : Type*}
    (σ : ∀ i : Fin k, α i → G) : Prop :=
  ∀ i : Fin k, ∀ x y : α i, σ i x = σ i y

/-- Definitional unfolding of `Additive.IsTrivialAbelianEmbedding`. -/
theorem isTrivialAbelianEmbedding_def {k : ℕ} {α : Fin k → Type*} {G : Type*}
    (σ : ∀ i : Fin k, α i → G) :
    IsTrivialAbelianEmbedding σ = (∀ i : Fin k, ∀ x y : α i, σ i x = σ i y) := by
  rfl

/-- Characterization of `Additive.IsTrivialAbelianEmbedding`. -/
@[simp, grind =]
theorem isTrivialAbelianEmbedding_iff {k : ℕ} {α : Fin k → Type*} {G : Type*}
    (σ : ∀ i : Fin k, α i → G) :
    IsTrivialAbelianEmbedding σ ↔ ∀ i : Fin k, ∀ x y : α i, σ i x = σ i y := by
  rfl

/-- On nonempty alphabets, triviality means each coordinate map $\sigma_i$ takes a constant value.
-/
theorem isTrivialAbelianEmbedding_iff_exists_const {k : ℕ} {α : Fin k → Type*} {G : Type*}
    [hα : ∀ i : Fin k, Nonempty (α i)] (σ : ∀ i : Fin k, α i → G) :
    IsTrivialAbelianEmbedding σ ↔ ∀ i : Fin k, ∃ c : G, ∀ x : α i, σ i x = c := by
  constructor
  · intro h i
    obtain ⟨x₀⟩ := hα i
    exact ⟨σ i x₀, fun x ↦ h i x x₀⟩
  · intro h i x y
    obtain ⟨c, hc⟩ := h i
    exact (hc x).trans (hc y).symm

/-- On nonempty alphabets, triviality is equivalent to the existence of a constant tuple
$c : \mathrm{Fin}\,k \to G$ with $\sigma_i(x) = c_i$ for all $i, x$. -/
theorem isTrivialAbelianEmbedding_iff_exists_constFun {k : ℕ} {α : Fin k → Type*} {G : Type*}
    [∀ i : Fin k, Nonempty (α i)] (σ : ∀ i : Fin k, α i → G) :
    IsTrivialAbelianEmbedding σ ↔ ∃ c : Fin k → G, ∀ i : Fin k, ∀ x : α i, σ i x = c i := by
  rw [isTrivialAbelianEmbedding_iff_exists_const, Classical.skolem]

/-- Postcomposition preserves triviality of a coordinate map family. -/
theorem IsTrivialAbelianEmbedding.comp {k : ℕ} {α : Fin k → Type*} {G G' : Type*}
    {σ : ∀ i : Fin k, α i → G} (h : IsTrivialAbelianEmbedding σ) (φ : G → G') :
    IsTrivialAbelianEmbedding (fun i x ↦ φ (σ i x)) :=
  fun i x y ↦ congrArg φ (h i x y)

end AbelianEmbeddingDefs

/-! ### 2. Admission of Nontrivial Abelian Embeddings, Quotient Transfer, and Equivalences -/

section AdmitsNontrivial

/-- A subset $S \subseteq \prod_{i < k} \alpha_i$ **admits a nontrivial abelian embedding** if
there exists an additive commutative group $G$ in universe `u` and maps
$\sigma_i : \alpha_i \to G$ forming a nontrivial abelian embedding of $S$. (Universe-free transfer
in `Additive.admitsNontrivialAbelianEmbedding_of_exists` shows independence of the ambient
universe of $G$.) -/
def AdmitsNontrivialAbelianEmbedding.{u} {k : ℕ} {α : Fin k → Type u}
    (S : Set (∀ i : Fin k, α i)) : Prop :=
  ∃ (G : Type u) (_ : AddCommGroup G) (σ : ∀ i : Fin k, α i → G),
    IsAbelianEmbedding S σ ∧ ¬ IsTrivialAbelianEmbedding σ

/-- Definitional unfolding of `Additive.AdmitsNontrivialAbelianEmbedding`. -/
theorem admitsNontrivialAbelianEmbedding_def.{u} {k : ℕ} {α : Fin k → Type u}
    (S : Set (∀ i : Fin k, α i)) :
    AdmitsNontrivialAbelianEmbedding S =
      (∃ (G : Type u) (_ : AddCommGroup G) (σ : ∀ i : Fin k, α i → G),
        IsAbelianEmbedding S σ ∧ ¬ IsTrivialAbelianEmbedding σ) := by
  rfl

/-- Characterization of `Additive.AdmitsNontrivialAbelianEmbedding`. -/
@[simp, grind =]
theorem admitsNontrivialAbelianEmbedding_iff.{u} {k : ℕ} {α : Fin k → Type u}
    (S : Set (∀ i : Fin k, α i)) :
    AdmitsNontrivialAbelianEmbedding S ↔
      ∃ (G : Type u) (_ : AddCommGroup G) (σ : ∀ i : Fin k, α i → G),
        IsAbelianEmbedding S σ ∧ ¬ IsTrivialAbelianEmbedding σ := by
  rfl

/-- Admitting a nontrivial abelian embedding is antitone with respect to subset inclusion. -/
theorem AdmitsNontrivialAbelianEmbedding.mono.{u} {k : ℕ} {α : Fin k → Type u}
    {S₁ S₂ : Set (∀ i : Fin k, α i)} (h : AdmitsNontrivialAbelianEmbedding S₂)
    (hsub : S₁ ⊆ S₂) : AdmitsNontrivialAbelianEmbedding S₁ := by
  obtain ⟨G, hG, σ, hemb, hnt⟩ := h
  exact ⟨G, hG, σ, hemb.mono hsub, hnt⟩

/-- **Universe-free transfer**: if $S \subseteq \prod_{i < k} \alpha_i$ admits a nontrivial
abelian embedding into an additive commutative group $G'$ in *any* universe `v`, then $S$ admits
one into an additive commutative group in the universe `u` of the alphabets (namely the quotient
of `FreeAbelianGroup ((i : Fin k) × α i)` by the kernel of the induced lift to $G'$). -/
theorem admitsNontrivialAbelianEmbedding_of_exists.{u, v} {k : ℕ} {α : Fin k → Type u}
    {S : Set (∀ i : Fin k, α i)} {G' : Type v} [AddCommGroup G']
    {σ : ∀ i : Fin k, α i → G'} (hemb : IsAbelianEmbedding S σ)
    (hnt : ¬ IsTrivialAbelianEmbedding σ) :
    AdmitsNontrivialAbelianEmbedding S := by
  let φ : FreeAbelianGroup ((i : Fin k) × α i) →+ G' :=
    FreeAbelianGroup.lift (fun p ↦ σ p.1 p.2)
  let G : Type u := FreeAbelianGroup ((i : Fin k) × α i) ⧸ φ.ker
  let ι : G →+ G' := QuotientAddGroup.kerLift φ
  let σ' : ∀ i : Fin k, α i → G := fun i x ↦ QuotientAddGroup.mk (FreeAbelianGroup.of ⟨i, x⟩)
  have hcompat : ∀ i x, ι (σ' i x) = σ i x := fun i x ↦ by
    change QuotientAddGroup.kerLift φ (QuotientAddGroup.mk (FreeAbelianGroup.of ⟨i, x⟩)) = σ i x
    rw [QuotientAddGroup.kerLift_mk]
    exact FreeAbelianGroup.lift_apply_of (fun p : (i : Fin k) × α i ↦ σ p.1 p.2) ⟨i, x⟩
  have hinj : Function.Injective ι := QuotientAddGroup.kerLift_injective φ
  refine ⟨G, inferInstance, σ', ?_, ?_⟩
  · rw [isAbelianEmbedding_iff]
    intro a ha
    apply hinj
    rw [map_sum, map_zero]
    simp_rw [hcompat]
    exact hemb a ha
  · intro htriv
    apply hnt
    intro i x y
    calc
      σ i x = ι (σ' i x) := (hcompat i x).symm
      _ = ι (σ' i y) := congrArg ι (htriv i x y)
      _ = σ i y := hcompat i y

/-- Invariance of `Additive.AdmitsNontrivialAbelianEmbedding` under coordinate reindexing along
`Equiv.piCongrLeft`. -/
theorem admitsNontrivialAbelianEmbedding_comp_piCongrLeft.{u} {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {α : Fin k₂ → Type u} (S : Set (∀ j : Fin k₂, α j)) :
    AdmitsNontrivialAbelianEmbedding (Equiv.piCongrLeft α e ⁻¹' S) ↔
      AdmitsNontrivialAbelianEmbedding S := by
  constructor
  · rintro ⟨G, hG, σ', hemb, hnt⟩
    let σ : ∀ j : Fin k₂, α j → G :=
      fun j x ↦ σ' (e.symm j) (cast (congrArg α (e.apply_symm_apply j).symm) x)
    have hcongr : ∀ {i₁ i₂ : Fin k₁} (hi : i₁ = i₂) {z₁ : α (e i₁)} {z₂ : α (e i₂)},
        HEq z₁ z₂ → σ' i₁ z₁ = σ' i₂ z₂ := by
      rintro i₁ _ rfl z₁ z₂ hz
      cases eq_of_heq hz
      rfl
    refine ⟨G, hG, σ, ?_, ?_⟩
    · intro a ha
      let b : ∀ i : Fin k₁, α (e i) := (Equiv.piCongrLeft α e).symm a
      have hb : b ∈ Equiv.piCongrLeft α e ⁻¹' S := by
        simpa [Set.mem_preimage, b] using ha
      have ha_eq : ∀ j : Fin k₂, σ j (a j) = σ' (e.symm j) (b (e.symm j)) := fun j ↦ by
        have haj : a j = (Equiv.piCongrLeft α e b) j := by simp [b]
        rw [haj, Equiv.piCongrLeft_apply_eq_cast]
        dsimp [σ]
        rw [cast_cast, cast_eq]
      simp_rw [ha_eq]
      rw [Fintype.sum_equiv e.symm (fun j ↦ σ' (e.symm j) (b (e.symm j)))
        (fun i ↦ σ' i (b i)) (fun _ ↦ rfl)]
      exact hemb b hb
    · intro htriv
      apply hnt
      intro i x y
      have hxy : ∀ z : α (e i), σ (e i) z = σ' i z := fun z ↦
        hcongr (e.symm_apply_apply i) (cast_heq _ z)
      calc
        σ' i x = σ (e i) x := (hxy x).symm
        _ = σ (e i) y := htriv (e i) x y
        _ = σ' i y := hxy y
  · rintro ⟨G, hG, σ, hemb, hnt⟩
    let σ' : ∀ i : Fin k₁, α (e i) → G := fun i x ↦ σ (e i) x
    refine ⟨G, hG, σ', ?_, ?_⟩
    · intro b hb
      have hsum : ∑ i : Fin k₁, σ' i (b i) =
          ∑ j : Fin k₂, σ j (Equiv.piCongrLeft α e b j) :=
        Fintype.sum_equiv e (fun i ↦ σ' i (b i))
          (fun j ↦ σ j (Equiv.piCongrLeft α e b j))
          (fun i ↦ by simp [σ'])
      rw [hsum]
      exact hemb (Equiv.piCongrLeft α e b) hb
    · intro htriv
      apply hnt
      intro j x y
      obtain ⟨i, rfl⟩ := e.surjective j
      exact htriv i x y

/-- Image form of coordinate-reindexing invariance under `Equiv.piCongrLeft`. -/
theorem admitsNontrivialAbelianEmbedding_image_piCongrLeft.{u} {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {α : Fin k₂ → Type u} (S : Set (∀ i : Fin k₁, α (e i))) :
    AdmitsNontrivialAbelianEmbedding (Equiv.piCongrLeft α e '' S) ↔
      AdmitsNontrivialAbelianEmbedding S := by
  rw [← admitsNontrivialAbelianEmbedding_comp_piCongrLeft e (Equiv.piCongrLeft α e '' S),
    Set.preimage_image_eq _ (Equiv.piCongrLeft α e).injective]

/-- Cross-universe invariance of `Additive.AdmitsNontrivialAbelianEmbedding` under coordinatewise
alphabet equivalences `Equiv.piCongrRight`. -/
theorem admitsNontrivialAbelianEmbedding_comp_piCongrRight.{u, v} {k : ℕ} {α₁ : Fin k → Type u}
    {α₂ : Fin k → Type v} (e : ∀ i : Fin k, α₁ i ≃ α₂ i) (S : Set (∀ i : Fin k, α₂ i)) :
    AdmitsNontrivialAbelianEmbedding (Equiv.piCongrRight e ⁻¹' S) ↔
      AdmitsNontrivialAbelianEmbedding S := by
  constructor
  · rintro ⟨G, _, σ₁, hemb, hnt⟩
    let σ₂ : ∀ i : Fin k, α₂ i → G := fun i y ↦ σ₁ i ((e i).symm y)
    refine admitsNontrivialAbelianEmbedding_of_exists (σ := σ₂) ?_ ?_
    · intro a ha
      have ha' : (Equiv.piCongrRight e).symm a ∈ Equiv.piCongrRight e ⁻¹' S := by
        simpa [Set.mem_preimage] using ha
      exact hemb ((Equiv.piCongrRight e).symm a) ha'
    · intro htriv
      apply hnt
      intro i x y
      have h := htriv i (e i x) (e i y)
      simpa [σ₂] using h
  · rintro ⟨G, _, σ₂, hemb, hnt⟩
    let σ₁ : ∀ i : Fin k, α₁ i → G := fun i x ↦ σ₂ i (e i x)
    refine admitsNontrivialAbelianEmbedding_of_exists (σ := σ₁) ?_ ?_
    · intro a ha
      exact hemb (Equiv.piCongrRight e a) ha
    · intro htriv
      apply hnt
      intro i x y
      calc
        σ₂ i x = σ₁ i ((e i).symm x) := by simp [σ₁]
        _ = σ₁ i ((e i).symm y) := htriv i ((e i).symm x) ((e i).symm y)
        _ = σ₂ i y := by simp [σ₁]

/-- Image form of cross-universe alphabet-reindexing invariance under `Equiv.piCongrRight`. -/
theorem admitsNontrivialAbelianEmbedding_image_piCongrRight.{u, v} {k : ℕ} {α₁ : Fin k → Type u}
    {α₂ : Fin k → Type v} (e : ∀ i : Fin k, α₁ i ≃ α₂ i) (S : Set (∀ i : Fin k, α₁ i)) :
    AdmitsNontrivialAbelianEmbedding (Equiv.piCongrRight e '' S) ↔
      AdmitsNontrivialAbelianEmbedding S := by
  rw [← admitsNontrivialAbelianEmbedding_comp_piCongrRight e (Equiv.piCongrRight e '' S),
    Set.preimage_image_eq _ (Equiv.piCongrRight e).injective]

end AdmitsNontrivial

/-! ### 3. BKLM Stability Parameter and Inverse Theorem Hypothesis -/

section BKLMInverse

/-- The iterated-exponential stability parameter
$\delta(K, b, \varepsilon) = \exp(-\exp^{(K)}(\varepsilon^{-b}))$. -/
noncomputable def bklmDelta (K : ℕ) (b ε : ℝ) : ℝ :=
  Real.exp (- Nat.iterate Real.exp K (ε ^ (-b)))

/-- Definitional unfolding of `Additive.bklmDelta`. -/
theorem bklmDelta_def (K : ℕ) (b ε : ℝ) :
    bklmDelta K b ε = Real.exp (- Nat.iterate Real.exp K (ε ^ (-b))) := by
  rfl

/-- `Additive.bklmDelta` is always strictly positive. -/
theorem bklmDelta_pos (K : ℕ) (b ε : ℝ) : 0 < bklmDelta K b ε :=
  Real.exp_pos _

private lemma iterate_exp_pos_of_pos :
    ∀ (K : ℕ) {x : ℝ}, 0 < x → 0 < Nat.iterate Real.exp K x
  | 0, _, hx => hx
  | K + 1, x, hx => by
    rw [Function.iterate_succ_apply']
    exact Real.exp_pos _

private lemma iterate_exp_nonneg_of_nonneg :
    ∀ (K : ℕ) {x : ℝ}, 0 ≤ x → 0 ≤ Nat.iterate Real.exp K x
  | 0, _, hx => hx
  | K + 1, x, hx => by
    rw [Function.iterate_succ_apply']
    exact (Real.exp_pos _).le

private lemma one_le_iterate_exp_of_nonneg :
    ∀ {K : ℕ}, 1 ≤ K → ∀ {x : ℝ}, 0 ≤ x → 1 ≤ Nat.iterate Real.exp K x
  | 0, hK, _, _ => by omega
  | 1, _, x, hx => by
    simpa [Function.iterate_one] using Real.one_le_exp hx
  | K + 2, _, x, hx => by
    rw [Function.iterate_succ_apply']
    have ih : 1 ≤ Nat.iterate Real.exp (K + 1) x :=
      one_le_iterate_exp_of_nonneg (by omega) hx
    exact Real.one_le_exp (by linarith)

private lemma iterate_exp_mono_iter {x : ℝ} :
    ∀ {K₁ K₂ : ℕ}, K₁ ≤ K₂ → Nat.iterate Real.exp K₁ x ≤ Nat.iterate Real.exp K₂ x
  | K₁, 0, hK => by
    obtain rfl : K₁ = 0 := Nat.eq_zero_of_le_zero hK
    rfl
  | K₁, K₂ + 1, hK => by
    rcases eq_or_lt_of_le hK with rfl | hlt
    · rfl
    · have ih := iterate_exp_mono_iter (x := x) (Nat.le_of_lt_succ hlt)
      rw [Function.iterate_succ_apply']
      exact ih.trans (by linarith [Real.add_one_le_exp (Nat.iterate Real.exp K₂ x)])

private lemma iterate_exp_mono_arg :
    ∀ (K : ℕ) {x y : ℝ}, x ≤ y → Nat.iterate Real.exp K x ≤ Nat.iterate Real.exp K y
  | 0, _, _, hxy => hxy
  | K + 1, x, y, hxy => by
    simp only [Function.iterate_succ_apply']
    exact Real.exp_le_exp.mpr (iterate_exp_mono_arg K hxy)

/-- For $\varepsilon > 0$, `Additive.bklmDelta K b ε` is strictly less than $1$. -/
theorem bklmDelta_lt_one (K : ℕ) (b ε : ℝ) (hε : 0 < ε) : bklmDelta K b ε < 1 := by
  rw [bklmDelta_def, Real.exp_lt_one_iff, neg_lt_zero]
  exact iterate_exp_pos_of_pos K (Real.rpow_pos_of_pos hε (-b))

/-- For $\varepsilon \ge 0$, $1 - \delta \ge 0$ where
$\delta = $ `Additive.bklmDelta K b ε`. -/
theorem one_sub_bklmDelta_nonneg (K : ℕ) (b ε : ℝ) (hε : 0 ≤ ε) :
    0 ≤ 1 - bklmDelta K b ε := by
  rw [sub_nonneg, bklmDelta_def, Real.exp_le_one_iff, neg_nonpos]
  exact iterate_exp_nonneg_of_nonneg K (Real.rpow_nonneg hε (-b))

/-- For all parameters $K, b, \varepsilon$, $1 - \mathrm{bklmDelta}(K, b, \varepsilon) \le 1$. -/
theorem one_sub_bklmDelta_le_one (K : ℕ) (b ε : ℝ) :
    1 - bklmDelta K b ε ≤ 1 := by
  linarith [bklmDelta_pos K b ε]

/-- When $1 \le K$ and $\varepsilon \ge 0$, `Additive.bklmDelta K b ε < 1 / 2` because
$\exp(1) > 2$. -/
theorem bklmDelta_lt_half_of_pos (K : ℕ) (b ε : ℝ) (hK : 1 ≤ K) (hε : 0 ≤ ε) :
    bklmDelta K b ε < 1 / 2 := by
  have h1 : 1 ≤ Nat.iterate Real.exp K (ε ^ (-b)) :=
    one_le_iterate_exp_of_nonneg hK (Real.rpow_nonneg hε (-b))
  have hexp_le : bklmDelta K b ε ≤ Real.exp (-1) := by
    rw [bklmDelta_def]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp1
  exact lt_of_le_of_lt hexp_le hexp_neg1

/-- Increasing the tower height $K$ decreases `Additive.bklmDelta`. -/
theorem bklmDelta_anti_iter {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (b ε : ℝ) :
    bklmDelta K₂ b ε ≤ bklmDelta K₁ b ε := by
  rw [bklmDelta_def, bklmDelta_def, Real.exp_le_exp, neg_le_neg_iff]
  exact iterate_exp_mono_iter hK

/-- For $0 < \varepsilon \le 1$, increasing the exponent $b$ decreases `Additive.bklmDelta`. -/
theorem bklmDelta_anti_exponent (K : ℕ) {b₁ b₂ ε : ℝ} (hb : b₁ ≤ b₂) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) : bklmDelta K b₂ ε ≤ bklmDelta K b₁ ε := by
  rw [bklmDelta_def, bklmDelta_def, Real.exp_le_exp, neg_le_neg_iff]
  refine iterate_exp_mono_arg K ?_
  exact Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁ (neg_le_neg hb)

/-- **Bhangale--Khot--Liu--Minzer inverse theorem hypothesis** (arXiv:2411.15136, Theorem 1):
for every $k \ge 1$ there exists an exponential-tower height $K$ (with $K \le k^{C_0 k}$ for
$k \ge 2$), and for every minimum atom mass $\gamma > 0$ there exists $b \ge 1$, such that for
every $\varepsilon > 0$ and every finite product distribution $\mu$ on $\prod_{i < k} \alpha_i$
that admits no nontrivial abelian embedding and gives every atom mass at least $\gamma$,
sufficiently high tensor powers $\mu^{\otimes n}$ ($n \ge n_0$) convert $k$-fold correlation
$\bigl|\mathbb{E}_{\mu^{\otimes n}}\prod_{i < k} f_i(x_i)\bigr| \ge \varepsilon$ of $1$-bounded
functions $f_i : \alpha_i^n \to \mathbb{C}$ into coordinatewise noise stability
$\mathrm{Stab}_{1 - \delta}(f_i) > \delta$ with respect to the marginals $\mu_i$, where
$\delta = \exp(-\exp^{(K)}(\varepsilon^{-b}))$. -/
def BKLMAbelianEmbeddingInverseHypothesis.{u} : Prop :=
  ∃ C₀ : ℕ, ∀ (k : ℕ), 1 ≤ k →
    ∃ K : ℕ, (2 ≤ k → K ≤ k ^ (C₀ * k)) ∧
      ∀ (γ : ℝ), 0 < γ →
        ∃ b : ℝ, 1 ≤ b ∧ ∀ (ε : ℝ) (hε : 0 < ε),
          ∀ (α : Fin k → Type u) [∀ i, Fintype (α i)]
            (μ : PMF (∀ i : Fin k, α i)),
            ¬ AdmitsNontrivialAbelianEmbedding μ.support →
            (∀ x ∈ μ.support, γ ≤ (μ x).toReal) →
            ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
              ∀ (f : ∀ i : Fin k, (Fin n → α i) → ℂ),
                (∀ i x, ‖f i x‖ ≤ 1) →
                ε ≤ ‖ProbabilityTheory.pmfExpectC
                    (ProbabilityTheory.prodPMF fun _ : Fin n ↦ μ)
                    (fun x ↦ ∏ i : Fin k, f i (fun r ↦ x r i))‖ →
                ∀ i : Fin k,
                  bklmDelta K b ε < ProbabilityTheory.noiseStability
                    (μ.map fun v ↦ v i) (one_sub_bklmDelta_nonneg K b ε hε.le)
                    (one_sub_bklmDelta_le_one K b ε) (f i)

/-- Definitional unfolding of `Additive.BKLMAbelianEmbeddingInverseHypothesis`. -/
theorem bklmAbelianEmbeddingInverseHypothesis_def.{u} :
    BKLMAbelianEmbeddingInverseHypothesis.{u} =
      (∃ C₀ : ℕ, ∀ (k : ℕ), 1 ≤ k →
        ∃ K : ℕ, (2 ≤ k → K ≤ k ^ (C₀ * k)) ∧
          ∀ (γ : ℝ), 0 < γ →
            ∃ b : ℝ, 1 ≤ b ∧ ∀ (ε : ℝ) (hε : 0 < ε),
              ∀ (α : Fin k → Type u) [∀ i, Fintype (α i)]
                (μ : PMF (∀ i : Fin k, α i)),
                ¬ AdmitsNontrivialAbelianEmbedding μ.support →
                (∀ x ∈ μ.support, γ ≤ (μ x).toReal) →
                ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
                  ∀ (f : ∀ i : Fin k, (Fin n → α i) → ℂ),
                    (∀ i x, ‖f i x‖ ≤ 1) →
                    ε ≤ ‖ProbabilityTheory.pmfExpectC
                        (ProbabilityTheory.prodPMF fun _ : Fin n ↦ μ)
                        (fun x ↦ ∏ i : Fin k, f i (fun r ↦ x r i))‖ →
                    ∀ i : Fin k,
                      bklmDelta K b ε < ProbabilityTheory.noiseStability
                        (μ.map fun v ↦ v i) (one_sub_bklmDelta_nonneg K b ε hε.le)
                        (one_sub_bklmDelta_le_one K b ε) (f i)) := by
  rfl

end BKLMInverse

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete positive witness on nontrivial finite alphabets: the linear hyperplane
$\{(a_0, a_1, a_2) \in \mathbb{F}_2^3 : a_0 + a_1 + a_2 = 0\}$ is nonempty, strictly proper, and
admits a nontrivial abelian embedding into $(\mathbb{Z}/2\mathbb{Z}, +)$. -/
theorem exists_admitsNontrivialAbelianEmbedding_witness.{u} :
    ∃ (k : ℕ) (α : Fin k → Type u) (_ : ∀ i, Fintype (α i)) (_ : ∀ i, Nontrivial (α i))
      (S : Set (∀ i : Fin k, α i)),
      S.Nonempty ∧ S ≠ Set.univ ∧ AdmitsNontrivialAbelianEmbedding S := by
  let α : Fin 3 → Type u := fun _ ↦ ULift.{u} (ZMod 2)
  let S : Set (∀ i : Fin 3, α i) := {a | (a 0).down + (a 1).down + (a 2).down = 0}
  refine ⟨3, α, inferInstance, inferInstance, S, ⟨fun _ ↦ ⟨0⟩, ?_⟩, ?_, ?_⟩
  · change (0 : ZMod 2) + 0 + 0 = 0
    decide
  · intro huniv
    have hmem : (fun _ : Fin 3 ↦ (⟨1⟩ : ULift.{u} (ZMod 2))) ∈ S := by
      rw [huniv]
      trivial
    change (1 : ZMod 2) + 1 + 1 = 0 at hmem
    revert hmem
    decide
  · let σ : ∀ _ : Fin 3, ULift.{u} (ZMod 2) → ZMod 2 := fun _ x ↦ x.down
    refine admitsNontrivialAbelianEmbedding_of_exists (σ := σ) ?_ ?_
    · intro a ha
      rw [Fin.sum_univ_three]
      exact ha
    · intro htriv
      have h01 : (0 : ZMod 2) = 1 := htriv 0 ⟨0⟩ ⟨1⟩
      revert h01
      decide

/-- Concrete negative witness on nontrivial finite alphabets: the uniform PMF over the four
star-graph vertices $\{(0,0,0), (1,0,0), (0,1,0), (0,0,1)\}$ in $\{0,1\}^3$ has proper support,
uniform minimum atom mass $1/4 > 0$, and admits no nontrivial abelian embedding. -/
theorem exists_noAbelianEmbedding_witness.{u} :
    ∃ (k : ℕ) (α : Fin k → Type u) (_ : ∀ i, Fintype (α i)) (_ : ∀ i, Nontrivial (α i))
      (μ : PMF (∀ i : Fin k, α i)) (γ : ℝ),
      1 ≤ k ∧ 0 < γ ∧ (∀ x ∈ μ.support, γ ≤ (μ x).toReal) ∧
        μ.support ≠ Set.univ ∧ ¬ AdmitsNontrivialAbelianEmbedding μ.support := by
  classical
  let α : Fin 3 → Type u := fun _ ↦ ULift.{u} Bool
  let v₀ : ∀ i : Fin 3, α i := ![⟨false⟩, ⟨false⟩, ⟨false⟩]
  let v₁ : ∀ i : Fin 3, α i := ![⟨true⟩, ⟨false⟩, ⟨false⟩]
  let v₂ : ∀ i : Fin 3, α i := ![⟨false⟩, ⟨true⟩, ⟨false⟩]
  let v₃ : ∀ i : Fin 3, α i := ![⟨false⟩, ⟨false⟩, ⟨true⟩]
  let v₄ : ∀ i : Fin 3, α i := ![⟨true⟩, ⟨true⟩, ⟨true⟩]
  have hv01 : v₀ ≠ v₁ := fun h ↦ by
    have hd := congrArg ULift.down (congrFun h 0)
    simp [v₀, v₁] at hd
  have hv02 : v₀ ≠ v₂ := fun h ↦ by
    have hd := congrArg ULift.down (congrFun h 1)
    simp [v₀, v₂] at hd
  have hv03 : v₀ ≠ v₃ := fun h ↦ by
    have hd := congrArg ULift.down (congrFun h 2)
    simp [v₀, v₃] at hd
  have hv12 : v₁ ≠ v₂ := fun h ↦ by
    have hd := congrArg ULift.down (congrFun h 0)
    simp [v₁, v₂] at hd
  have hv13 : v₁ ≠ v₃ := fun h ↦ by
    have hd := congrArg ULift.down (congrFun h 0)
    simp [v₁, v₃] at hd
  have hv23 : v₂ ≠ v₃ := fun h ↦ by
    have hd := congrArg ULift.down (congrFun h 1)
    simp [v₂, v₃] at hd
  let s : Finset (∀ i : Fin 3, α i) := {v₀, v₁, v₂, v₃}
  have hs_card : s.card = 4 := by
    simp [s, Finset.card_insert_of_notMem, hv01, hv02, hv03, hv12, hv13, hv23]
  have hsum : ∑ a ∈ s, (if a ∈ s then (1 / 4 : ENNReal) else 0) = 1 := by
    calc
      ∑ a ∈ s, (if a ∈ s then (1 / 4 : ENNReal) else 0) = ∑ _a ∈ s, (1 / 4 : ENNReal) :=
        Finset.sum_congr rfl fun a ha ↦ ite_eq_left_iff.mpr fun hna ↦ (hna ha).elim
      _ = (s.card : ENNReal) * (1 / 4 : ENNReal) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (1 / 4 : ENNReal) := by rw [hs_card]; norm_num
      _ = 1 := by rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let μ : PMF (∀ i : Fin 3, α i) :=
    PMF.ofFinset (fun a ↦ if a ∈ s then (1 / 4 : ENNReal) else 0) s hsum
      fun a ha ↦ ite_eq_right_iff.mpr fun hmem ↦ (ha hmem).elim
  have hsupp : μ.support = (s : Set (∀ i : Fin 3, α i)) := by
    ext a
    simp [μ]
  refine ⟨3, α, inferInstance, inferInstance, μ, 1 / 4, by omega, by norm_num, ?_, ?_, ?_⟩
  · intro x hx
    rw [hsupp, Finset.mem_coe] at hx
    have hxval : μ x = (1 / 4 : ENNReal) := by simp [μ, hx]
    rw [hxval]
    norm_num
  · intro huniv
    have hv4_mem : v₄ ∈ μ.support := by
      rw [huniv]
      trivial
    rw [hsupp, Finset.mem_coe] at hv4_mem
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv4_mem
    rcases hv4_mem with h | h | h | h
    · have hd := congrArg ULift.down (congrFun h 0); simp [v₄, v₀] at hd
    · have hd := congrArg ULift.down (congrFun h 1); simp [v₄, v₁] at hd
    · have hd := congrArg ULift.down (congrFun h 0); simp [v₄, v₂] at hd
    · have hd := congrArg ULift.down (congrFun h 0); simp [v₄, v₃] at hd
  · rintro ⟨G, _, σ, hemb, hnt⟩
    have h0 : σ 0 ⟨false⟩ + σ 1 ⟨false⟩ + σ 2 ⟨false⟩ = 0 := by
      have hm : v₀ ∈ μ.support := by rw [hsupp]; simp [s]
      simpa [v₀, Fin.sum_univ_three, add_assoc] using hemb v₀ hm
    have h1 : σ 0 ⟨true⟩ + σ 1 ⟨false⟩ + σ 2 ⟨false⟩ = 0 := by
      have hm : v₁ ∈ μ.support := by rw [hsupp]; simp [s]
      simpa [v₁, Fin.sum_univ_three, add_assoc] using hemb v₁ hm
    have h2 : σ 0 ⟨false⟩ + σ 1 ⟨true⟩ + σ 2 ⟨false⟩ = 0 := by
      have hm : v₂ ∈ μ.support := by rw [hsupp]; simp [s]
      simpa [v₂, Fin.sum_univ_three, add_assoc] using hemb v₂ hm
    have h3 : σ 0 ⟨false⟩ + σ 1 ⟨false⟩ + σ 2 ⟨true⟩ = 0 := by
      have hm : v₃ ∈ μ.support := by rw [hsupp]; simp [s]
      simpa [v₃, Fin.sum_univ_three, add_assoc] using hemb v₃ hm
    have hc0 : σ 0 ⟨true⟩ = σ 0 ⟨false⟩ :=
      add_right_cancel (add_right_cancel (h1.trans h0.symm))
    have hc1 : σ 1 ⟨true⟩ = σ 1 ⟨false⟩ :=
      add_left_cancel (add_right_cancel (h2.trans h0.symm))
    have hc2 : σ 2 ⟨true⟩ = σ 2 ⟨false⟩ := by
      have h' : σ 0 ⟨false⟩ + σ 1 ⟨false⟩ + σ 2 ⟨true⟩ =
          σ 0 ⟨false⟩ + σ 1 ⟨false⟩ + σ 2 ⟨false⟩ := h3.trans h0.symm
      exact add_left_cancel h'
    apply hnt
    intro i x y
    rcases x with ⟨bx⟩
    rcases y with ⟨by_⟩
    fin_cases i <;> cases bx <;> cases by_ <;>
      (first | rfl | exact hc0 | exact hc0.symm | exact hc1 | exact hc1.symm |
        exact hc2 | exact hc2.symm)

end NonVacuityWitnesses

end Additive
