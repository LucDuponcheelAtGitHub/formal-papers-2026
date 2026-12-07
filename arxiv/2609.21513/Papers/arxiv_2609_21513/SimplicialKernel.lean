module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Mikhovich, "Continuous Comparison of Free Simplicial Prounipotent and Pro-p Resolutions",
arXiv:2609.21513 (v2), https://arxiv.org/abs/2609.21513. Original paper copyright (c) 2026 Andrey
Mikhovich, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Full Matching Objects, Simplicial Kernels, and Keune's Homotopy Isomorphism

This module formalizes the full matching objects `M_n Y`, matching maps `b_n : Y_n → M_n Y`,
simplicial kernels `Z_n Y`, resolutions, the augmented Moore complex `(N_{m+1} Y, C_n Y, B_n Y)`,
the horn-filling recursion, and Keune's natural group isomorphism
`π_n(Y_• → H) ≃* Z_n Y / im d^{(n)}` for augmented simplicial groups, together with its
topological closedness properties for compact Hausdorff (profinite / pro-`p`) groups.

## Main definitions

* `Papers.arxiv_2609_21513.augHom`: the degree-`0` augmentation morphism `Y _⦋0⦌ ⟶ Y.right`.
* `Papers.arxiv_2609_21513.fullMatchingSubgroup`: the subgroup of compatible `(m + 2)`-tuples of
  codimension-one faces in `Fin (m + 2) → Y _⦋m⦌` defining `M_{m+1} Y`.
* `Papers.arxiv_2609_21513.fullMatchingObj` and `Papers.arxiv_2609_21513.matchingMap`: the full
  matching object `M_n Y` (`M_0 Y = H`, `M_1 Y = Y_0 ×_H Y_0`, and `M_n Y` for `n ≥ 2`) and the
  matching map `b_n : Y_n ⟶ M_n Y`.
* `Papers.arxiv_2609_21513.simplicialKernelObj` and
  `Papers.arxiv_2609_21513.simplicialKernelMap`: the simplicial kernel `Z_{-1} Y = H`,
  `Z_n Y = M_{n+1} Y` and boundary `d^{(n)} = b_{n+1}`.
* `Papers.arxiv_2609_21513.IsResolution`: an augmented simplicial group whose matching maps
  `d^{(n)}` (`n ≥ -1`) are all surjective.
* `Papers.arxiv_2609_21513.mooreChain`, `Papers.arxiv_2609_21513.mooreCycle`,
  `Papers.arxiv_2609_21513.mooreBoundary`, `Papers.arxiv_2609_21513.MooreHomotopy`: the
  augmented Moore complex and its homotopy groups `π_n(Y_• → H) = C_n Y / B_n Y`.
* `Papers.arxiv_2609_21513.hornFill`: the finite horn-filling recursion `x^{(0)}, …, x^{(n+1)}`.
* `Papers.arxiv_2609_21513.keuneEquiv` and `Papers.arxiv_2609_21513.keuneMulEquiv`: Keune's
  natural bijection and group isomorphism `π_n(Y_• → H) ≃* Z_n Y ⧸ im d^{(n)}`.

## Main results

* `Papers.arxiv_2609_21513.range_gammaHom_inf_simplicialKernelRange` and
  `Papers.arxiv_2609_21513.simplicialKernel_eq_gammaHom_mul_range`: the coset comparison
  identities `γ_n(C_n Y) ∩ D_n Y = γ_n(B_n Y)` and `Z_n Y = γ_n(C_n Y) D_n Y`
  (Equation (3)).
* `Papers.arxiv_2609_21513.keuneEquiv_naturality`: naturality of Keune's isomorphism with
  respect to morphisms of augmented simplicial groups (Proposition 3.1).
* `Papers.arxiv_2609_21513.surjective_simplicialKernelMap_iff_subsingleton_mooreHomotopy`:
  `d^{(n)}` is surjective if and only if `π_n(Y_• → H)` vanishes
  (Proposition 3.1).
* `Papers.arxiv_2609_21513.isClosed_simplicialKernelRange_of_compactSpace`: in the compact
  Hausdorff (profinite / pro-`p`) case, `im d^{(n)}` is closed in `Z_n Y`
  (Proposition 3.1).

## Source correspondence

* `Continuous_Comparison_revised4.tex` (`arXiv:2609.21513v2`):
  - Section 3, paragraphs 1–3 (`M_n Y`, `b_n`, `Z_n Y`, `d^{(n)}`, resolution):
    `fullMatchingSubgroup`, `fullMatchingObj`, `matchingMap`, `simplicialKernelObj`,
    `simplicialKernelMap`, `IsResolution`.
  - Section 3 (Proposition 3.1, Equation (3)):
    `mooreChain`, `mooreCycle`, `mooreBoundary`, `MooreHomotopy`, `gammaHom`, `hornFill`,
    `range_gammaHom_inf_simplicialKernelRange`, `simplicialKernel_eq_gammaHom_mul_range`,
    `keuneEquiv`, `keuneMulEquiv`, `keuneEquiv_naturality`,
    `surjective_simplicialKernelMap_iff_subsingleton_mooreHomotopy`,
    `isClosed_simplicialKernelRange_of_compactSpace`.
-/

public section

open CategoryTheory Simplicial Opposite

namespace Papers.arxiv_2609_21513

universe u

section MatchingAndKernels

variable (Y : SimplicialObject.Augmented GrpCat.{u})

/-- The degree-`0` augmentation morphism `ε : Y _⦋0⦌ ⟶ Y.right`. -/
@[expose]
def augHom : Y.left _⦋0⦌ ⟶ Y.right :=
  Y.hom.app (op ⦋0⦌)

lemma augHom_def : augHom Y = Y.hom.app (op ⦋0⦌) := rfl

@[simp]
lemma augHom_δ_zero (x : Y.left _⦋1⦌) :
    augHom Y (Y.left.δ (0 : Fin 2) x) = augHom Y (Y.left.δ (1 : Fin 2) x) := by
  have h0 := Y.hom.naturality (SimplexCategory.δ (0 : Fin 2)).op
  have h1 := Y.hom.naturality (SimplexCategory.δ (1 : Fin 2)).op
  have h0x := DFunLike.congr_fun (congrArg GrpCat.Hom.hom h0) x
  have h1x := DFunLike.congr_fun (congrArg GrpCat.Hom.hom h1) x
  exact h0x.trans h1x.symm

/-- For `m : ℕ`, the subgroup of `(m + 2)`-tuples `(y_0, …, y_{m+1}) ∈ (Y _⦋m⦌)^{m+2}` satisfying
the matching compatibility equations (`ε(y_0) = ε(y_1)` for `m = 0`, and `d_i y_j = d_{j-1} y_i`
for `i < j` when `m ≥ 1`). This realizes `M_{m+1} Y = Z_m Y`. -/
@[expose]
def fullMatchingSubgroup : (m : ℕ) → Subgroup (Fin (m + 2) → Y.left _⦋m⦌)
  | 0 =>
    { carrier := { y | augHom Y (y 0) = augHom Y (y 1) }
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Pi.mul_apply, map_mul] at ha hb ⊢
        rw [ha, hb]
      one_mem' := by simp
      inv_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, Pi.inv_apply, map_inv] at ha ⊢
        rw [ha] }
  | k + 1 =>
    { carrier := { y | ∀ (i j : Fin (k + 3)) (hij : i < j),
        Y.left.δ ⟨i.val, by omega⟩ (y j) = Y.left.δ ⟨j.val - 1, by omega⟩ (y i) }
      mul_mem' := fun {a b} ha hb i j hij ↦ by
        simp only [Set.mem_ofPred_eq, Pi.mul_apply, map_mul] at ha hb ⊢
        rw [ha i j hij, hb i j hij]
      one_mem' := fun _ _ _ ↦ by simp
      inv_mem' := fun {a} ha i j hij ↦ by
        simp only [Set.mem_ofPred_eq, Pi.inv_apply, map_inv] at ha ⊢
        rw [ha i j hij] }

/-- Every `(m + 1)`-simplex `x : Y _⦋m + 1⦌` has compatible faces `(d_0 x, …, d_{m+1} x)` in
`fullMatchingSubgroup Y m`. -/
lemma faces_mem_fullMatchingSubgroup :
    ∀ (m : ℕ) (x : Y.left _⦋m + 1⦌),
      (fun i : Fin (m + 2) ↦ Y.left.δ i x) ∈ fullMatchingSubgroup Y m
  | 0, x => augHom_δ_zero Y x
  | k + 1, x => by
    intro i j hij
    let i' : Fin (k + 2) := ⟨i.val, by omega⟩
    let j' : Fin (k + 2) := ⟨j.val - 1, by omega⟩
    have hij' : i' ≤ j' := by
      simp only [Fin.le_iff_val_le_val, i', j']
      have := Fin.lt_def.mp hij
      omega
    have hj_eq : j'.succ = j := by
      ext
      simp only [Fin.val_succ, j']
      have := Fin.lt_def.mp hij
      omega
    have hi_eq : i'.castSucc = i := rfl
    have hsim := Y.left.δ_comp_δ (n := k) hij'
    have hsimx := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hsim) x
    simpa only [GrpCat.comp_apply, hj_eq, hi_eq] using hsimx

/-- The full matching object `M_n Y` for `n : ℕ`: `M_0 Y = H` and `M_{m+1} Y` is the group of
compatible `(m + 2)`-tuples of `m`-simplices. -/
@[expose]
def fullMatchingObj : ℕ → GrpCat.{u}
  | 0 => Y.right
  | m + 1 => GrpCat.of (fullMatchingSubgroup Y m)

/-- The matching map `b_n : Y _⦋n⦌ ⟶ M_n Y` (`b_0 = ε`, `b_{m+1} = (d_0, …, d_{m+1})`). -/
@[expose]
def matchingMap : (n : ℕ) → (Y.left _⦋n⦌ ⟶ fullMatchingObj Y n)
  | 0 => augHom Y
  | m + 1 =>
    GrpCat.ofHom
      { toFun := fun x ↦ ⟨fun i ↦ Y.left.δ i x, faces_mem_fullMatchingSubgroup Y m x⟩
        map_one' := Subtype.ext (funext fun i ↦ by simp)
        map_mul' := fun x y ↦ Subtype.ext (funext fun i ↦ by simp) }

/-- The simplicial kernel `Z_n Y = M_{n+1} Y` for `n : ℕ` (with `Z_{-1} Y = M_0 Y = H`). -/
abbrev simplicialKernelObj (n : ℕ) : GrpCat.{u} :=
  fullMatchingObj Y (n + 1)

/-- The simplicial kernel boundary `d^{(n)} = b_{n+1} : Y _⦋n + 1⦌ ⟶ Z_n Y` (`n ≥ 0`). -/
abbrev simplicialKernelMap (n : ℕ) : Y.left _⦋n + 1⦌ ⟶ simplicialKernelObj Y n :=
  matchingMap Y (n + 1)

/-- An augmented simplicial group `Y_• → H` is a **resolution** if `b_0 : Y_0 → H` and every
simplicial kernel boundary `d^{(n)} : Y_{n+1} → Z_n Y` (`n ≥ 0`) are surjective. -/
@[expose]
def IsResolution : Prop :=
  Function.Surjective (augHom Y) ∧ ∀ n : ℕ, Function.Surjective (simplicialKernelMap Y n)

/-- Functoriality of `fullMatchingObj` along a morphism `f : X ⟶ Y` of augmented simplicial
groups. -/
def mapFullMatchingObj {X Y : SimplicialObject.Augmented GrpCat.{u}} (f : X ⟶ Y) :
    (n : ℕ) → (fullMatchingObj X n ⟶ fullMatchingObj Y n)
  | 0 => f.right
  | 0 + 1 =>
    GrpCat.ofHom
      { toFun := fun x ↦
          ⟨fun i ↦ f.left.app (op ⦋0⦌) (x.1 i), by
            have h0 := DFunLike.congr_fun
              (congrArg GrpCat.Hom.hom (SimplicialObject.Augmented.w₀ f)) (x.1 0)
            have h1 := DFunLike.congr_fun
              (congrArg GrpCat.Hom.hom (SimplicialObject.Augmented.w₀ f)) (x.1 1)
            change (f.left.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌)) (x.1 0) =
              (f.left.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌)) (x.1 1)
            rw [h0, h1]
            exact congrArg f.right x.2⟩
        map_one' := Subtype.ext (funext fun i ↦ by simp)
        map_mul' := fun a b ↦ Subtype.ext (funext fun i ↦ by
          change f.left.app (op ⦋0⦌) (a.1 i * b.1 i) =
            f.left.app (op ⦋0⦌) (a.1 i) * f.left.app (op ⦋0⦌) (b.1 i)
          exact map_mul _ _ _) }
  | (k + 1) + 1 =>
    GrpCat.ofHom
      { toFun := fun x ↦
          ⟨fun i ↦ f.left.app (op ⦋k + 1⦌) (x.1 i), fun i j hij ↦ by
            have hdi := DFunLike.congr_fun
              (congrArg GrpCat.Hom.hom
                (SimplicialObject.δ_naturality f.left ⟨i.val, by omega⟩)) (x.1 j)
            have hdj := DFunLike.congr_fun
              (congrArg GrpCat.Hom.hom
                (SimplicialObject.δ_naturality f.left ⟨j.val - 1, by omega⟩)) (x.1 i)
            rw [GrpCat.comp_apply, GrpCat.comp_apply] at hdi hdj
            rw [← hdi, ← hdj, x.2 i j hij]⟩
        map_one' := Subtype.ext (funext fun i ↦ by simp)
        map_mul' := fun a b ↦ Subtype.ext (funext fun i ↦ by
          change f.left.app (op ⦋k + 1⦌) (a.1 i * b.1 i) =
            f.left.app (op ⦋k + 1⦌) (a.1 i) * f.left.app (op ⦋k + 1⦌) (b.1 i)
          exact map_mul _ _ _) }

lemma matchingMap_naturality {X Y : SimplicialObject.Augmented GrpCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    f.left.app (op ⦋n⦌) ≫ matchingMap Y n = matchingMap X n ≫ mapFullMatchingObj f n := by
  cases n with
  | zero =>
    change f.left.app (op ⦋0⦌) ≫ Y.hom.app (op ⦋0⦌) = X.hom.app (op ⦋0⦌) ≫ f.right
    exact SimplicialObject.Augmented.w₀ f
  | succ m =>
    cases m with
    | zero =>
      apply GrpCat.hom_ext
      ext x : 1
      apply Subtype.ext
      funext i
      change (Y.left.δ i) (f.left.app (op ⦋1⦌) x) = f.left.app (op ⦋0⦌) ((X.left.δ i) x)
      have hnat := DFunLike.congr_fun
        (congrArg GrpCat.Hom.hom (SimplicialObject.δ_naturality f.left i)) x
      rw [GrpCat.comp_apply, GrpCat.comp_apply] at hnat
      exact hnat.symm
    | succ k =>
      apply GrpCat.hom_ext
      ext x : 1
      apply Subtype.ext
      funext i
      change (Y.left.δ i) (f.left.app (op ⦋k + 2⦌) x) = f.left.app (op ⦋k + 1⦌) ((X.left.δ i) x)
      have hnat := DFunLike.congr_fun
        (congrArg GrpCat.Hom.hom (SimplicialObject.δ_naturality f.left i)) x
      rw [GrpCat.comp_apply, GrpCat.comp_apply] at hnat
      exact hnat.symm

end MatchingAndKernels

section MooreAndKeune

variable (Y : SimplicialObject.Augmented GrpCat.{u})

/-- The normalized Moore chain subgroup `N_{m+1} Y = ⋂_{i=0}^{m} ker d_i ≤ Y _⦋m + 1⦌`
for `m ≥ 0`. -/
@[expose]
def mooreChain (m : ℕ) : Subgroup (Y.left _⦋m + 1⦌) :=
  ⨅ i : Fin (m + 1), (Y.left.δ i.castSucc).hom.ker

lemma mem_mooreChain_iff {m : ℕ} {x : Y.left _⦋m + 1⦌} :
    x ∈ mooreChain Y m ↔ ∀ i : Fin (m + 1), Y.left.δ i.castSucc x = 1 := by
  simp [mooreChain, Subgroup.mem_iInf]

/-- The augmented Moore cycle subgroup `C_n Y ≤ Y _⦋n⦌` (`C_0 Y = ker ε`,
`C_n Y = ⋂_{i=0}^n ker d_i` for `n ≥ 1`). -/
@[expose]
def mooreCycle : (n : ℕ) → Subgroup (Y.left _⦋n⦌)
  | 0 => (augHom Y).hom.ker
  | m + 1 => ⨅ i : Fin (m + 2), (Y.left.δ i).hom.ker

lemma mem_mooreCycle_zero_iff {x : Y.left _⦋0⦌} :
    x ∈ mooreCycle Y 0 ↔ augHom Y x = 1 :=
  Iff.rfl

lemma mem_mooreCycle_succ_iff {m : ℕ} {x : Y.left _⦋m + 1⦌} :
    x ∈ mooreCycle Y (m + 1) ↔ ∀ i : Fin (m + 2), Y.left.δ i x = 1 := by
  simp [mooreCycle, Subgroup.mem_iInf]

/-- For `x ∈ N_{n+1} Y`, the last face `d_{n+1} x` belongs to `C_n Y`. -/
lemma δ_last_mem_mooreCycle (n : ℕ) {x : Y.left _⦋n + 1⦌} (hx : x ∈ mooreChain Y n) :
    Y.left.δ (Fin.last (n + 1)) x ∈ mooreCycle Y n := by
  rw [mem_mooreChain_iff] at hx
  cases n with
  | zero =>
    rw [mem_mooreCycle_zero_iff]
    have hx0 : Y.left.δ (0 : Fin 2) x = 1 := hx 0
    change augHom Y (Y.left.δ (1 : Fin 2) x) = 1
    rw [← augHom_δ_zero Y x, hx0, map_one]
  | succ m =>
    rw [mem_mooreCycle_succ_iff]
    intro i
    have hsim := Y.left.δ_comp_δ (n := m) (Fin.le_last i)
    have hsimx := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hsim) x
    rw [GrpCat.comp_apply, GrpCat.comp_apply, Fin.succ_last] at hsimx
    have hxi : Y.left.δ i.castSucc x = 1 := hx ⟨i.val, i.isLt⟩
    rw [hsimx, hxi, map_one]

/-- The Moore boundary subgroup `B_n Y = d_{n+1}(N_{n+1} Y) ≤ C_n Y`. -/
@[expose]
def mooreBoundary (n : ℕ) : Subgroup (mooreCycle Y n) :=
  ((mooreChain Y n).map (Y.left.δ (Fin.last (n + 1))).hom).subgroupOf (mooreCycle Y n)

lemma mem_mooreBoundary_iff (n : ℕ) (c : mooreCycle Y n) :
    c ∈ mooreBoundary Y n ↔ ∃ x ∈ mooreChain Y n, Y.left.δ (Fin.last (n + 1)) x = c.1 := by
  simp [mooreBoundary, Subgroup.mem_subgroupOf, Subgroup.mem_map]

/-- `N_{m+1} Y` is normal in `Y _⦋m + 1⦌`. -/
instance mooreChain_normal (m : ℕ) : (mooreChain Y m).Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ MonoidHom.normal_ker _

/-- `B_n Y` is a normal subgroup of `C_n Y`. -/
instance mooreBoundary_normal (n : ℕ) : (mooreBoundary Y n).Normal where
  conj_mem c hc g := by
    rw [mem_mooreBoundary_iff] at hc ⊢
    obtain ⟨x, hx, hdx⟩ := hc
    let y : Y.left _⦋n + 1⦌ := Y.left.σ (Fin.last n) g.1
    have hdy : Y.left.δ (Fin.last (n + 1)) y = g.1 := by
      have hsim := Y.left.δ_comp_σ_succ (n := n) (i := Fin.last n)
      exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom hsim) g.1
    refine ⟨y * x * y⁻¹, (mooreChain_normal Y n).conj_mem x hx y, ?_⟩
    simp only [map_mul, map_inv, hdy, hdx]
    rfl

/-- The `n`-th homotopy group `π_n(Y_• → H) = C_n Y / B_n Y` of the augmented Moore complex. -/
abbrev MooreHomotopy (n : ℕ) : Type u :=
  mooreCycle Y n ⧸ mooreBoundary Y n

/-- The canonical embedding `γ_n : C_n Y →* Z_n Y` sending `c ↦ (1, …, 1, c)`. -/
@[expose]
def gammaHom (n : ℕ) : mooreCycle Y n →* simplicialKernelObj Y n where
  toFun c :=
    ⟨fun i : Fin (n + 2) ↦ if i = Fin.last (n + 1) then c.1 else 1, by
      cases n with
      | zero =>
        have hc0 : augHom Y c.1 = 1 := c.2
        change augHom Y (if (0 : Fin 2) = 1 then c.1 else 1) =
          augHom Y (if (1 : Fin 2) = 1 then c.1 else 1)
        simp [hc0]
      | succ m =>
        intro i j hij
        by_cases hj : j = Fin.last (m + 2)
        · have hi_ne : i ≠ Fin.last (m + 2) := Fin.ne_of_lt (hj ▸ hij)
          have hc := (mem_mooreCycle_succ_iff Y).mp c.2 ⟨i.val, by omega⟩
          simp [hj, hi_ne, hc]
        · have hi_ne : i ≠ Fin.last (m + 2) := fun hi ↦
            not_lt_of_ge (Fin.le_last j) (hi ▸ hij)
          simp [hi_ne, hj]⟩
  map_one' := Subtype.ext (funext fun i ↦ by
    change (if i = Fin.last (n + 1) then (1 : Y.left _⦋n⦌) else 1) = 1
    split_ifs <;> rfl)
  map_mul' c₁ c₂ := Subtype.ext (funext fun i ↦ by
    change (if i = Fin.last (n + 1) then (c₁ * c₂).1 else (1 : Y.left _⦋n⦌)) =
      (if i = Fin.last (n + 1) then c₁.1 else 1) * (if i = Fin.last (n + 1) then c₂.1 else 1)
    split_ifs <;> simp)

@[simp]
lemma gammaHom_apply (n : ℕ) (c : mooreCycle Y n) (i : Fin (n + 2)) :
    ((gammaHom Y n c : fullMatchingSubgroup Y n).1 i) =
      if i = Fin.last (n + 1) then c.1 else 1 := rfl

lemma gammaHom_injective (n : ℕ) : Function.Injective (gammaHom Y n) := by
  intro c₁ c₂ h
  ext
  have hlast := congrFun (congrArg Subtype.val h) (Fin.last (n + 1))
  simpa using hlast

/-- The image subgroup `D_n Y = im d^{(n)} ≤ Z_n Y`. -/
@[expose]
def simplicialKernelRange (n : ℕ) : Subgroup (simplicialKernelObj Y n) :=
  (simplicialKernelMap Y n).hom.range

/-- **First coset comparison identity (Equation (3)):**
`γ_n(C_n Y) ∩ D_n Y = γ_n(B_n Y)`. -/
theorem range_gammaHom_inf_simplicialKernelRange (n : ℕ) :
    (gammaHom Y n).range ⊓ simplicialKernelRange Y n = (mooreBoundary Y n).map (gammaHom Y n) := by
  ext z
  simp only [Subgroup.mem_inf, MonoidHom.mem_range, simplicialKernelRange,
    Subgroup.mem_map, mem_mooreBoundary_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨c, rfl⟩, ⟨x, hx⟩⟩
    have hx_chain : x ∈ mooreChain Y n := by
      rw [mem_mooreChain_iff]
      intro i
      have hi := congrFun (congrArg Subtype.val hx) i.castSucc
      have hne : i.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last i
      change Y.left.δ i.castSucc x = (gammaHom Y n c : fullMatchingSubgroup Y n).1 i.castSucc at hi
      simpa [hne] using hi
    have hx_last : Y.left.δ (Fin.last (n + 1)) x = c.1 := by
      have hlast := congrFun (congrArg Subtype.val hx) (Fin.last (n + 1))
      change Y.left.δ (Fin.last (n + 1)) x =
        (gammaHom Y n c : fullMatchingSubgroup Y n).1 (Fin.last (n + 1)) at hlast
      simpa using hlast
    exact ⟨c, ⟨x, hx_chain, hx_last⟩, rfl⟩
  · rintro ⟨c, ⟨x, hx_chain, hx_last⟩, rfl⟩
    refine ⟨⟨c, rfl⟩, ⟨x, ?_⟩⟩
    apply Subtype.ext
    funext i
    change Y.left.δ i x = (gammaHom Y n c : fullMatchingSubgroup Y n).1 i
    by_cases hi : i = Fin.last (n + 1)
    · simp [hi, hx_last]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      have hj := (mem_mooreChain_iff Y).mp hx_chain j
      simpa [hi] using hj

/-- Inductive step of the finite horn-filling recursion `x^{(0)}, …, x^{(n+1)}`:
given `z ∈ Z_n Y`, `hornFillAux Y n z k` constructs `x^{(k)} ∈ Y _⦋n + 1⦌` for `k ≤ n + 1`
matching `z_0, …, z_{k-1}`. -/
def hornFillAux (n : ℕ) (z : simplicialKernelObj Y n) : (k : ℕ) → Y.left _⦋n + 1⦌
  | 0 => 1
  | k + 1 =>
    if hk : k < n + 1 then
      let prev := hornFillAux n z k
      let idx : Fin (n + 1) := ⟨k, hk⟩
      Y.left.σ idx ((z : fullMatchingSubgroup Y n).1 idx.castSucc *
        (Y.left.δ idx.castSucc prev)⁻¹) * prev
    else
      hornFillAux n z k

/-- The horn-filling element `x = x^{(n+1)} ∈ Y _⦋n + 1⦌` for `z ∈ Z_n Y`. -/
def hornFill (n : ℕ) (z : simplicialKernelObj Y n) : Y.left _⦋n + 1⦌ :=
  hornFillAux Y n z (n + 1)

/-- Each step `x^{(k)}` in `hornFillAux` satisfies `d_i x^{(k)} = z_i` for all `i < k`
(`k ≤ n + 1`). -/
lemma δ_hornFillAux (n : ℕ) (z : simplicialKernelObj Y n) :
    ∀ (k : ℕ), k ≤ n + 1 → ∀ (i : Fin (n + 2)), i.val < k →
      Y.left.δ i (hornFillAux Y n z k) = (z : fullMatchingSubgroup Y n).1 i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, hi => by
    have hk_lt : k < n + 1 := by omega
    have hstep : hornFillAux Y n z (k + 1) =
        Y.left.σ ⟨k, hk_lt⟩ ((z : fullMatchingSubgroup Y n).1 (⟨k, hk_lt⟩ : Fin (n + 1)).castSucc *
          (Y.left.δ (⟨k, hk_lt⟩ : Fin (n + 1)).castSucc (hornFillAux Y n z k))⁻¹) *
          hornFillAux Y n z k := by
      conv_lhs => unfold hornFillAux
      split_ifs
      rfl
    rw [hstep, map_mul]
    let idx : Fin (n + 1) := ⟨k, hk_lt⟩
    let prev := hornFillAux Y n z k
    let u := (z : fullMatchingSubgroup Y n).1 idx.castSucc * (Y.left.δ idx.castSucc prev)⁻¹
    by_cases hik : i.val = k
    · have hi_eq : i = idx.castSucc := Fin.ext hik
      subst hi_eq
      have hsim := Y.left.δ_comp_σ_self (n := n) (i := idx)
      have hsimu := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hsim) u
      rw [GrpCat.comp_apply, GrpCat.id_apply] at hsimu
      change Y.left.δ idx.castSucc (Y.left.σ idx u) * Y.left.δ idx.castSucc prev =
        (z : fullMatchingSubgroup Y n).1 idx.castSucc
      rw [hsimu]
      simp [u]
    · have hi_lt_k : i.val < k := by omega
      have ih_i := δ_hornFillAux n z k (by omega) i hi_lt_k
      rw [ih_i]
      suffices hvanish : Y.left.δ i (Y.left.σ idx u) = 1 by rw [hvanish, one_mul]
      cases n with
      | zero => omega
      | succ m =>
        let j : Fin (m + 1) := ⟨k - 1, by omega⟩
        let i' : Fin (m + 2) := ⟨i.val, by omega⟩
        have hj_succ : j.succ = idx := by ext; simp [j, idx]; omega
        have hi'_cast : i'.castSucc = i := by ext; rfl
        have hle : i' ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (by simp [i', j]; omega)
        have hsim := Y.left.δ_comp_σ_of_le (n := m) hle
        have hsimu := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hsim) u
        rw [GrpCat.comp_apply, GrpCat.comp_apply] at hsimu
        change Y.left.δ i (Y.left.σ idx u) = 1
        rw [← hj_succ, ← hi'_cast, hsimu]
        have hδu : Y.left.δ i' u = 1 := by
          simp only [u, map_mul, map_inv]
          have h_prev_i := δ_hornFillAux (m + 1) z k (by omega) i'.castSucc hi_lt_k
          have h_match : Y.left.δ i' ((z : fullMatchingSubgroup Y (m + 1)).1 idx.castSucc) =
              Y.left.δ j.castSucc ((z : fullMatchingSubgroup Y (m + 1)).1 i'.castSucc) :=
            z.2 i'.castSucc idx.castSucc (Fin.lt_def.mpr hi_lt_k)
          have h_comm : Y.left.δ i' (Y.left.δ idx.castSucc prev) =
              Y.left.δ j.castSucc (Y.left.δ i'.castSucc prev) := by
            have hij' : i' ≤ j.castSucc := hle
            have hj'_succ : j.castSucc.succ = idx.castSucc := by ext; simp [j, idx]; omega
            have hsim3 := Y.left.δ_comp_δ (n := m) hij'
            have hsim3x := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hsim3) prev
            rw [GrpCat.comp_apply, GrpCat.comp_apply] at hsim3x
            simpa only [hj'_succ] using hsim3x
          rw [h_match, h_comm, h_prev_i, mul_inv_cancel]
        rw [hδu]
        exact (Y.left.σ j).hom.map_one

/-- The horn-filling element `x = hornFill Y n z` matches `z_0, …, z_n`. -/
lemma δ_hornFill (n : ℕ) (z : simplicialKernelObj Y n) (i : Fin (n + 1)) :
    Y.left.δ i.castSucc (hornFill Y n z) = (z : fullMatchingSubgroup Y n).1 i.castSucc :=
  δ_hornFillAux Y n z (n + 1) le_rfl i.castSucc i.isLt

/-- The residual `c = z_{n+1} * (d_{n+1} x)^{-1}` belongs to `C_n Y`. -/
lemma hornFill_residual_mem_mooreCycle (n : ℕ) (z : simplicialKernelObj Y n) :
    (z : fullMatchingSubgroup Y n).1 (Fin.last (n + 1)) *
      (Y.left.δ (Fin.last (n + 1)) (hornFill Y n z))⁻¹ ∈ mooreCycle Y n := by
  let x := hornFill Y n z
  cases n with
  | zero =>
    rw [mem_mooreCycle_zero_iff, map_mul, map_inv]
    have h0 : Y.left.δ (0 : Fin 2) x = (z : fullMatchingSubgroup Y 0).1 0 := δ_hornFill Y 0 z 0
    have haug : augHom Y ((z : fullMatchingSubgroup Y 0).1 0) =
        augHom Y ((z : fullMatchingSubgroup Y 0).1 1) := z.2
    change augHom Y ((z : fullMatchingSubgroup Y 0).1 1) *
      (augHom Y (Y.left.δ (1 : Fin 2) x))⁻¹ = 1
    rw [← haug, ← h0, augHom_δ_zero Y x, mul_inv_cancel]
  | succ m =>
    rw [mem_mooreCycle_succ_iff]
    intro i
    rw [map_mul, map_inv]
    have h_match : Y.left.δ i ((z : fullMatchingSubgroup Y (m + 1)).1 (Fin.last (m + 2))) =
        Y.left.δ (Fin.last (m + 1)) ((z : fullMatchingSubgroup Y (m + 1)).1 i.castSucc) :=
      z.2 i.castSucc (Fin.last (m + 2)) (Fin.castSucc_lt_last i)
    have h_sim : Y.left.δ i (Y.left.δ (Fin.last (m + 2)) x) =
        Y.left.δ (Fin.last (m + 1)) (Y.left.δ i.castSucc x) := by
      have hsim := Y.left.δ_comp_δ (n := m) (Fin.le_last i)
      have hsimx := DFunLike.congr_fun (congrArg GrpCat.Hom.hom hsim) x
      rw [GrpCat.comp_apply, GrpCat.comp_apply] at hsimx
      exact hsimx
    rw [h_match, h_sim, δ_hornFill Y (m + 1) z i, mul_inv_cancel]

/-- **Second coset comparison identity (Equation (3)):**
`Z_n Y = γ_n(C_n Y) D_n Y`. -/
theorem simplicialKernel_eq_gammaHom_mul_range (n : ℕ) (z : simplicialKernelObj Y n) :
    ∃ (c : mooreCycle Y n) (d : simplicialKernelObj Y n),
      d ∈ simplicialKernelRange Y n ∧ z = gammaHom Y n c * d := by
  let x := hornFill Y n z
  let c : mooreCycle Y n :=
    ⟨(z : fullMatchingSubgroup Y n).1 (Fin.last (n + 1)) *
      (Y.left.δ (Fin.last (n + 1)) x)⁻¹,
      hornFill_residual_mem_mooreCycle Y n z⟩
  refine ⟨c, simplicialKernelMap Y n x, ⟨x, rfl⟩, ?_⟩
  apply Subtype.ext
  funext i
  change (z : fullMatchingSubgroup Y n).1 i =
    (gammaHom Y n c : fullMatchingSubgroup Y n).1 i * Y.left.δ i x
  by_cases hi : i = Fin.last (n + 1)
  · simp [hi, c]
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    have hj := δ_hornFill Y n z j
    simp [hi, x, hj]

/-- The setoid of left cosets `z D_n Y` of `D_n Y = im d^{(n)}` in `Z_n Y`. -/
@[expose]
def simplicialKernelCosetSetoid (n : ℕ) : Setoid (simplicialKernelObj Y n) :=
  QuotientGroup.leftRel (simplicialKernelRange Y n)

lemma simplicialKernelCosetSetoid_iff (n : ℕ) (z₁ z₂ : simplicialKernelObj Y n) :
    (simplicialKernelCosetSetoid Y n).r z₁ z₂ ↔ z₁⁻¹ * z₂ ∈ simplicialKernelRange Y n :=
  QuotientGroup.leftRel_apply

/-- The set of left cosets `Z_n Y / im d^{(n)}` with distinguished basepoint `D_n Y`. -/
abbrev SimplicialKernelQuotient (n : ℕ) : Type u :=
  Quotient (simplicialKernelCosetSetoid Y n)

/-- The canonical left-coset projection `Z_n Y → Z_n Y / im d^{(n)}`. -/
@[expose]
def simplicialKernelQuotientMk (n : ℕ) (z : simplicialKernelObj Y n) :
    SimplicialKernelQuotient Y n :=
  @Quotient.mk (simplicialKernelObj Y n) (simplicialKernelCosetSetoid Y n) z

instance instOneSimplicialKernelQuotient (n : ℕ) : One (SimplicialKernelQuotient Y n) where
  one := simplicialKernelQuotientMk Y n 1

/-- Keune's map `c B_n Y ↦ γ_n(c) D_n Y` from `π_n(Y_• → H)` to `Z_n Y / im d^{(n)}`. -/
@[expose]
def keuneToQuotient (n : ℕ) : MooreHomotopy Y n → SimplicialKernelQuotient Y n :=
  Quotient.lift (fun c ↦ simplicialKernelQuotientMk Y n (gammaHom Y n c)) fun c₁ c₂ hrel ↦ by
    apply @Quotient.sound _ (simplicialKernelCosetSetoid Y n)
    change (QuotientGroup.leftRel (mooreBoundary Y n)).r c₁ c₂ at hrel
    have hrel' : c₁⁻¹ * c₂ ∈ mooreBoundary Y n := QuotientGroup.leftRel_apply.mp hrel
    change (simplicialKernelCosetSetoid Y n).r _ _
    rw [simplicialKernelCosetSetoid_iff]
    have hmem : gammaHom Y n (c₁⁻¹ * c₂) ∈ (mooreBoundary Y n).map (gammaHom Y n) :=
      ⟨c₁⁻¹ * c₂, hrel', rfl⟩
    rw [← range_gammaHom_inf_simplicialKernelRange Y n] at hmem
    simpa [map_mul, map_inv] using hmem.2

/-- **Keune's bijection (Proposition 3.1):**
for every `n ≥ 0`, `c B_n Y ↦ γ_n(c) D_n Y` is a bijection
`π_n(Y_• → H) ≃ Z_n Y / im d^{(n)}`. -/
@[expose]
noncomputable def keuneEquiv (n : ℕ) : MooreHomotopy Y n ≃ SimplicialKernelQuotient Y n where
  toFun := keuneToQuotient Y n
  invFun q :=
    @Quotient.liftOn (simplicialKernelObj Y n) (MooreHomotopy Y n)
      (simplicialKernelCosetSetoid Y n) q
      (fun z ↦ QuotientGroup.mk (simplicialKernel_eq_gammaHom_mul_range Y n z).choose)
      fun z₁ z₂ hrel ↦ by
        change (simplicialKernelCosetSetoid Y n).r z₁ z₂ at hrel
        have hrel' : z₁⁻¹ * z₂ ∈ simplicialKernelRange Y n :=
          (simplicialKernelCosetSetoid_iff Y n z₁ z₂).mp hrel
        set c₁ := (simplicialKernel_eq_gammaHom_mul_range Y n z₁).choose
        set c₂ := (simplicialKernel_eq_gammaHom_mul_range Y n z₂).choose
        obtain ⟨d₁, hd₁, hz₁⟩ :=
          (simplicialKernel_eq_gammaHom_mul_range Y n z₁).choose_spec
        obtain ⟨d₂, hd₂, hz₂⟩ :=
          (simplicialKernel_eq_gammaHom_mul_range Y n z₂).choose_spec
        have hz₁' : z₁ = gammaHom Y n c₁ * d₁ := hz₁
        have hz₂' : z₂ = gammaHom Y n c₂ * d₂ := hz₂
        apply Quotient.sound
        change (QuotientGroup.leftRel (mooreBoundary Y n)).r c₁ c₂
        rw [QuotientGroup.leftRel_apply]
        have hprod : gammaHom Y n (c₁⁻¹ * c₂) = d₁ * (z₁⁻¹ * z₂) * d₂⁻¹ := by
          rw [map_mul, map_inv, hz₁', hz₂']
          group
        have hmemD : gammaHom Y n (c₁⁻¹ * c₂) ∈ simplicialKernelRange Y n := by
          rw [hprod]
          exact mul_mem (mul_mem hd₁ hrel') (inv_mem hd₂)
        have hmemB : gammaHom Y n (c₁⁻¹ * c₂) ∈ (mooreBoundary Y n).map (gammaHom Y n) := by
          rw [← range_gammaHom_inf_simplicialKernelRange Y n]
          exact ⟨⟨c₁⁻¹ * c₂, rfl⟩, hmemD⟩
        obtain ⟨b, hb, hgb⟩ := hmemB
        rwa [← gammaHom_injective Y n hgb]
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H c =>
      set z := gammaHom Y n c
      set c' := (simplicialKernel_eq_gammaHom_mul_range Y n z).choose
      obtain ⟨d, hd, hcd⟩ :=
        (simplicialKernel_eq_gammaHom_mul_range Y n z).choose_spec
      have hcd' : z = gammaHom Y n c' * d := hcd
      change QuotientGroup.mk c' = QuotientGroup.mk c
      apply Quotient.sound
      change (QuotientGroup.leftRel (mooreBoundary Y n)).r c' c
      rw [QuotientGroup.leftRel_apply]
      have hprod : gammaHom Y n (c'⁻¹ * c) = d := by
        rw [map_mul, map_inv]
        change (gammaHom Y n c')⁻¹ * z = d
        rw [hcd']
        group
      have hmemB : gammaHom Y n (c'⁻¹ * c) ∈ (mooreBoundary Y n).map (gammaHom Y n) := by
        rw [← range_gammaHom_inf_simplicialKernelRange Y n]
        exact ⟨⟨c'⁻¹ * c, rfl⟩, hprod ▸ hd⟩
      obtain ⟨b, hb, hgb⟩ := hmemB
      rwa [← gammaHom_injective Y n hgb]
  right_inv q := by
    let _ := simplicialKernelCosetSetoid Y n
    induction q using Quotient.inductionOn' with
    | h z =>
      set c := (simplicialKernel_eq_gammaHom_mul_range Y n z).choose
      change simplicialKernelQuotientMk Y n (gammaHom Y n c) =
        simplicialKernelQuotientMk Y n z
      obtain ⟨d, hd, hzd⟩ :=
        (simplicialKernel_eq_gammaHom_mul_range Y n z).choose_spec
      have hzd' : z = gammaHom Y n c * d := hzd
      apply @Quotient.sound _ (simplicialKernelCosetSetoid Y n)
      change (simplicialKernelCosetSetoid Y n).r _ _
      rw [simplicialKernelCosetSetoid_iff, hzd']
      have hinv : (gammaHom Y n c)⁻¹ * (gammaHom Y n c * d) = d := by group
      rw [hinv]
      exact hd

/-- Transported multiplication on `Z_n Y / im d^{(n)}`. -/
@[instance_reducible]
noncomputable def instMulSimplicialKernelQuotient (n : ℕ) :
    Mul (SimplicialKernelQuotient Y n) where
  mul a b := keuneEquiv Y n ((keuneEquiv Y n).symm a * (keuneEquiv Y n).symm b)

/-- The group structure on `Z_n Y / im d^{(n)}` transported from `π_n(Y_• → H)` along
`keuneEquiv Y n` (`(γ_n(c) D_n Y) ⋆ (γ_n(c') D_n Y) = γ_n(c c') D_n Y`). -/
@[instance_reducible]
noncomputable def instGroupSimplicialKernelQuotient (n : ℕ) :
    Group (SimplicialKernelQuotient Y n) :=
  let _ : Mul (SimplicialKernelQuotient Y n) := instMulSimplicialKernelQuotient Y n
  let _ : One (SimplicialKernelQuotient Y n) := ⟨keuneEquiv Y n 1⟩
  let _ : Inv (SimplicialKernelQuotient Y n) := ⟨fun a ↦ keuneEquiv Y n ((keuneEquiv Y n).symm a)⁻¹⟩
  { mul := (· * ·)
    one := 1
    inv := (·⁻¹)
    npow := npowRec
    zpow := zpowRec
    mul_assoc a b c := by
      change keuneEquiv Y n
        ((keuneEquiv Y n).symm
          (keuneEquiv Y n ((keuneEquiv Y n).symm a * (keuneEquiv Y n).symm b)) *
          (keuneEquiv Y n).symm c) =
        keuneEquiv Y n
          ((keuneEquiv Y n).symm a *
            (keuneEquiv Y n).symm
              (keuneEquiv Y n ((keuneEquiv Y n).symm b * (keuneEquiv Y n).symm c)))
      simp [mul_assoc]
    one_mul a := by
      change keuneEquiv Y n ((keuneEquiv Y n).symm (keuneEquiv Y n 1) * (keuneEquiv Y n).symm a) = a
      simp
    mul_one a := by
      change keuneEquiv Y n ((keuneEquiv Y n).symm a * (keuneEquiv Y n).symm (keuneEquiv Y n 1)) = a
      simp
    inv_mul_cancel a := by
      change keuneEquiv Y n
        ((keuneEquiv Y n).symm (keuneEquiv Y n ((keuneEquiv Y n).symm a)⁻¹) *
          (keuneEquiv Y n).symm a) = keuneEquiv Y n 1
      simp }

/-- **Keune's natural group isomorphism (Proposition 3.1):**
`π_n(Y_• → H) ≃* Z_n Y / im d^{(n)}`. -/
noncomputable def keuneMulEquiv (n : ℕ) :
    @MulEquiv (MooreHomotopy Y n) (SimplicialKernelQuotient Y n) _
      (instMulSimplicialKernelQuotient Y n) :=
  let _ := instMulSimplicialKernelQuotient Y n
  { toEquiv := keuneEquiv Y n
    map_mul' a b := by
      change keuneEquiv Y n (a * b) =
        keuneEquiv Y n ((keuneEquiv Y n).symm (keuneEquiv Y n a) *
          (keuneEquiv Y n).symm (keuneEquiv Y n b))
      simp }

lemma keuneEquiv_mk (n : ℕ) (c : mooreCycle Y n) :
    keuneEquiv Y n (QuotientGroup.mk c) = simplicialKernelQuotientMk Y n (gammaHom Y n c) := rfl

lemma keuneStarMul_mk (n : ℕ) (c c' : mooreCycle Y n) :
    let _ := instMulSimplicialKernelQuotient Y n
    simplicialKernelQuotientMk Y n (gammaHom Y n c) *
      simplicialKernelQuotientMk Y n (gammaHom Y n c') =
        simplicialKernelQuotientMk Y n (gammaHom Y n (c * c')) := by
  let _ := instMulSimplicialKernelQuotient Y n
  rw [← keuneEquiv_mk, ← keuneEquiv_mk, ← keuneEquiv_mk]
  exact ((keuneMulEquiv Y n).map_mul (QuotientGroup.mk c) (QuotientGroup.mk c')).symm

/-- Induced map on `MooreHomotopy` from a morphism `f : X ⟶ Y` of augmented simplicial groups. -/
def mapMooreHomotopy {X Y : SimplicialObject.Augmented GrpCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    MooreHomotopy X n →* MooreHomotopy Y n :=
  QuotientGroup.map (mooreBoundary X n) (mooreBoundary Y n)
    { toFun := fun c ↦
        ⟨f.left.app (op ⦋n⦌) c.1, by
          cases n with
          | zero =>
            rw [mem_mooreCycle_zero_iff]
            have hw := DFunLike.congr_fun
              (congrArg GrpCat.Hom.hom (SimplicialObject.Augmented.w₀ f)) c.1
            rw [GrpCat.comp_apply, GrpCat.comp_apply] at hw
            have hc2 : X.hom.app (op ⦋0⦌) c.1 = 1 := c.2
            change Y.hom.app (op ⦋0⦌) (f.left.app (op ⦋0⦌) c.1) = 1
            rw [hw, hc2, map_one]
          | succ m =>
            rw [mem_mooreCycle_succ_iff]
            intro i
            have hnat := DFunLike.congr_fun
              (congrArg GrpCat.Hom.hom (SimplicialObject.δ_naturality f.left i)) c.1
            rw [GrpCat.comp_apply, GrpCat.comp_apply] at hnat
            change (Y.left.δ i) (f.left.app (op ⦋m + 1⦌) c.1) = 1
            rw [← hnat, (mem_mooreCycle_succ_iff X).mp c.2 i, map_one]⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ by ext; simp }
    (by
      intro c hc
      rw [Subgroup.mem_comap]
      rw [mem_mooreBoundary_iff] at hc ⊢
      obtain ⟨x, hx, hdx⟩ := hc
      refine ⟨f.left.app (op ⦋n + 1⦌) x, ?_, ?_⟩
      · rw [mem_mooreChain_iff] at hx ⊢
        intro i
        have hnat := DFunLike.congr_fun
          (congrArg GrpCat.Hom.hom (SimplicialObject.δ_naturality f.left i.castSucc)) x
        rw [GrpCat.comp_apply, GrpCat.comp_apply] at hnat
        change (Y.left.δ i.castSucc) (f.left.app (op ⦋n + 1⦌) x) = 1
        rw [← hnat, hx i, map_one]
      · have hnat := DFunLike.congr_fun
          (congrArg GrpCat.Hom.hom
            (SimplicialObject.δ_naturality f.left (Fin.last (n + 1)))) x
        rw [GrpCat.comp_apply, GrpCat.comp_apply] at hnat
        change (Y.left.δ (Fin.last (n + 1))) (f.left.app (op ⦋n + 1⦌) x) =
          f.left.app (op ⦋n⦌) c.1
        rw [← hnat, hdx])

/-- Induced map on `SimplicialKernelQuotient` from a morphism `f : X ⟶ Y` of augmented
simplicial groups. -/
def mapSimplicialKernelQuotient {X Y : SimplicialObject.Augmented GrpCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    SimplicialKernelQuotient X n → SimplicialKernelQuotient Y n :=
  @Quotient.map _ _ (simplicialKernelCosetSetoid X n) (simplicialKernelCosetSetoid Y n)
    (mapFullMatchingObj f (n + 1)) fun z₁ z₂ hrel ↦ by
    change (simplicialKernelCosetSetoid X n).r z₁ z₂ at hrel
    have hrel' : z₁⁻¹ * z₂ ∈ simplicialKernelRange X n :=
      (simplicialKernelCosetSetoid_iff X n z₁ z₂).mp hrel
    change (simplicialKernelCosetSetoid Y n).r _ _
    rw [simplicialKernelCosetSetoid_iff]
    obtain ⟨x, hx⟩ := hrel'
    refine ⟨f.left.app (op ⦋n + 1⦌) x, ?_⟩
    have hnat := DFunLike.congr_fun
      (congrArg GrpCat.Hom.hom (matchingMap_naturality f (n + 1))) x
    rw [GrpCat.comp_apply, GrpCat.comp_apply] at hnat
    change simplicialKernelMap Y n (f.left.app (op ⦋n + 1⦌) x) =
      mapFullMatchingObj f (n + 1) (simplicialKernelMap X n x) at hnat
    rw [hnat, hx, map_mul, map_inv]

/-- **Naturality of Keune's isomorphism (Proposition 3.1).** -/
theorem keuneEquiv_naturality {X Y : SimplicialObject.Augmented GrpCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (q : MooreHomotopy X n) :
    keuneEquiv Y n (mapMooreHomotopy f n q) =
      mapSimplicialKernelQuotient f n (keuneEquiv X n q) := by
  induction q using QuotientGroup.induction_on with
  | H c =>
    apply @Quotient.sound _ (simplicialKernelCosetSetoid Y n)
    change (simplicialKernelCosetSetoid Y n).r _ _
    rw [simplicialKernelCosetSetoid_iff]
    suffices heq : mapFullMatchingObj f (n + 1) (gammaHom X n c) = gammaHom Y n _ by
      rw [heq, inv_mul_cancel]
      exact one_mem _
    apply Subtype.ext
    funext i
    cases n with
    | zero =>
      change f.left.app (op ⦋0⦌) ((gammaHom X 0 c).1 i) = (gammaHom Y 0 _).1 i
      simp only [gammaHom_apply]
      split_ifs <;> simp
    | succ m =>
      change f.left.app (op ⦋m + 1⦌) ((gammaHom X (m + 1) c).1 i) =
        (gammaHom Y (m + 1) _).1 i
      simp only [gammaHom_apply]
      split_ifs <;> simp

/-- **Surjectivity criterion (Proposition 3.1):**
`d^{(n)} : Y_{n+1} → Z_n Y` is surjective if and only if `π_n(Y_• → H)` vanishes. -/
theorem surjective_simplicialKernelMap_iff_subsingleton_mooreHomotopy (n : ℕ) :
    Function.Surjective (simplicialKernelMap Y n) ↔ Subsingleton (MooreHomotopy Y n) := by
  rw [(keuneEquiv Y n).subsingleton_congr]
  let _ := simplicialKernelCosetSetoid Y n
  refine ⟨fun hsurj ↦ ⟨fun q₁ q₂ ↦ ?_⟩, fun hsub z ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn' with
    | h z₁ =>
      induction q₂ using Quotient.inductionOn' with
      | h z₂ =>
        obtain ⟨x₁, hx₁⟩ := hsurj z₁
        obtain ⟨x₂, hx₂⟩ := hsurj z₂
        apply @Quotient.sound _ (simplicialKernelCosetSetoid Y n)
        change (simplicialKernelCosetSetoid Y n).r _ _
        rw [simplicialKernelCosetSetoid_iff]
        exact ⟨x₁⁻¹ * x₂, by simp [hx₁, hx₂]⟩
  · have hq : simplicialKernelQuotientMk Y n z = simplicialKernelQuotientMk Y n 1 :=
      @Subsingleton.elim _ hsub _ _
    have hrel : (simplicialKernelCosetSetoid Y n).r z 1 :=
      @Quotient.exact _ (simplicialKernelCosetSetoid Y n) _ _ hq
    rw [simplicialKernelCosetSetoid_iff, mul_one] at hrel
    obtain ⟨x, hx⟩ := hrel
    exact ⟨x⁻¹, by rw [map_inv, hx, inv_inv]⟩

/-- In the compact Hausdorff (profinite / pro-`p`) case, `im d^{(n)}` is closed in `Z_n Y`
(Proposition 3.1). -/
theorem isClosed_simplicialKernelRange_of_compactSpace (n : ℕ)
    [TopologicalSpace (Y.left _⦋n + 1⦌)] [CompactSpace (Y.left _⦋n + 1⦌)]
    [TopologicalSpace (simplicialKernelObj Y n)] [T2Space (simplicialKernelObj Y n)]
    (hcont : Continuous (simplicialKernelMap Y n)) :
    IsClosed ((simplicialKernelRange Y n : Subgroup (simplicialKernelObj Y n)) :
      Set (simplicialKernelObj Y n)) :=
  (isCompact_range hcont).isClosed

end MooreAndKeune

end Papers.arxiv_2609_21513
