module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Shen, Zhiyang Tan, "Coxeter Graphs
   for Super Weyl Groups of Exceptional Classical Lie Superalgebras", arXiv:2603.28312,
   https://arxiv.org/abs/2603.28312v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.SuperWeylGroup
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.GroupTheory.Coxeter.Graph
import Mathlib.Tactic.NormNum

/-!
# Root System, Fundamental Systems, and Coxeter Graph of $G(3)$

Formalization of Section 4 of Yuhui Shen and Zhiyang Tan, *Coxeter Graphs for Super Weyl Groups
of Exceptional Classical Lie Superalgebras* (`arXiv:2603.28312v2`, Section 4, lines 723--973).

## Main declarations

- `Papers.arxiv_2603_28312.VG3`, `δG3`, `ε₁G3`, `ε₂G3`, `ε₃G3`, `bilinFormG3`:
  the 3-dimensional Cartan dual weight space `{v : Fin 4 → K // v 1 + v 2 + v 3 = 0}` with
  `ε₁ + ε₂ + ε₃ = 0` and symmetric bilinear form `(δ, δ) = 2`, `(εᵢ, εᵢ) = -2`,
  `(εᵢ, εⱼ) = 1` (`i ≠ j`), `(δ, εᵢ) = 0`.
- `Papers.arxiv_2603_28312.evenRootsG3`, `oddRootsG3`, `rootsG3`:
  the 14 even roots, 14 odd roots, and 28 roots of $G(3)$.
- `Papers.arxiv_2603_28312.stdPiG3`, `extStdPiG3`: the standard simple system
  `{δ - ε₁, ε₂ - ε₃, -ε₂}` and extended standard fundamental system
  `0 ↦ ε₂ - ε₃`, `1 ↦ -ε₂`, `2 ↦ δ - ε₁`, `3 ↦ -2δ`.
- `Papers.arxiv_2603_28312.fundamentalSystemCase1G3` .. `fundamentalSystemCase8G3`,
  `fundamentalSystemsG3`: the 8 parametric families and 96-element set of fundamental systems
  of $G(3)$, closed under all 4 reflections and free of opposite roots.
- `Papers.arxiv_2603_28312.genG3`, `superWeylGroupG3`: the 4 involutive generators on
  fundamental systems and the super Weyl group of $G(3)$.
- `Papers.arxiv_2603_28312.orderOf_genG3_one_mul_two`, `orderOf_genG3_three_mul_two`,
  `coxeterMatrixG3`, `expectedCoxeterMatrixG3`, `thm_excep_g`, `coxeterQuotientG3_surjective`:
  orbit-order proofs and the main labeled Coxeter matrix / Coxeter graph theorem for $G(3)$.

## Source correspondence

- `Exceptional.tex` (`arXiv:2603.28312v2`, Section 4,
  lines 723--973): Section 4.1 (`lines 724--756`) and Section 4.2 (Theorem 4.1,
  `lines 759--973`).

## Formalization Notes

None (minor typographical omissions in `arXiv:2603.28312v2` Section 4 —
`\varepsilon+\varepsilon_2+\varepsilon_3=0` for `\varepsilon_1+\varepsilon_2+\varepsilon_3=0`
at line 728, writing `\widehat r_{\varepsilon_1+\varepsilon_3}` for `\widehat r_{-\varepsilon_2}`
at line 886, and writing `\widehat r_\delta` for `\widehat r_{2\delta}` at lines 943--970, which
denote the identical reflections — are silent notational equivalences).
-/

public section

namespace Papers.arxiv_2603_28312

/-! ### Weight space and bilinear form of $G(3)$ -/

section WeightSpace

/-- The 3-dimensional Cartan dual weight space `{v : Fin 4 → K // v 1 + v 2 + v 3 = 0}` of
$G(3)$, where coordinate `0` is the $\delta$-component and `1, 2, 3` satisfy
$\varepsilon_1 + \varepsilon_2 + \varepsilon_3 = 0$. -/
abbrev VG3 (K : Type*) [AddCommGroup K] := {v : Fin 4 → K // v 1 + v 2 + v 3 = 0}

/-- `K`-submodule of `Fin 4 → K` cutting out `VG3 K`. -/
@[expose] def submoduleG3 (K : Type*) [Ring K] : Submodule K (Fin 4 → K) where
  carrier := {v | v 1 + v 2 + v 3 = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change u 1 + v 1 + (u 2 + v 2) + (u 3 + v 3) = 0
    have h : u 1 + v 1 + (u 2 + v 2) + (u 3 + v 3) =
        (u 1 + u 2 + u 3) + (v 1 + v 2 + v 3) := by abel
    rw [h, hu, hv, add_zero]
  smul_mem' c {u} hu := by
    change c * u 1 + c * u 2 + c * u 3 = 0
    rw [← mul_add, ← mul_add, hu, mul_zero]

/-- Additive commutative group structure on `VG3 K` inherited from `submoduleG3 K`. -/
scoped instance instAddCommGroupVG3 (K : Type*) [Ring K] : AddCommGroup (VG3 K) :=
  (submoduleG3 K).toAddSubgroup.toAddCommGroup

/-- `K`-module structure on `VG3 K` inherited from `submoduleG3 K`. -/
scoped instance instModuleVG3 (K : Type*) [Ring K] : Module K (VG3 K) :=
  (submoduleG3 K).module

@[ext]
theorem VG3.ext {K : Type*} [AddCommGroup K] {u v : VG3 K} (h : ∀ i, u.1 i = v.1 i) :
    u = v := Subtype.ext (funext h)

private lemma vg3_coe_zero {K : Type*} [Ring K] : ((0 : VG3 K).1) = 0 := rfl
private lemma vg3_coe_add {K : Type*} [Ring K] (u v : VG3 K) : (u + v).1 = u.1 + v.1 := rfl
private lemma vg3_coe_neg {K : Type*} [Ring K] (u : VG3 K) : (-u).1 = -u.1 := rfl
private lemma vg3_coe_sub {K : Type*} [Ring K] (u v : VG3 K) : (u - v).1 = u.1 - v.1 := rfl
private lemma vg3_coe_smul {K : Type*} [Ring K] (c : K) (u : VG3 K) : (c • u).1 = c • u.1 := rfl

/-- The fundamental odd weight $\delta \in \mathfrak{h}^*$. -/
def δG3 (K : Type*) [Field K] : VG3 K := ⟨![1, 0, 0, 0], by simp⟩

/-- The weight $\varepsilon_1 \in \mathfrak{h}^*$. -/
def ε₁G3 (K : Type*) [Field K] : VG3 K :=
  ⟨![0, 2 / 3, -1 / 3, -1 / 3], by simp only [Matrix.cons_val_one, Matrix.cons_val]; ring⟩

/-- The weight $\varepsilon_2 \in \mathfrak{h}^*$. -/
def ε₂G3 (K : Type*) [Field K] : VG3 K :=
  ⟨![0, -1 / 3, 2 / 3, -1 / 3], by simp only [Matrix.cons_val_one, Matrix.cons_val]; ring⟩

/-- The weight $\varepsilon_3 \in \mathfrak{h}^*$. -/
def ε₃G3 (K : Type*) [Field K] : VG3 K :=
  ⟨![0, -1 / 3, -1 / 3, 2 / 3], by simp only [Matrix.cons_val_one, Matrix.cons_val]; ring⟩

/-- Indexing of $\varepsilon_1, \varepsilon_2, \varepsilon_3$ by `Fin 3`. -/
def εG3 (K : Type*) [Field K] : Fin 3 → VG3 K
  | 0 => ε₁G3 K
  | 1 => ε₂G3 K
  | 2 => ε₃G3 K

/-- The defining linear relation $\varepsilon_1 + \varepsilon_2 + \varepsilon_3 = 0$. -/
theorem ε₁G3_add_ε₂G3_add_ε₃G3 (K : Type*) [Field K] : ε₁G3 K + ε₂G3 K + ε₃G3 K = 0 := by
  ext i; fin_cases i <;> (dsimp [vg3_coe_add, vg3_coe_zero, ε₁G3, ε₂G3, ε₃G3]; ring)

/-- Diagonal ambient Gram matrix $\mathrm{diag}(2, -3, -3, -3)$ on `Fin 4 → K`. -/
def gramMatrixG3 (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal ![2, -3, -3, -3]

/-- Symmetric bilinear form on `VG3 K` restricted from `Matrix.toBilin' (gramMatrixG3 K)`. -/
@[expose] def bilinFormG3 (K : Type*) [Field K] : LinearMap.BilinForm K (VG3 K) :=
  (Matrix.toBilin' (gramMatrixG3 K)).restrict (submoduleG3 K)

/-- Coordinate formula for `bilinFormG3 K u v`. -/
theorem bilinFormG3_apply (K : Type*) [Field K] (u v : VG3 K) :
    bilinFormG3 K u v =
      u.1 0 * 2 * v.1 0 + u.1 1 * (-3) * v.1 1 +
        u.1 2 * (-3) * v.1 2 + u.1 3 * (-3) * v.1 3 := by
  change Matrix.toBilin' (gramMatrixG3 K) u.1 v.1 = _
  rw [Matrix.toBilin'_apply]
  simp [Fin.sum_univ_four, gramMatrixG3, Matrix.diagonal_apply]

/-- Symmetry of `bilinFormG3 K`. -/
theorem bilinFormG3_isSymm (K : Type*) [Field K] : (bilinFormG3 K).IsSymm :=
  ⟨fun u v ↦ by simp only [bilinFormG3_apply]; ring⟩

@[simp]
theorem bilinFormG3_δ_δ (K : Type*) [Field K] : bilinFormG3 K (δG3 K) (δG3 K) = 2 := by
  simp [bilinFormG3_apply, δG3]

@[simp]
theorem bilinFormG3_δ_ε (K : Type*) [Field K] (i : Fin 3) :
    bilinFormG3 K (δG3 K) (εG3 K i) = 0 := by
  fin_cases i <;> simp [bilinFormG3_apply, δG3, εG3, ε₁G3, ε₂G3, ε₃G3]

@[simp]
theorem bilinFormG3_ε_δ (K : Type*) [Field K] (i : Fin 3) :
    bilinFormG3 K (εG3 K i) (δG3 K) = 0 := by
  fin_cases i <;> simp [bilinFormG3_apply, δG3, εG3, ε₁G3, ε₂G3, ε₃G3]

@[simp]
theorem bilinFormG3_ε_self (K : Type*) [Field K] [CharZero K] (i : Fin 3) :
    bilinFormG3 K (εG3 K i) (εG3 K i) = -2 := by
  fin_cases i <;> simp [bilinFormG3_apply, εG3, ε₁G3, ε₂G3, ε₃G3] <;> norm_num

theorem bilinFormG3_ε_of_ne (K : Type*) [Field K] [CharZero K] {i j : Fin 3} (hij : i ≠ j) :
    bilinFormG3 K (εG3 K i) (εG3 K j) = 1 := by
  fin_cases i <;> fin_cases j <;> simp_all [bilinFormG3_apply, εG3, ε₁G3, ε₂G3, ε₃G3] <;> norm_num

end WeightSpace

/-! ### Root system of $G(3)$ and integral triple-scaled carrier -/

section RootSystem

/-- The 7 standard positive even roots $\Phi_0^+$. -/
def posEvenRootsG3 (K : Type*) [Field K] [DecidableEq K] : Finset (VG3 K) :=
  {(2 : K) • δG3 K, ε₁G3 K, -ε₂G3 K, -ε₃G3 K,
   ε₁G3 K - ε₂G3 K, ε₁G3 K - ε₃G3 K, ε₂G3 K - ε₃G3 K}

/-- The 14 even roots $\Phi_0 = \Phi_0^+ \cup (-\Phi_0^+)$ of $G(3)$. -/
def evenRootsG3 (K : Type*) [Field K] [DecidableEq K] : Finset (VG3 K) :=
  posEvenRootsG3 K ∪ (posEvenRootsG3 K).image Neg.neg

/-- The 7 standard positive odd roots $\Phi_1^+$. -/
def posOddRootsG3 (K : Type*) [Field K] [DecidableEq K] : Finset (VG3 K) :=
  {δG3 K, δG3 K + ε₁G3 K, δG3 K - ε₁G3 K,
   δG3 K + ε₂G3 K, δG3 K - ε₂G3 K, δG3 K + ε₃G3 K, δG3 K - ε₃G3 K}

/-- The 14 odd roots $\Phi_1 = \Phi_1^+ \cup (-\Phi_1^+)$ of $G(3)$. -/
def oddRootsG3 (K : Type*) [Field K] [DecidableEq K] : Finset (VG3 K) :=
  posOddRootsG3 K ∪ (posOddRootsG3 K).image Neg.neg

/-- The 28 roots $\Phi = \Phi_0 \cup \Phi_1$ of $G(3)$. -/
def rootsG3 (K : Type*) [Field K] [DecidableEq K] : Finset (VG3 K) :=
  evenRootsG3 K ∪ oddRootsG3 K

private abbrev VIntG3 := {x : ℤ × ℤ × ℤ × ℤ // x.2.1 + x.2.2.1 + x.2.2.2 = 0}

private def vIntAdd (u v : VIntG3) : VIntG3 :=
  ⟨(u.1.1 + v.1.1, u.1.2.1 + v.1.2.1, u.1.2.2.1 + v.1.2.2.1, u.1.2.2.2 + v.1.2.2.2), by
    have hu := u.2; have hv := v.2; dsimp; omega⟩

private def vIntNeg (u : VIntG3) : VIntG3 :=
  ⟨(-u.1.1, -u.1.2.1, -u.1.2.2.1, -u.1.2.2.2), by have hu := u.2; dsimp; omega⟩

private def vIntSub (u v : VIntG3) : VIntG3 := vIntAdd u (vIntNeg v)
private def vIntSign (b : Bool) (u : VIntG3) : VIntG3 := if b then u else vIntNeg u
private def vIntδ : VIntG3 := ⟨(3, 0, 0, 0), rfl⟩
private def vIntε₁ : VIntG3 := ⟨(0, 2, -1, -1), rfl⟩
private def vIntε₂ : VIntG3 := ⟨(0, -1, 2, -1), rfl⟩
private def vIntε₃ : VIntG3 := ⟨(0, -1, -1, 2), rfl⟩

private def vIntε : Fin 3 → VIntG3
  | 0 => vIntε₁
  | 1 => vIntε₂
  | 2 => vIntε₃

private def vIntBilin9 (u v : VIntG3) : ℤ :=
  2 * u.1.1 * v.1.1 - 3 * (u.1.2.1 * v.1.2.1 + u.1.2.2.1 * v.1.2.2.1 + u.1.2.2.2 * v.1.2.2.2)

private def vIntToVG3 (K : Type*) [Field K] [CharZero K] : VIntG3 ↪ VG3 K where
  toFun x := ⟨![(x.1.1 : K) / 3, (x.1.2.1 : K) / 3, (x.1.2.2.1 : K) / 3, (x.1.2.2.2 : K) / 3], by
    have hx : ((x.1.2.1 + x.1.2.2.1 + x.1.2.2.2 : ℤ) : K) = 0 := by exact_mod_cast x.2
    push_cast at hx
    have hx3 : ((x.1.2.1 : K) + (x.1.2.2.1 : K) + (x.1.2.2.2 : K)) / 3 = 0 := by rw [hx, zero_div]
    simpa [add_div] using hx3⟩
  inj' x y hxy := by
    have h3 : (3 : K) ≠ 0 := by norm_num
    have h0 := congrFun (congrArg Subtype.val hxy) 0
    have h1 := congrFun (congrArg Subtype.val hxy) 1
    have h2 := congrFun (congrArg Subtype.val hxy) 2
    have h3' := congrFun (congrArg Subtype.val hxy) 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3'
    have e0 : x.1.1 = y.1.1 := Int.cast_injective (div_left_inj₀ h3 |>.mp h0)
    have e1 : x.1.2.1 = y.1.2.1 := Int.cast_injective (div_left_inj₀ h3 |>.mp h1)
    have e2 : x.1.2.2.1 = y.1.2.2.1 := Int.cast_injective (div_left_inj₀ h3 |>.mp h2)
    have e3 : x.1.2.2.2 = y.1.2.2.2 := Int.cast_injective (div_left_inj₀ h3 |>.mp h3')
    rcases x with ⟨⟨a0, a1, a2, a3⟩, _⟩; rcases y with ⟨⟨b0, b1, b2, b3⟩, _⟩
    dsimp at e0 e1 e2 e3; subst e0; subst e1; subst e2; subst e3; rfl

private lemma vIntToVG3_apply (K : Type*) [Field K] [CharZero K] (x : VIntG3) :
    (vIntToVG3 K x).1 =
      ![(x.1.1 : K) / 3, (x.1.2.1 : K) / 3, (x.1.2.2.1 : K) / 3, (x.1.2.2.2 : K) / 3] := rfl

private lemma vIntToVG3_add {K : Type*} [Field K] [CharZero K] (u v : VIntG3) :
    vIntToVG3 K (vIntAdd u v) = vIntToVG3 K u + vIntToVG3 K v := by
  ext i
  fin_cases i <;>
    (simp only [vg3_coe_add, vIntToVG3_apply, vIntAdd, Pi.add_apply]; push_cast; ring)

private lemma vIntToVG3_neg {K : Type*} [Field K] [CharZero K] (u : VIntG3) :
    vIntToVG3 K (vIntNeg u) = -vIntToVG3 K u := by
  ext i
  fin_cases i <;>
    (simp only [vg3_coe_neg, vIntToVG3_apply, vIntNeg, Pi.neg_apply]; push_cast; ring)

private lemma vIntToVG3_sub {K : Type*} [Field K] [CharZero K] (u v : VIntG3) :
    vIntToVG3 K (vIntSub u v) = vIntToVG3 K u - vIntToVG3 K v := by
  rw [vIntSub, vIntToVG3_add, vIntToVG3_neg, sub_eq_add_neg]

private lemma vIntToVG3_sign {K : Type*} [Field K] [CharZero K] (b : Bool) (u : VIntG3) :
    vIntToVG3 K (vIntSign b u) = (if b then (1 : K) else -1) • vIntToVG3 K u := by
  cases b <;> simp [vIntSign, vIntToVG3_neg]

private lemma vIntToVG3_δ (K : Type*) [Field K] [CharZero K] :
    vIntToVG3 K vIntδ = δG3 K := by
  ext i; have h3 : (3 : K) ≠ 0 := by norm_num
  fin_cases i <;> (simp only [vIntToVG3_apply, vIntδ, δG3]; push_cast; field_simp [h3])
  all_goals ring

private lemma vIntToVG3_two_δ (K : Type*) [Field K] [CharZero K] :
    vIntToVG3 K (vIntAdd vIntδ vIntδ) = (2 : K) • δG3 K := by
  rw [vIntToVG3_add, vIntToVG3_δ, two_smul]

private lemma vIntToVG3_ε (K : Type*) [Field K] [CharZero K] (j : Fin 3) :
    vIntToVG3 K (vIntε j) = εG3 K j := by
  fin_cases j <;> ext i <;> fin_cases i <;>
    (simp only [vIntε, vIntToVG3_apply, vIntε₁, vIntε₂, vIntε₃, εG3, ε₁G3, ε₂G3, ε₃G3];
     push_cast; ring)

private lemma vIntToVG3_ε₁ (K : Type*) [Field K] [CharZero K] :
    vIntToVG3 K vIntε₁ = ε₁G3 K := vIntToVG3_ε K 0

private lemma vIntToVG3_ε₂ (K : Type*) [Field K] [CharZero K] :
    vIntToVG3 K vIntε₂ = ε₂G3 K := vIntToVG3_ε K 1

private lemma vIntToVG3_ε₃ (K : Type*) [Field K] [CharZero K] :
    vIntToVG3 K vIntε₃ = ε₃G3 K := vIntToVG3_ε K 2

private lemma vIntToVG3_bilin (K : Type*) [Field K] [CharZero K] (u v : VIntG3) :
    bilinFormG3 K (vIntToVG3 K u) (vIntToVG3 K v) = (vIntBilin9 u v : K) / 9 := by
  rw [bilinFormG3_apply]
  simp only [vIntToVG3_apply, vIntBilin9, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  push_cast; ring

private def vIntPosEvenRoots : Finset VIntG3 :=
  {vIntAdd vIntδ vIntδ, vIntε₁, vIntNeg vIntε₂, vIntNeg vIntε₃,
   vIntSub vIntε₁ vIntε₂, vIntSub vIntε₁ vIntε₃, vIntSub vIntε₂ vIntε₃}

private def vIntEvenRoots : Finset VIntG3 := vIntPosEvenRoots ∪ vIntPosEvenRoots.image vIntNeg

private def vIntPosOddRoots : Finset VIntG3 :=
  {vIntδ, vIntAdd vIntδ vIntε₁, vIntSub vIntδ vIntε₁,
   vIntAdd vIntδ vIntε₂, vIntSub vIntδ vIntε₂, vIntAdd vIntδ vIntε₃, vIntSub vIntδ vIntε₃}

private def vIntOddRoots : Finset VIntG3 := vIntPosOddRoots ∪ vIntPosOddRoots.image vIntNeg

private lemma union_neg_image_map {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    (S : Finset VIntG3) :
    S.map (vIntToVG3 K) ∪ (S.map (vIntToVG3 K)).image Neg.neg =
      (S ∪ S.image vIntNeg).map (vIntToVG3 K) := by
  ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_image]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
    · exact ⟨u, Or.inl hu, rfl⟩
    · exact ⟨vIntNeg u, Or.inr ⟨u, hu, rfl⟩, vIntToVG3_neg u⟩
  · rintro ⟨u, hu | ⟨v, hv, rfl⟩, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨vIntToVG3 K v, ⟨v, hv, rfl⟩, (vIntToVG3_neg v).symm⟩

private lemma evenRootsG3_eq_map (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    evenRootsG3 K = vIntEvenRoots.map (vIntToVG3 K) := by
  have hpos : posEvenRootsG3 K = vIntPosEvenRoots.map (vIntToVG3 K) := by
    simp only [posEvenRootsG3, vIntPosEvenRoots, Finset.map_insert, Finset.map_singleton,
      vIntToVG3_two_δ, vIntToVG3_ε₁, vIntToVG3_ε₂, vIntToVG3_ε₃, vIntToVG3_neg, vIntToVG3_sub]
  rw [evenRootsG3, hpos, union_neg_image_map]; rfl

private lemma oddRootsG3_eq_map (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    oddRootsG3 K = vIntOddRoots.map (vIntToVG3 K) := by
  have hpos : posOddRootsG3 K = vIntPosOddRoots.map (vIntToVG3 K) := by
    simp only [posOddRootsG3, vIntPosOddRoots, Finset.map_insert, Finset.map_singleton,
      vIntToVG3_δ, vIntToVG3_ε₁, vIntToVG3_ε₂, vIntToVG3_ε₃, vIntToVG3_add, vIntToVG3_sub]
  rw [oddRootsG3, hpos, union_neg_image_map]; rfl

/-- There are 14 even roots in $G(3)$. -/
theorem evenRootsG3_card (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    (evenRootsG3 K).card = 14 := by rw [evenRootsG3_eq_map, Finset.card_map]; decide

/-- There are 14 odd roots in $G(3)$. -/
theorem oddRootsG3_card (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    (oddRootsG3 K).card = 14 := by rw [oddRootsG3_eq_map, Finset.card_map]; decide

/-- Even and odd roots of $G(3)$ are disjoint. -/
theorem disjoint_evenRootsG3_oddRootsG3 (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    Disjoint (evenRootsG3 K) (oddRootsG3 K) := by
  rw [evenRootsG3_eq_map, oddRootsG3_eq_map, Finset.disjoint_map]; decide

/-- There are 28 roots in $G(3)$. -/
theorem rootsG3_card (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    (rootsG3 K).card = 28 := by
  rw [rootsG3, Finset.card_union_of_disjoint (disjoint_evenRootsG3_oddRootsG3 K),
    evenRootsG3_card, oddRootsG3_card]

private lemma vIntEvenRoots_nonisotropic : ∀ v ∈ vIntEvenRoots, vIntBilin9 v v ≠ 0 := by decide

private lemma vIntOddRoots_isotropic_iff :
    ∀ v ∈ vIntOddRoots, vIntBilin9 v v = 0 ↔ v ≠ vIntδ ∧ v ≠ vIntNeg vIntδ := by decide

/-- Every even root of $G(3)$ is non-isotropic. -/
theorem evenRootsG3_nonisotropic (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {α : VG3 K} (hα : α ∈ evenRootsG3 K) : bilinFormG3 K α α ≠ 0 := by
  rw [evenRootsG3_eq_map, Finset.mem_map] at hα; rcases hα with ⟨u, hu, rfl⟩
  rw [vIntToVG3_bilin, ne_eq, div_eq_zero_iff]; push Not
  exact ⟨Int.cast_ne_zero.mpr (vIntEvenRoots_nonisotropic u hu), by norm_num⟩

/-- An odd root of $G(3)$ is isotropic if and only if it is not $\pm\delta$. -/
theorem oddRootsG3_isotropic_iff (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {α : VG3 K} (hα : α ∈ oddRootsG3 K) :
    bilinFormG3 K α α = 0 ↔ α ≠ δG3 K ∧ α ≠ -δG3 K := by
  rw [oddRootsG3_eq_map, Finset.mem_map] at hα; rcases hα with ⟨u, hu, rfl⟩
  rw [vIntToVG3_bilin, div_eq_zero_iff, ← vIntToVG3_δ K, ← vIntToVG3_neg]
  have h9 : (9 : K) ≠ 0 := by norm_num
  simp only [h9, or_false, Int.cast_eq_zero, ne_eq, (vIntToVG3 K).injective.eq_iff]
  exact vIntOddRoots_isotropic_iff u hu

end RootSystem

/-! ### Extended fundamental system and the 8 families of fundamental systems -/

section FundamentalSystems

/-- Standard simple system
$\Pi = \{\delta - \varepsilon_1, \varepsilon_2 - \varepsilon_3, -\varepsilon_2\}$. -/
def stdPiG3 (K : Type*) [Field K] [DecidableEq K] : Finset (VG3 K) :=
  {δG3 K - ε₁G3 K, ε₂G3 K - ε₃G3 K, -ε₂G3 K}

/-- Extended standard fundamental system $\widetilde{\Pi}$:
`0 ↦ ε₂ - ε₃`, `1 ↦ -ε₂`, `2 ↦ δ - ε₁`, `3 ↦ -2δ`. -/
def extStdPiG3 (K : Type*) [Field K] : Fin 4 → VG3 K
  | 0 => ε₂G3 K - ε₃G3 K
  | 1 => -ε₂G3 K
  | 2 => δG3 K - ε₁G3 K
  | 3 => (-2 : K) • δG3 K

/-- Reflection across `-2δ` equals reflection across `δ`. -/
theorem evenRootReflection_extStdPiG3_three_eq_delta (K : Type*) [Field K] [CharZero K] :
    LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 3) =
      LieSuperalgebra.evenRootReflection (bilinFormG3 K) (δG3 K) := by
  ext v i
  simp only [LieSuperalgebra.evenRootReflection_def, extStdPiG3, map_smul, LinearMap.smul_apply,
    smul_eq_mul, bilinFormG3_δ_δ, vg3_coe_sub, vg3_coe_smul, Pi.sub_apply, Pi.smul_apply]
  have h2 : (-2 : K) * ((-2 : K) * 2) ≠ 0 := by norm_num
  have hδ : (2 : K) ≠ 0 := by norm_num
  field_simp [h2, hδ]

/-- Case 1 fundamental systems. -/
def fundamentalSystemCase1G3 (K : Type*) [Field K] [DecidableEq K]
    (s : K) (σ : Equiv.Perm (Fin 3)) : Finset (VG3 K) :=
  {s • (δG3 K + εG3 K (σ 0)), s • (εG3 K (σ 2) - εG3 K (σ 1)), s • εG3 K (σ 1)}

/-- Case 2 fundamental systems. -/
def fundamentalSystemCase2G3 (K : Type*) [Field K] [DecidableEq K]
    (s : K) (σ : Equiv.Perm (Fin 3)) : Finset (VG3 K) :=
  {s • (δG3 K - εG3 K (σ 0)), s • (εG3 K (σ 1) - εG3 K (σ 2)), -(s • εG3 K (σ 1))}

/-- Case 3 fundamental systems. -/
def fundamentalSystemCase3G3 (K : Type*) [Field K] [DecidableEq K]
    (s : K) (σ : Equiv.Perm (Fin 3)) : Finset (VG3 K) :=
  {s • (δG3 K + εG3 K (σ 0)), s • (-δG3 K + εG3 K (σ 1)), s • (εG3 K (σ 2) - εG3 K (σ 0))}

/-- Case 4 fundamental systems. -/
def fundamentalSystemCase4G3 (K : Type*) [Field K] [DecidableEq K]
    (s : K) (σ : Equiv.Perm (Fin 3)) : Finset (VG3 K) :=
  {s • (δG3 K - εG3 K (σ 0)), s • (-δG3 K - εG3 K (σ 1)), s • (εG3 K (σ 0) - εG3 K (σ 2))}

/-- Case 5 fundamental systems. -/
def fundamentalSystemCase5G3 (K : Type*) [Field K] [DecidableEq K]
    (s : K) (σ : Equiv.Perm (Fin 3)) : Finset (VG3 K) :=
  {s • (δG3 K + εG3 K (σ 0)), s • (-δG3 K - εG3 K (σ 1)), -(s • εG3 K (σ 0))}

/-- Case 6 fundamental systems. -/
def fundamentalSystemCase6G3 (K : Type*) [Field K] [DecidableEq K]
    (s : K) (σ : Equiv.Perm (Fin 3)) : Finset (VG3 K) :=
  {s • (δG3 K - εG3 K (σ 0)), s • (-δG3 K + εG3 K (σ 1)), s • εG3 K (σ 0)}

/-- Case 7 fundamental systems. -/
def fundamentalSystemCase7G3 (K : Type*) [Field K] [DecidableEq K]
    (s : K) (σ : Equiv.Perm (Fin 3)) : Finset (VG3 K) :=
  {s • δG3 K, s • (-δG3 K + εG3 K (σ 0)), s • (εG3 K (σ 1) - εG3 K (σ 0))}

/-- Case 8 fundamental systems. -/
def fundamentalSystemCase8G3 (K : Type*) [Field K] [DecidableEq K]
    (s : K) (σ : Equiv.Perm (Fin 3)) : Finset (VG3 K) :=
  {s • δG3 K, s • (-δG3 K - εG3 K (σ 0)), s • (εG3 K (σ 0) - εG3 K (σ 1))}

/-- Parameterization of all 96 fundamental systems of $G(3)$ by `(case, sign, σ)`. -/
def fundSysByParam (K : Type*) [Field K] [DecidableEq K]
    (p : Fin 8 × Bool × Equiv.Perm (Fin 3)) : Finset (VG3 K) :=
  let s : K := if p.2.1 then 1 else -1; let σ := p.2.2
  match p.1 with
  | 0 => fundamentalSystemCase1G3 K s σ | 1 => fundamentalSystemCase2G3 K s σ
  | 2 => fundamentalSystemCase3G3 K s σ | 3 => fundamentalSystemCase4G3 K s σ
  | 4 => fundamentalSystemCase5G3 K s σ | 5 => fundamentalSystemCase6G3 K s σ
  | 6 => fundamentalSystemCase7G3 K s σ | 7 => fundamentalSystemCase8G3 K s σ

/-- The finite set of all 96 fundamental systems of $G(3)$ across the 8 parametric families. -/
def fundamentalSystemsG3 (K : Type*) [Field K] [DecidableEq K] : Finset (Finset (VG3 K)) :=
  Finset.univ.image (fundSysByParam K)

private abbrev TripleG3 := VIntG3 × VIntG3 × VIntG3
private def tripleToFinset (t : TripleG3) : Finset VIntG3 := {t.1, t.2.1, t.2.2}
private def tripleMem (x : VIntG3) (t : TripleG3) : Bool := decide (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2)

private lemma tripleMem_iff (x : VIntG3) (t : TripleG3) :
    tripleMem x t = true ↔ x ∈ tripleToFinset t := by simp [tripleMem, tripleToFinset]

private def tripleEq (t₁ t₂ : TripleG3) : Bool :=
  tripleMem t₁.1 t₂ && tripleMem t₁.2.1 t₂ && tripleMem t₁.2.2 t₂ &&
    tripleMem t₂.1 t₁ && tripleMem t₂.2.1 t₁ && tripleMem t₂.2.2 t₁

private lemma tripleEq_iff (t₁ t₂ : TripleG3) :
    tripleEq t₁ t₂ = true ↔ tripleToFinset t₁ = tripleToFinset t₂ := by
  simp only [tripleEq, Bool.and_eq_true, tripleMem_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    ext x; simp only [tripleToFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · simpa [tripleToFinset] using h1
      · simpa [tripleToFinset] using h2
      · simpa [tripleToFinset] using h3
    · rintro (rfl | rfl | rfl)
      · simpa [tripleToFinset] using h4
      · simpa [tripleToFinset] using h5
      · simpa [tripleToFinset] using h6
  · intro h; refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      [rw [← h]; rw [← h]; rw [← h]; rw [h]; rw [h]; rw [h]] <;> simp [tripleToFinset]

private def vIntTriple (p : Fin 8 × Bool × Equiv.Perm (Fin 3)) : TripleG3 :=
  let b := p.2.1; let σ := p.2.2
  match p.1 with
  | 0 => (vIntSign b (vIntAdd vIntδ (vIntε (σ 0))),
          vIntSign b (vIntSub (vIntε (σ 2)) (vIntε (σ 1))), vIntSign b (vIntε (σ 1)))
  | 1 => (vIntSign b (vIntSub vIntδ (vIntε (σ 0))),
          vIntSign b (vIntSub (vIntε (σ 1)) (vIntε (σ 2))), vIntNeg (vIntSign b (vIntε (σ 1))))
  | 2 => (vIntSign b (vIntAdd vIntδ (vIntε (σ 0))),
          vIntSign b (vIntAdd (vIntNeg vIntδ) (vIntε (σ 1))),
          vIntSign b (vIntSub (vIntε (σ 2)) (vIntε (σ 0))))
  | 3 => (vIntSign b (vIntSub vIntδ (vIntε (σ 0))),
          vIntSign b (vIntSub (vIntNeg vIntδ) (vIntε (σ 1))),
          vIntSign b (vIntSub (vIntε (σ 0)) (vIntε (σ 2))))
  | 4 => (vIntSign b (vIntAdd vIntδ (vIntε (σ 0))),
          vIntSign b (vIntSub (vIntNeg vIntδ) (vIntε (σ 1))), vIntNeg (vIntSign b (vIntε (σ 0))))
  | 5 => (vIntSign b (vIntSub vIntδ (vIntε (σ 0))),
          vIntSign b (vIntAdd (vIntNeg vIntδ) (vIntε (σ 1))), vIntSign b (vIntε (σ 0)))
  | 6 => (vIntSign b vIntδ,
          vIntSign b (vIntAdd (vIntNeg vIntδ) (vIntε (σ 0))),
          vIntSign b (vIntSub (vIntε (σ 1)) (vIntε (σ 0))))
  | 7 => (vIntSign b vIntδ,
          vIntSign b (vIntSub (vIntNeg vIntδ) (vIntε (σ 0))),
          vIntSign b (vIntSub (vIntε (σ 0)) (vIntε (σ 1))))

private def vIntFundSys (p : Fin 8 × Bool × Equiv.Perm (Fin 3)) : Finset VIntG3 :=
  tripleToFinset (vIntTriple p)

private lemma fundSysByParam_eq_map (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    (p : Fin 8 × Bool × Equiv.Perm (Fin 3)) :
    fundSysByParam K p = (vIntFundSys p).map (vIntToVG3 K) := by
  rcases p with ⟨c, b, σ⟩
  fin_cases c <;>
    simp only [fundSysByParam, vIntFundSys, vIntTriple, tripleToFinset,
      fundamentalSystemCase1G3, fundamentalSystemCase2G3, fundamentalSystemCase3G3,
      fundamentalSystemCase4G3, fundamentalSystemCase5G3, fundamentalSystemCase6G3,
      fundamentalSystemCase7G3, fundamentalSystemCase8G3,
      Finset.map_insert, Finset.map_singleton, vIntToVG3_neg, vIntToVG3_sign,
      vIntToVG3_add, vIntToVG3_sub, vIntToVG3_δ, vIntToVG3_ε]

private def permsFin3 : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

private def caseSignParams (c : Fin 8) (b : Bool) : List (Fin 8 × Bool × Equiv.Perm (Fin 3)) :=
  permsFin3.map fun σ ↦ (c, b, σ)

private def allParamListG3 : List (Fin 8 × Bool × Equiv.Perm (Fin 3)) :=
  (List.finRange 8).flatMap fun c ↦ [true, false].flatMap fun b ↦ caseSignParams c b

private lemma mem_allParamListG3 (p : Fin 8 × Bool × Equiv.Perm (Fin 3)) :
    p ∈ allParamListG3 := by
  rcases p with ⟨c, b, σ⟩; fin_cases c <;> cases b <;> fin_cases σ <;> decide

private def vIntTripleList : List TripleG3 := allParamListG3.map vIntTriple

private lemma pairwise_imp {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) (hsym : ∀ a b, R a b → R b a)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y := by
  induction hl with
  | nil => cases hx
  | cons ha _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact ha y hy'
    · exact hsym y x (ha x hx')
    · exact ih hx' hy'

private def pairwiseBool {α : Type*} (R : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => xs.all (R x) && pairwiseBool R xs

private lemma pairwise_of_pairwiseBool {α : Type*} {R : α → α → Bool} :
    ∀ {l : List α}, pairwiseBool R l = true → l.Pairwise (fun a b ↦ R a b = true)
  | [], _ => List.Pairwise.nil
  | _ :: _, h => by
      simp only [pairwiseBool, Bool.and_eq_true, List.all_eq_true] at h
      exact List.Pairwise.cons h.1 (pairwise_of_pairwiseBool h.2)

private lemma vIntTripleList_pairwise_ne :
    pairwiseBool (fun t₁ t₂ ↦ !tripleEq t₁ t₂) vIntTripleList = true := by decide

private lemma vIntFundSys_pairwise_ne :
    allParamListG3.Pairwise (fun p q ↦ !tripleEq (vIntTriple p) (vIntTriple q)) :=
  List.pairwise_map.mp (pairwise_of_pairwiseBool vIntTripleList_pairwise_ne)

private lemma vIntFundSys_injective : Function.Injective vIntFundSys := by
  intro p q hpq; by_contra hne
  have hsym : ∀ a b, (!tripleEq (vIntTriple a) (vIntTriple b)) = true →
      (!tripleEq (vIntTriple b) (vIntTriple a)) = true := fun a b h ↦ by
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, tripleEq_iff] at h ⊢
    exact Ne.symm h
  have hfalse := pairwise_imp vIntFundSys_pairwise_ne hsym
    (mem_allParamListG3 p) (mem_allParamListG3 q) hne
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, tripleEq_iff] at hfalse
  exact hfalse hpq

private lemma fundSysByParam_injective (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    Function.Injective (fundSysByParam K) := by
  intro p q hpq; rw [fundSysByParam_eq_map K p, fundSysByParam_eq_map K q] at hpq
  exact vIntFundSys_injective (Finset.map_injective (vIntToVG3 K) hpq)

private def vIntFundamentalSystems : Finset (Finset VIntG3) := Finset.univ.image vIntFundSys

private lemma fundamentalSystemsG3_eq_map (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    fundamentalSystemsG3 K =
      vIntFundamentalSystems.map (Finset.mapEmbedding (vIntToVG3 K)).toEmbedding := by
  rw [fundamentalSystemsG3, vIntFundamentalSystems, Finset.map_eq_image, Finset.image_image]
  congr 1; ext p a; exact Finset.ext_iff.mp (fundSysByParam_eq_map K p) a

private lemma exists_param_of_mem_fundamentalSystemsG3 (K : Type*) [Field K] [DecidableEq K]
    [CharZero K] {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K) :
    ∃ p : Fin 8 × Bool × Equiv.Perm (Fin 3), F = (vIntFundSys p).map (vIntToVG3 K) := by
  rw [fundamentalSystemsG3_eq_map, Finset.mem_map] at hF
  rcases hF with ⟨F₀, hF₀, rfl⟩; rcases Finset.mem_image.mp hF₀ with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩

/-- There are exactly 96 fundamental systems of $G(3)$. -/
theorem fundamentalSystemsG3_card (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    (fundamentalSystemsG3 K).card = 96 := by
  rw [fundamentalSystemsG3, Finset.card_image_of_injective _ (fundSysByParam_injective K)]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_perm]
  decide

/-- The standard simple system `stdPiG3 K` belongs to `fundamentalSystemsG3 K`. -/
theorem stdPiG3_mem_fundamentalSystemsG3 (K : Type*) [Field K] [DecidableEq K] :
    stdPiG3 K ∈ fundamentalSystemsG3 K := by
  refine Finset.mem_image.mpr ⟨(1, true, 1), Finset.mem_univ _, ?_⟩
  simp [fundSysByParam, fundamentalSystemCase2G3, stdPiG3, εG3]

private lemma vIntTriple_subset_and_card_aux :
    allParamListG3.all (fun p ↦ let t := vIntTriple p
      decide (t.1 ∈ vIntEvenRoots ∨ t.1 ∈ vIntOddRoots) &&
      decide (t.2.1 ∈ vIntEvenRoots ∨ t.2.1 ∈ vIntOddRoots) &&
      decide (t.2.2 ∈ vIntEvenRoots ∨ t.2.2 ∈ vIntOddRoots) &&
      decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true := by decide

private lemma vIntTriple_no_opp_aux :
    allParamListG3.all (fun p ↦ let t := vIntTriple p
      !tripleMem (vIntNeg t.1) t && !tripleMem (vIntNeg t.2.1) t &&
        !tripleMem (vIntNeg t.2.2) t) = true := by decide

/-- Every fundamental system of $G(3)$ is a 3-element subset of `rootsG3 K`. -/
theorem fundamentalSystemsG3_subset_roots (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K) : F ⊆ rootsG3 K ∧ F.card = 3 := by
  rcases exists_param_of_mem_fundamentalSystemsG3 K hF with ⟨p, rfl⟩
  simp only [Finset.card_map, rootsG3, evenRootsG3_eq_map, oddRootsG3_eq_map, ← Finset.map_union,
    Finset.map_subset_map]
  have h := List.all_eq_true.mp vIntTriple_subset_and_card_aux p (mem_allParamListG3 p)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h12, h13, h23⟩
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simp only [vIntFundSys, tripleToFinset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [h1, h2, h3]
  · simp [vIntFundSys, tripleToFinset, Finset.card_insert_of_notMem, h12, h13, h23]

/-- No fundamental system of $G(3)$ contains both a root and its opposite. -/
theorem fundamentalSystemsG3_no_opp (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K) {x : VG3 K} (hx : x ∈ F) :
    -x ∉ F := by
  rcases exists_param_of_mem_fundamentalSystemsG3 K hF with ⟨p, rfl⟩
  simp only [Finset.mem_map] at hx ⊢; rcases hx with ⟨u, hu, rfl⟩; rintro ⟨v, hv, hvu⟩
  rw [← vIntToVG3_neg] at hvu; have hvu' : v = vIntNeg u := (vIntToVG3 K).injective hvu; subst hvu'
  have h := List.all_eq_true.mp vIntTriple_no_opp_aux p (mem_allParamListG3 p)
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, tripleMem_iff] at h
  rcases h with ⟨⟨hn1, hn2⟩, hn3⟩
  simp only [vIntFundSys, tripleToFinset, Finset.mem_insert, Finset.mem_singleton]
    at hu hv hn1 hn2 hn3
  rcases hu with rfl | rfl | rfl
  · exact hn1 hv
  · exact hn2 hv
  · exact hn3 hv

/-- Action of the `i`-th fundamental reflection (`i = 0, 1, 2, 3`) on a finite root set. -/
def reflFinsetG3 (K : Type*) [Field K] [DecidableEq K] (i : Fin 4) (F : Finset (VG3 K)) :
    Finset (VG3 K) :=
  match i with
  | 0 => LieSuperalgebra.evenRootReflectionFinset (bilinFormG3 K) (extStdPiG3 K 0) F
  | 1 => LieSuperalgebra.evenRootReflectionFinset (bilinFormG3 K) (extStdPiG3 K 1) F
  | 2 => LieSuperalgebra.oddRootReflectionFinset (bilinFormG3 K) (extStdPiG3 K 2) F
  | 3 => LieSuperalgebra.evenRootReflectionFinset (bilinFormG3 K) (extStdPiG3 K 3) F

private def vIntRefl0 (v : VIntG3) : VIntG3 :=
  ⟨(v.1.1, v.1.2.1, v.1.2.2.2, v.1.2.2.1), by have hv := v.2; dsimp; omega⟩

private def vIntRefl1 (v : VIntG3) : VIntG3 :=
  ⟨(v.1.1, -v.1.2.2.2, -v.1.2.2.1, -v.1.2.1), by have hv := v.2; dsimp; omega⟩

private def vIntRefl3 (v : VIntG3) : VIntG3 := ⟨(-v.1.1, v.1.2.1, v.1.2.2.1, v.1.2.2.2), v.2⟩
private def vIntBeta2 : VIntG3 := vIntSub vIntδ vIntε₁

private def vIntRefl2Elem (F : Finset VIntG3) (u : VIntG3) : VIntG3 :=
  if vIntBeta2 ∈ F then
    if u = vIntBeta2 then vIntNeg vIntBeta2
    else if vIntBilin9 u vIntBeta2 = 0 then u else vIntAdd u vIntBeta2
  else if vIntNeg vIntBeta2 ∈ F then
    if u = vIntNeg vIntBeta2 then vIntBeta2
    else if vIntBilin9 u (vIntNeg vIntBeta2) = 0 then u else vIntAdd u (vIntNeg vIntBeta2)
  else u

private def vIntReflFinset (i : Fin 4) (F : Finset VIntG3) : Finset VIntG3 :=
  match i with
  | 0 => F.image vIntRefl0 | 1 => F.image vIntRefl1
  | 2 => F.image (vIntRefl2Elem F) | 3 => F.image vIntRefl3

private def tripleRefl2Elem (t : TripleG3) (u : VIntG3) : VIntG3 :=
  if tripleMem vIntBeta2 t then
    if u = vIntBeta2 then vIntNeg vIntBeta2
    else if vIntBilin9 u vIntBeta2 = 0 then u else vIntAdd u vIntBeta2
  else if tripleMem (vIntNeg vIntBeta2) t then
    if u = vIntNeg vIntBeta2 then vIntBeta2
    else if vIntBilin9 u (vIntNeg vIntBeta2) = 0 then u else vIntAdd u (vIntNeg vIntBeta2)
  else u

private lemma tripleRefl2Elem_eq (t : TripleG3) (u : VIntG3) :
    tripleRefl2Elem t u = vIntRefl2Elem (tripleToFinset t) u := by
  simp only [tripleRefl2Elem, vIntRefl2Elem, tripleMem_iff]

private def tripleRefl (i : Fin 4) (t : TripleG3) : TripleG3 :=
  match i with
  | 0 => (vIntRefl0 t.1, vIntRefl0 t.2.1, vIntRefl0 t.2.2)
  | 1 => (vIntRefl1 t.1, vIntRefl1 t.2.1, vIntRefl1 t.2.2)
  | 2 => (tripleRefl2Elem t t.1, tripleRefl2Elem t t.2.1, tripleRefl2Elem t t.2.2)
  | 3 => (vIntRefl3 t.1, vIntRefl3 t.2.1, vIntRefl3 t.2.2)

private lemma tripleToFinset_tripleRefl (i : Fin 4) (t : TripleG3) :
    tripleToFinset (tripleRefl i t) = vIntReflFinset i (tripleToFinset t) := by
  fin_cases i <;>
    simp [tripleToFinset, tripleRefl, vIntReflFinset, Finset.image_insert, Finset.image_singleton,
      tripleRefl2Elem_eq]

private lemma r0_apply (K : Type*) [Field K] [CharZero K] (v : VG3 K) :
    LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 0) v =
      ⟨![v.1 0, v.1 1, v.1 3, v.1 2], by
        have hv := v.2; dsimp
        have h : v.1 1 + v.1 3 + v.1 2 = v.1 1 + v.1 2 + v.1 3 := by abel
        rw [h, hv]⟩ := by
  ext i; have h6 : (-6 : K) ≠ 0 := by norm_num
  rw [LieSuperalgebra.evenRootReflection_def]
  fin_cases i <;>
    (simp only [extStdPiG3, ε₂G3, ε₃G3, bilinFormG3_apply, vg3_coe_sub, vg3_coe_smul,
       Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; dsimp; field_simp [h6]; ring)

private lemma r1_apply (K : Type*) [Field K] [CharZero K] (v : VG3 K) :
    LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 1) v =
      ⟨![v.1 0, -v.1 3, -v.1 2, -v.1 1], by
        have hv := v.2; dsimp
        have h : -v.1 3 + -v.1 2 + -v.1 1 = -(v.1 1 + v.1 2 + v.1 3) := by abel
        rw [h, hv, neg_zero]⟩ := by
  ext i; have hv := v.2; have h2 : (-2 : K) ≠ 0 := by norm_num
  rw [LieSuperalgebra.evenRootReflection_def]
  fin_cases i <;>
    (simp only [extStdPiG3, ε₂G3, bilinFormG3_apply, vg3_coe_sub, vg3_coe_neg, vg3_coe_smul,
       Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; dsimp; field_simp [h2]
     have hsum : v.1 3 = -(v.1 1 + v.1 2) := by
       have h' : v.1 1 + v.1 2 + v.1 3 - (v.1 1 + v.1 2) = 0 - (v.1 1 + v.1 2) := by rw [hv]
       simpa using h'
     rw [hsum]; ring)

private lemma r3_apply (K : Type*) [Field K] [CharZero K] (v : VG3 K) :
    LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 3) v =
      ⟨![-v.1 0, v.1 1, v.1 2, v.1 3], v.2⟩ := by
  ext i; have h8 : (8 : K) ≠ 0 := by norm_num
  rw [LieSuperalgebra.evenRootReflection_def]
  fin_cases i <;>
    (simp only [extStdPiG3, δG3, bilinFormG3_apply, vg3_coe_sub, vg3_coe_smul,
       Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; dsimp; field_simp [h8]; ring)

private lemma image_map_comm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (f : α → α) (g : β → β) (hfg : ∀ u, g (e u) = e (f u)) (F : Finset α) :
    (F.map e).image g = (F.image f).map e := by
  ext y; simp only [Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨f u, ⟨u, hu, rfl⟩, (hfg u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨e u, ⟨u, hu, rfl⟩, hfg u⟩

private lemma reflFinsetG3_map (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    (i : Fin 4) (F : Finset VIntG3) :
    reflFinsetG3 K i (F.map (vIntToVG3 K)) = (vIntReflFinset i F).map (vIntToVG3 K) := by
  have h9 : (9 : K) ≠ 0 := by norm_num
  fin_cases i
  · refine image_map_comm (vIntToVG3 K) vIntRefl0 _ (fun u ↦ ?_) F
    ext j; fin_cases j <;>
      (rw [r0_apply]; simp only [vIntToVG3_apply, vIntRefl0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val])
  · refine image_map_comm (vIntToVG3 K) vIntRefl1 _ (fun u ↦ ?_) F
    ext j; fin_cases j <;>
      (rw [r1_apply]; simp only [vIntToVG3_apply, vIntRefl1, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
  · have hβ : extStdPiG3 K 2 = vIntToVG3 K vIntBeta2 := by
      simp [vIntBeta2, extStdPiG3, vIntToVG3_sub, vIntToVG3_δ, vIntToVG3_ε₁]
    refine image_map_comm (vIntToVG3 K) (vIntRefl2Elem F) _ (fun u ↦ ?_) F
    rw [hβ]; simp only [LieSuperalgebra.oddRootReflectionElem_def, vIntRefl2Elem, Finset.mem_map',
      (vIntToVG3 K).injective.eq_iff, ← vIntToVG3_neg, vIntToVG3_bilin, div_eq_zero_iff,
      h9, or_false, Int.cast_eq_zero, ← vIntToVG3_add]
    split_ifs <;> rfl
  · refine image_map_comm (vIntToVG3 K) vIntRefl3 _ (fun u ↦ ?_) F
    ext j; fin_cases j <;>
      (rw [r3_apply]; simp only [vIntToVG3_apply, vIntRefl3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)

private lemma tripleRefl_mem (i : Fin 4) :
    allParamListG3.all (fun p ↦
      vIntTripleList.any (tripleEq (tripleRefl i (vIntTriple p)))) = true := by
  fin_cases i <;> decide

private lemma vIntReflFinset_mem (i : Fin 4) (p : Fin 8 × Bool × Equiv.Perm (Fin 3)) :
    vIntReflFinset i (vIntFundSys p) ∈ vIntFundamentalSystems := by
  have h := List.all_eq_true.mp (tripleRefl_mem i) p (mem_allParamListG3 p)
  rcases List.any_eq_true.mp h with ⟨t, ht, heq⟩; rcases List.mem_map.mp ht with ⟨q, _, rfl⟩
  rw [tripleEq_iff, tripleToFinset_tripleRefl] at heq
  exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, heq.symm⟩

/-- `fundamentalSystemsG3 K` is closed under all four fundamental reflections. -/
theorem reflFinsetG3_mem_fundamentalSystemsG3 (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    (i : Fin 4) {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K) :
    reflFinsetG3 K i F ∈ fundamentalSystemsG3 K := by
  rcases exists_param_of_mem_fundamentalSystemsG3 K hF with ⟨p, rfl⟩
  rw [reflFinsetG3_map, fundamentalSystemsG3_eq_map, Finset.mem_map]
  exact ⟨vIntReflFinset i (vIntFundSys p), vIntReflFinset_mem i p, rfl⟩

private lemma extStdPiG3_even_nonisotropic (K : Type*) [Field K] [CharZero K]
    (i : Fin 4) (hi : i ≠ 2) : bilinFormG3 K (extStdPiG3 K i) (extStdPiG3 K i) ≠ 0 := by
  fin_cases i
  · simp [extStdPiG3, bilinFormG3_apply, ε₂G3, ε₃G3, vg3_coe_sub]; norm_num
  · simp [extStdPiG3, bilinFormG3_apply, ε₂G3, vg3_coe_neg]; norm_num
  · exact absurd rfl hi
  · simp [extStdPiG3, bilinFormG3_apply, δG3, vg3_coe_neg, vg3_coe_smul]

private lemma extStdPiG3_two_isotropic (K : Type*) [Field K] [CharZero K] :
    bilinFormG3 K (extStdPiG3 K 2) (extStdPiG3 K 2) = 0 := by
  simp [extStdPiG3, bilinFormG3_apply, δG3, ε₁G3, vg3_coe_sub]; norm_num

/-- Each of the 4 reflections is involutive on `fundamentalSystemsG3 K`. -/
theorem reflFinsetG3_involutive (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    (i : Fin 4) {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K) :
    reflFinsetG3 K i (reflFinsetG3 K i F) = F := by
  fin_cases i
  · exact LieSuperalgebra.evenRootReflectionFinset_involutive (bilinFormG3_isSymm K)
      (extStdPiG3_even_nonisotropic K 0 (by decide)) F
  · exact LieSuperalgebra.evenRootReflectionFinset_involutive (bilinFormG3_isSymm K)
      (extStdPiG3_even_nonisotropic K 1 (by decide)) F
  · exact LieSuperalgebra.oddRootReflectionFinset_involutive (extStdPiG3_two_isotropic K)
      (fun _ hx ↦ fundamentalSystemsG3_no_opp K hF hx)
  · exact LieSuperalgebra.evenRootReflectionFinset_involutive (bilinFormG3_isSymm K)
      (extStdPiG3_even_nonisotropic K 3 (by decide)) F

/-- The 4 involutive generators of the super Weyl group acting on `fundamentalSystemsG3 K`. -/
def genG3 (K : Type*) [Field K] [DecidableEq K] [CharZero K] (i : Fin 4) :
    Equiv.Perm (fundamentalSystemsG3 K) where
  toFun F := ⟨reflFinsetG3 K i F.1, reflFinsetG3_mem_fundamentalSystemsG3 K i F.2⟩
  invFun F := ⟨reflFinsetG3 K i F.1, reflFinsetG3_mem_fundamentalSystemsG3 K i F.2⟩
  left_inv F := Subtype.ext (reflFinsetG3_involutive K i F.2)
  right_inv F := Subtype.ext (reflFinsetG3_involutive K i F.2)

theorem genG3_mul_self (K : Type*) [Field K] [DecidableEq K] [CharZero K] (i : Fin 4) :
    genG3 K i * genG3 K i = 1 :=
  Equiv.Perm.ext fun F ↦ Subtype.ext (reflFinsetG3_involutive K i F.2)

private def vIntStdTriple : TripleG3 :=
  (vIntSub vIntδ vIntε₁, vIntSub vIntε₂ vIntε₃, vIntNeg vIntε₂)

private def vIntStdPi : Finset VIntG3 := tripleToFinset vIntStdTriple

private lemma stdPiG3_eq_map (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    stdPiG3 K = vIntStdPi.map (vIntToVG3 K) := by
  simp only [stdPiG3, vIntStdPi, vIntStdTriple, tripleToFinset, Finset.map_insert,
    Finset.map_singleton, vIntToVG3_δ, vIntToVG3_ε₁, vIntToVG3_ε₂, vIntToVG3_ε₃,
    vIntToVG3_sub, vIntToVG3_neg]

/-- The 4 generators `genG3 K 0`, `genG3 K 1`, `genG3 K 2`, `genG3 K 3` are pairwise distinct. -/
theorem genG3_injective (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    Function.Injective (genG3 K) := by
  intro i j hij
  have hval := congrArg (fun g : Equiv.Perm (fundamentalSystemsG3 K) ↦
    (g ⟨stdPiG3 K, stdPiG3_mem_fundamentalSystemsG3 K⟩).1) hij
  dsimp only [genG3, Equiv.coe_fn_mk] at hval
  rw [stdPiG3_eq_map, reflFinsetG3_map, reflFinsetG3_map] at hval
  have hint := Finset.map_injective (vIntToVG3 K) hval
  simp only [vIntStdPi, ← tripleToFinset_tripleRefl, ← tripleEq_iff] at hint
  clear hij hval; revert i j hint; decide

/-- The super Weyl group $\wsc(G(3))$ generated by the 4 reflections in `extStdPiG3 K`. -/
def superWeylGroupG3 (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    Subgroup (Equiv.Perm (fundamentalSystemsG3 K)) := LieSuperalgebra.superWeylGroup (genG3 K)

end FundamentalSystems

/-! ### Orbit orders and Coxeter graph of $G(3)$ (Section 4.2) -/

section CoxeterGraph

private def tripleStep12 (t : TripleG3) : TripleG3 := tripleRefl 1 (tripleRefl 2 t)
private def tripleStep32 (t : TripleG3) : TripleG3 := tripleRefl 3 (tripleRefl 2 t)

private lemma step01G3_apply (K : Type*) [Field K] [DecidableEq K]
    (F : Finset (VG3 K)) :
    reflFinsetG3 K 0 (reflFinsetG3 K 1 F) =
      F.image (fun v ↦
        LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 0)
          (LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 1) v)) := by
  simp only [reflFinsetG3, LieSuperalgebra.evenRootReflectionFinset_def, Finset.image_image]
  rfl

private lemma step01G3_iter (K : Type*) [Field K] [DecidableEq K]
    (k : ℕ) (F : Finset (VG3 K)) :
    (fun S ↦ reflFinsetG3 K 0 (reflFinsetG3 K 1 S))^[k] F =
      F.image ((fun u ↦ LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 0)
        (LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 1) u))^[k]) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ', ← Finset.image_image, ih,
        step01G3_apply]

private lemma r0_r1_period6 (K : Type*) [Field K] [CharZero K] (v : VG3 K) :
    (fun u ↦ LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 0)
      (LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 1) u))^[6] v = v := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  ext i; fin_cases i <;> simp [r0_apply, r1_apply]

/-- Order of
$\widehat{r}_{\varepsilon_2 - \varepsilon_3} \cdot \widehat{r}_{-\varepsilon_2}$ is `6`. -/
theorem orderOf_genG3_zero_mul_one (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    orderOf (genG3 K 0 * genG3 K 1) = 6 := by
  refine LieSuperalgebra.orderOf_perm_eq_of_witnesses (genG3 K 0 * genG3 K 1) (by decide) ?_ ?_
  · intro F; apply Subtype.ext
    have hiter : ∀ k : ℕ, ((genG3 K 0 * genG3 K 1)^[k] F).1 =
        (fun S ↦ reflFinsetG3 K 0 (reflFinsetG3 K 1 S))^[k] F.1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change reflFinsetG3 K 0 (reflFinsetG3 K 1 _) = reflFinsetG3 K 0 (reflFinsetG3 K 1 _)
          rw [ih]
    have h6 : (fun u ↦ LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 0)
        (LieSuperalgebra.evenRootReflection (bilinFormG3 K) (extStdPiG3 K 1) u))^[6] = id :=
      funext (r0_r1_period6 K)
    rw [hiter 6, step01G3_iter, h6, Finset.image_id]
  · intro p hp hp6
    have hp_cases : p = 2 ∨ p = 3 := by
      have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hp6
      interval_cases p <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide) | omega
    have hstd := stdPiG3_eq_map K
    refine ⟨⟨stdPiG3 K, stdPiG3_mem_fundamentalSystemsG3 K⟩, ?_⟩
    rcases hp_cases with rfl | rfl <;>
      simp only [Nat.iterate, Equiv.Perm.coe_mul, Function.comp_apply, genG3, Equiv.coe_fn_mk,
        hstd, reflFinsetG3_map] <;>
      intro heq <;> have hint := Finset.map_injective (vIntToVG3 K) (Subtype.mk.inj heq) <;>
      simp only [vIntStdPi, ← tripleToFinset_tripleRefl, ← tripleEq_iff] at hint <;>
      revert hint <;> decide

private lemma orderOf_genG3_eq_two_of_comm (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {i j : Fin 4} (hij : i ≠ j) (hcomm : genG3 K i * genG3 K j = genG3 K j * genG3 K i) :
    orderOf (genG3 K i * genG3 K j) = 2 := by
  have hsq : (genG3 K i * genG3 K j) ^ 2 = 1 := by
    calc (genG3 K i * genG3 K j) ^ 2
        = (genG3 K i * genG3 K j) * (genG3 K j * genG3 K i) := by rw [sq, hcomm]
      _ = genG3 K i * ((genG3 K j * genG3 K j) * genG3 K i) := by simp [mul_assoc]
      _ = 1 := by rw [genG3_mul_self, one_mul, genG3_mul_self]
  have hne : genG3 K i * genG3 K j ≠ 1 := by
    intro h1; have heq : genG3 K i = genG3 K j := by
      calc genG3 K i = (genG3 K i * genG3 K j) * genG3 K j := by
            rw [mul_assoc, genG3_mul_self, mul_one]
        _ = genG3 K j := by rw [h1, one_mul]
    exact hij (genG3_injective K heq)
  exact orderOf_eq_prime hsq hne

/-- Order of
$\widehat{r}_{\varepsilon_2 - \varepsilon_3} \cdot \widehat{r}_{\delta - \varepsilon_1}$ is `2`. -/
theorem orderOf_genG3_zero_mul_two (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    orderOf (genG3 K 0 * genG3 K 2) = 2 := by
  have horth : bilinFormG3 K (extStdPiG3 K 0) (extStdPiG3 K 2) = 0 := by
    simp [extStdPiG3, bilinFormG3_apply, δG3, ε₁G3, ε₂G3, ε₃G3, vg3_coe_sub]; norm_num
  refine orderOf_genG3_eq_two_of_comm K (by decide) (Equiv.Perm.ext fun F ↦ Subtype.ext ?_)
  exact LieSuperalgebra.evenRootReflectionFinset_comm_odd (bilinFormG3_isSymm K)
    (extStdPiG3_even_nonisotropic K 0 (by decide)) horth F.1

/-- Order of $\widehat{r}_{\varepsilon_2 - \varepsilon_3} \cdot \widehat{r}_{-2\delta}$ is `2`. -/
theorem orderOf_genG3_zero_mul_three (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    orderOf (genG3 K 0 * genG3 K 3) = 2 := by
  have horth : bilinFormG3 K (extStdPiG3 K 0) (extStdPiG3 K 3) = 0 := by
    simp [extStdPiG3, bilinFormG3_apply, δG3, ε₂G3, ε₃G3, vg3_coe_neg, vg3_coe_smul]
  refine orderOf_genG3_eq_two_of_comm K (by decide) (Equiv.Perm.ext fun F ↦ Subtype.ext ?_)
  exact LieSuperalgebra.evenRootReflectionFinset_comm (bilinFormG3_isSymm K) horth F.1

/-- Order of $\widehat{r}_{-\varepsilon_2} \cdot \widehat{r}_{-2\delta}$ is `2`. -/
theorem orderOf_genG3_one_mul_three (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    orderOf (genG3 K 1 * genG3 K 3) = 2 := by
  have horth : bilinFormG3 K (extStdPiG3 K 1) (extStdPiG3 K 3) = 0 := by
    simp [extStdPiG3, bilinFormG3_apply, δG3, ε₂G3, vg3_coe_neg, vg3_coe_smul]
  refine orderOf_genG3_eq_two_of_comm K (by decide) (Equiv.Perm.ext fun F ↦ Subtype.ext ?_)
  exact LieSuperalgebra.evenRootReflectionFinset_comm (bilinFormG3_isSymm K) horth F.1

/-- Combined action of $\widehat{r}_{-\varepsilon_2} \circ \widehat{r}_{\delta - \varepsilon_1}$. -/
def step12G3 (K : Type*) [Field K] [DecidableEq K] (F : Finset (VG3 K)) : Finset (VG3 K) :=
  reflFinsetG3 K 1 (reflFinsetG3 K 2 F)

/-- Combined action of $\widehat{r}_{-2\delta} \circ \widehat{r}_{\delta - \varepsilon_1}$. -/
def step32G3 (K : Type*) [Field K] [DecidableEq K] (F : Finset (VG3 K)) : Finset (VG3 K) :=
  reflFinsetG3 K 3 (reflFinsetG3 K 2 F)

private def vIntStep12 (F : Finset VIntG3) : Finset VIntG3 := vIntReflFinset 1 (vIntReflFinset 2 F)
private def vIntStep32 (F : Finset VIntG3) : Finset VIntG3 := vIntReflFinset 3 (vIntReflFinset 2 F)

private lemma step12G3_map (K : Type*) [Field K] [DecidableEq K] [CharZero K] (F : Finset VIntG3) :
    step12G3 K (F.map (vIntToVG3 K)) = (vIntStep12 F).map (vIntToVG3 K) := by
  simp only [step12G3, vIntStep12, reflFinsetG3_map]

private lemma step32G3_map (K : Type*) [Field K] [DecidableEq K] [CharZero K] (F : Finset VIntG3) :
    step32G3 K (F.map (vIntToVG3 K)) = (vIntStep32 F).map (vIntToVG3 K) := by
  simp only [step32G3, vIntStep32, reflFinsetG3_map]

private lemma step12G3_iter_map (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    (k : ℕ) (F : Finset VIntG3) :
    (step12G3 K)^[k] (F.map (vIntToVG3 K)) = ((vIntStep12)^[k] F).map (vIntToVG3 K) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step12G3_map]

private lemma step32G3_iter_map (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    (k : ℕ) (F : Finset VIntG3) :
    (step32G3 K)^[k] (F.map (vIntToVG3 K)) = ((vIntStep32)^[k] F).map (vIntToVG3 K) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step32G3_map]

private lemma tripleToFinset_step12_iter (k : ℕ) (t : TripleG3) :
    tripleToFinset ((tripleStep12)^[k] t) = (vIntStep12)^[k] (tripleToFinset t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      tripleStep12, vIntStep12, tripleToFinset_tripleRefl, tripleToFinset_tripleRefl]

private lemma tripleToFinset_step32_iter (k : ℕ) (t : TripleG3) :
    tripleToFinset ((tripleStep32)^[k] t) = (vIntStep32)^[k] (tripleToFinset t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      tripleStep32, vIntStep32, tripleToFinset_tripleRefl, tripleToFinset_tripleRefl]

private lemma step12G3_pair_period6 (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {s : K} (hs : s ∈ ({1, -1} : Finset K)) (u₁ v₁ w₁ u₂ v₂ w₂ : VIntG3)
    (h1 : ∀ c : Bool, let t : TripleG3 := (vIntSign c u₁, vIntSign c v₁, vIntSign c w₁)
      tripleEq ((tripleStep12)^[6] t) t = true ∧
      tripleEq ((tripleStep12)^[2] t) t = false ∧ tripleEq ((tripleStep12)^[3] t) t = false)
    (h2 : ∀ c : Bool, let t : TripleG3 := (vIntSign c u₂, vIntSign c v₂, vIntSign c w₂)
      tripleEq ((tripleStep12)^[6] t) t = true ∧
      tripleEq ((tripleStep12)^[2] t) t = false ∧ tripleEq ((tripleStep12)^[3] t) t = false) :
    let F₁ : Finset (VG3 K) := {s • vIntToVG3 K u₁, s • vIntToVG3 K v₁, s • vIntToVG3 K w₁}
    let F₂ : Finset (VG3 K) := {s • vIntToVG3 K u₂, s • vIntToVG3 K v₂, s • vIntToVG3 K w₂}
    (step12G3 K)^[6] F₁ = F₁ ∧ (step12G3 K)^[2] F₁ ≠ F₁ ∧ (step12G3 K)^[3] F₁ ≠ F₁ ∧
      (step12G3 K)^[6] F₂ = F₂ ∧ (step12G3 K)^[2] F₂ ≠ F₂ ∧ (step12G3 K)^[3] F₂ ≠ F₂ := by
  have hb : ∃ b : Bool, (if b then (1 : K) else -1) = s := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  rcases hb with ⟨b, rfl⟩
  have hm (u v w : VIntG3) :
      ({(if b then (1 : K) else -1) • vIntToVG3 K u, (if b then (1 : K) else -1) • vIntToVG3 K v,
        (if b then (1 : K) else -1) • vIntToVG3 K w} : Finset (VG3 K)) =
        (tripleToFinset (vIntSign b u, vIntSign b v, vIntSign b w)).map (vIntToVG3 K) := by
    simp only [tripleToFinset, Finset.map_insert, Finset.map_singleton, vIntToVG3_sign]
  dsimp only; rw [hm u₁ v₁ w₁, hm u₂ v₂ w₂]
  simp only [step12G3_iter_map, ne_eq, (Finset.map_injective (vIntToVG3 K)).eq_iff,
    ← tripleToFinset_step12_iter]
  obtain ⟨a1, a2, a3⟩ := h1 b; obtain ⟨b1, b2, b3⟩ := h2 b
  exact ⟨(tripleEq_iff _ _).mp a1,
    mt (tripleEq_iff _ _).mpr (Bool.eq_false_iff.mp a2),
    mt (tripleEq_iff _ _).mpr (Bool.eq_false_iff.mp a3),
    (tripleEq_iff _ _).mp b1,
    mt (tripleEq_iff _ _).mpr (Bool.eq_false_iff.mp b2),
    mt (tripleEq_iff _ _).mpr (Bool.eq_false_iff.mp b3)⟩

/-- Section 4.2 Case (i): `{s(δ - ε₁), s(-ε₂), s(ε₂ - ε₃)}` and
`{s(δ - ε₁), s(-ε₂), s(-δ + ε₂)}` (`s ∈ {1, -1}`) have exact period `6`. -/
theorem step12G3_case_i (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {s : K} (hs : s ∈ ({1, -1} : Finset K)) :
    let F₁ : Finset (VG3 K) := {s • (δG3 K - ε₁G3 K), s • (-ε₂G3 K), s • (ε₂G3 K - ε₃G3 K)}
    let F₂ : Finset (VG3 K) := {s • (δG3 K - ε₁G3 K), s • (-ε₂G3 K), s • (-δG3 K + ε₂G3 K)}
    (step12G3 K)^[6] F₁ = F₁ ∧ (step12G3 K)^[2] F₁ ≠ F₁ ∧ (step12G3 K)^[3] F₁ ≠ F₁ ∧
      (step12G3 K)^[6] F₂ = F₂ ∧ (step12G3 K)^[2] F₂ ≠ F₂ ∧ (step12G3 K)^[3] F₂ ≠ F₂ := by
  have h := step12G3_pair_period6 K hs
    (vIntSub vIntδ vIntε₁) (vIntNeg vIntε₂) (vIntSub vIntε₂ vIntε₃)
    (vIntSub vIntδ vIntε₁) (vIntNeg vIntε₂) (vIntAdd (vIntNeg vIntδ) vIntε₂)
    (fun c ↦ by cases c <;> decide) (fun c ↦ by cases c <;> decide)
  dsimp only at h ⊢
  simp only [vIntToVG3_sub, vIntToVG3_add, vIntToVG3_neg, vIntToVG3_δ,
    vIntToVG3_ε₁, vIntToVG3_ε₂, vIntToVG3_ε₃] at h
  exact h

/-- Section 4.2 Case (ii): `{s(δ - ε₁), s(-δ - ε₃), s(ε₃ - ε₂)}` and
`{s(δ - ε₁), s(-δ - ε₃), s(ε₁ - ε₂)}` (`s ∈ {1, -1}`) have exact period `6`. -/
theorem step12G3_case_ii (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {s : K} (hs : s ∈ ({1, -1} : Finset K)) :
    let F₁ : Finset (VG3 K) := {s • (δG3 K - ε₁G3 K), s • (-δG3 K - ε₃G3 K), s • (ε₃G3 K - ε₂G3 K)}
    let F₂ : Finset (VG3 K) := {s • (δG3 K - ε₁G3 K), s • (-δG3 K - ε₃G3 K), s • (ε₁G3 K - ε₂G3 K)}
    (step12G3 K)^[6] F₁ = F₁ ∧ (step12G3 K)^[2] F₁ ≠ F₁ ∧ (step12G3 K)^[3] F₁ ≠ F₁ ∧
      (step12G3 K)^[6] F₂ = F₂ ∧ (step12G3 K)^[2] F₂ ≠ F₂ ∧ (step12G3 K)^[3] F₂ ≠ F₂ := by
  have h := step12G3_pair_period6 K hs
    (vIntSub vIntδ vIntε₁) (vIntSub (vIntNeg vIntδ) vIntε₃) (vIntSub vIntε₃ vIntε₂)
    (vIntSub vIntδ vIntε₁) (vIntSub (vIntNeg vIntδ) vIntε₃) (vIntSub vIntε₁ vIntε₂)
    (fun c ↦ by cases c <;> decide) (fun c ↦ by cases c <;> decide)
  dsimp only at h ⊢
  simp only [vIntToVG3_sub, vIntToVG3_neg, vIntToVG3_δ,
    vIntToVG3_ε₁, vIntToVG3_ε₂, vIntToVG3_ε₃] at h
  exact h

/-- Section 4.2 Case (iii): `{s(δ + ε₃), s(ε₁ - ε₂), sε₂}` and
`{s(δ + ε₃), sε₂, s(-δ - ε₂)}` (`s ∈ {1, -1}`) have exact period `6`. -/
theorem step12G3_case_iii (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {s : K} (hs : s ∈ ({1, -1} : Finset K)) :
    let F₁ : Finset (VG3 K) := {s • (δG3 K + ε₃G3 K), s • (ε₁G3 K - ε₂G3 K), s • ε₂G3 K}
    let F₂ : Finset (VG3 K) := {s • (δG3 K + ε₃G3 K), s • ε₂G3 K, s • (-δG3 K - ε₂G3 K)}
    (step12G3 K)^[6] F₁ = F₁ ∧ (step12G3 K)^[2] F₁ ≠ F₁ ∧ (step12G3 K)^[3] F₁ ≠ F₁ ∧
      (step12G3 K)^[6] F₂ = F₂ ∧ (step12G3 K)^[2] F₂ ≠ F₂ ∧ (step12G3 K)^[3] F₂ ≠ F₂ := by
  have h := step12G3_pair_period6 K hs
    (vIntAdd vIntδ vIntε₃) (vIntSub vIntε₁ vIntε₂) vIntε₂
    (vIntAdd vIntδ vIntε₃) vIntε₂ (vIntSub (vIntNeg vIntδ) vIntε₂)
    (fun c ↦ by cases c <;> decide) (fun c ↦ by cases c <;> decide)
  dsimp only at h ⊢
  simp only [vIntToVG3_sub, vIntToVG3_add, vIntToVG3_neg, vIntToVG3_δ,
    vIntToVG3_ε₁, vIntToVG3_ε₂, vIntToVG3_ε₃] at h
  exact h

private def hasPm (x : VIntG3) (t : TripleG3) : Bool := tripleMem x t || tripleMem (vIntNeg x) t

private lemma hasPm_iff (x : VIntG3) (t : TripleG3) :
    hasPm x t = true ↔ x ∈ tripleToFinset t ∨ vIntNeg x ∈ tripleToFinset t := by
  simp [hasPm, tripleMem_iff]

private lemma not_hasPm_iff (x : VIntG3) (t : TripleG3) :
    hasPm x t = false ↔ x ∉ tripleToFinset t ∧ vIntNeg x ∉ tripleToFinset t := by
  rw [← Bool.not_eq_true, hasPm_iff, not_or]

private lemma vIntStep12_case_iv_aux :
    allParamListG3.all (fun p ↦ let t := vIntTriple p
      !(hasPm vIntBeta2 t && !hasPm vIntε₂ t && !hasPm (vIntAdd vIntδ vIntε₃) t) ||
        (tripleEq ((tripleStep12)^[4] t) t && !tripleEq ((tripleStep12)^[2] t) t)) = true := by
  decide

private lemma vIntStep12_case_v_aux :
    allParamListG3.all (fun p ↦ let t := vIntTriple p
      !(hasPm (vIntAdd vIntδ vIntε₃) t && !hasPm vIntε₂ t && !hasPm vIntBeta2 t) ||
        (tripleEq ((tripleStep12)^[4] t) t && !tripleEq ((tripleStep12)^[2] t) t)) = true := by
  decide

private lemma vIntStep12_case_vi_aux :
    allParamListG3.all (fun p ↦ let t := vIntTriple p
      !(!hasPm vIntBeta2 t && !hasPm (vIntAdd vIntδ vIntε₃) t) ||
        tripleEq ((tripleStep12)^[2] t) t) = true := by decide

private lemma vIntStep12_period12_case (c : Fin 8) (b : Bool) :
    (caseSignParams c b).all (fun p ↦
      tripleEq ((tripleStep12)^[12] (vIntTriple p)) (vIntTriple p)) = true := by
  fin_cases c <;> cases b <;> decide

private lemma vIntStep12_period12 (p : Fin 8 × Bool × Equiv.Perm (Fin 3)) :
    (vIntStep12)^[12] (vIntFundSys p) = vIntFundSys p := by
  have hall : allParamListG3.all (fun q ↦
      tripleEq ((tripleStep12)^[12] (vIntTriple q)) (vIntTriple q)) = true := by
    rw [allParamListG3, List.all_flatMap, List.all_eq_true]
    intro c _; rw [List.all_flatMap, List.all_eq_true]
    intro b _; exact vIntStep12_period12_case c b
  have h := List.all_eq_true.mp hall p (mem_allParamListG3 p)
  simpa only [vIntFundSys, ← tripleToFinset_step12_iter, ← tripleEq_iff] using h

private lemma vIntToVG3_beta2 (K : Type*) [Field K] [CharZero K] :
    vIntToVG3 K vIntBeta2 = δG3 K - ε₁G3 K := by
  simp [vIntBeta2, vIntToVG3_sub, vIntToVG3_δ, vIntToVG3_ε₁]

private lemma vIntToVG3_δε₃ (K : Type*) [Field K] [CharZero K] :
    vIntToVG3 K (vIntAdd vIntδ vIntε₃) = δG3 K + ε₃G3 K := by
  simp [vIntToVG3_add, vIntToVG3_δ, vIntToVG3_ε₃]

private lemma vIntToVG3_δε₁ (K : Type*) [Field K] [CharZero K] :
    vIntToVG3 K (vIntAdd vIntδ vIntε₁) = δG3 K + ε₁G3 K := by
  simp [vIntToVG3_add, vIntToVG3_δ, vIntToVG3_ε₁]

/-- Section 4.2 Case (iv): any fundamental system containing `±(δ - ε₁)` and neither `±ε₂` nor
`±(δ + ε₃)` has exact period `4`. -/
theorem step12G3_case_iv (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K)
    (h1 : δG3 K - ε₁G3 K ∈ F ∨ -(δG3 K - ε₁G3 K) ∈ F)
    (h2 : ε₂G3 K ∉ F ∧ -ε₂G3 K ∉ F) (h3 : δG3 K + ε₃G3 K ∉ F ∧ -(δG3 K + ε₃G3 K) ∉ F) :
    (step12G3 K)^[4] F = F ∧ (step12G3 K)^[2] F ≠ F := by
  rcases exists_param_of_mem_fundamentalSystemsG3 K hF with ⟨p, rfl⟩
  simp only [← vIntToVG3_beta2 K, ← vIntToVG3_ε₂ K, ← vIntToVG3_δε₃ K, ← vIntToVG3_neg,
    Finset.mem_map'] at h1 h2 h3
  simp only [step12G3_iter_map, ne_eq, (Finset.map_injective (vIntToVG3 K)).eq_iff]
  have h := List.all_eq_true.mp vIntStep12_case_iv_aux p (mem_allParamListG3 p)
  have hb1 : hasPm vIntBeta2 (vIntTriple p) = true := (hasPm_iff _ _).mpr h1
  have hb2 : hasPm vIntε₂ (vIntTriple p) = false := (not_hasPm_iff _ _).mpr h2
  have hb3 : hasPm (vIntAdd vIntδ vIntε₃) (vIntTriple p) = false := (not_hasPm_iff _ _).mpr h3
  simp only [hb1, hb2, hb3, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, tripleEq_iff,
    tripleToFinset_step12_iter] at h
  exact h

/-- Section 4.2 Case (v): any fundamental system containing `±(δ + ε₃)` and neither `±ε₂` nor
`±(δ - ε₁)` has exact period `4`. -/
theorem step12G3_case_v (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K)
    (h1 : δG3 K + ε₃G3 K ∈ F ∨ -(δG3 K + ε₃G3 K) ∈ F)
    (h2 : ε₂G3 K ∉ F ∧ -ε₂G3 K ∉ F) (h3 : δG3 K - ε₁G3 K ∉ F ∧ -(δG3 K - ε₁G3 K) ∉ F) :
    (step12G3 K)^[4] F = F ∧ (step12G3 K)^[2] F ≠ F := by
  rcases exists_param_of_mem_fundamentalSystemsG3 K hF with ⟨p, rfl⟩
  simp only [← vIntToVG3_beta2 K, ← vIntToVG3_ε₂ K, ← vIntToVG3_δε₃ K, ← vIntToVG3_neg,
    Finset.mem_map'] at h1 h2 h3
  simp only [step12G3_iter_map, ne_eq, (Finset.map_injective (vIntToVG3 K)).eq_iff]
  have h := List.all_eq_true.mp vIntStep12_case_v_aux p (mem_allParamListG3 p)
  have hb1 : hasPm (vIntAdd vIntδ vIntε₃) (vIntTriple p) = true := (hasPm_iff _ _).mpr h1
  have hb2 : hasPm vIntε₂ (vIntTriple p) = false := (not_hasPm_iff _ _).mpr h2
  have hb3 : hasPm vIntBeta2 (vIntTriple p) = false := (not_hasPm_iff _ _).mpr h3
  simp only [hb1, hb2, hb3, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, tripleEq_iff,
    tripleToFinset_step12_iter] at h
  exact h

/-- Section 4.2 Case (vi): any fundamental system containing none of `±(δ - ε₁)` and `±(δ + ε₃)`
is fixed by `(step12G3 K)^[2]`. -/
theorem step12G3_case_vi (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K)
    (h1 : δG3 K - ε₁G3 K ∉ F ∧ -(δG3 K - ε₁G3 K) ∉ F)
    (h2 : δG3 K + ε₃G3 K ∉ F ∧ -(δG3 K + ε₃G3 K) ∉ F) :
    (step12G3 K)^[2] F = F := by
  rcases exists_param_of_mem_fundamentalSystemsG3 K hF with ⟨p, rfl⟩
  simp only [← vIntToVG3_beta2 K, ← vIntToVG3_δε₃ K, ← vIntToVG3_neg, Finset.mem_map'] at h1 h2
  simp only [step12G3_iter_map, (Finset.map_injective (vIntToVG3 K)).eq_iff]
  have h := List.all_eq_true.mp vIntStep12_case_vi_aux p (mem_allParamListG3 p)
  have hb1 : hasPm vIntBeta2 (vIntTriple p) = false := (not_hasPm_iff _ _).mpr h1
  have hb2 : hasPm (vIntAdd vIntδ vIntε₃) (vIntTriple p) = false := (not_hasPm_iff _ _).mpr h2
  simp only [hb1, hb2, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
    tripleEq_iff, tripleToFinset_step12_iter] at h
  exact h

/-- Order of $\widehat{r}_{-\varepsilon_2} \cdot \widehat{r}_{\delta - \varepsilon_1}$ is `12`. -/
theorem orderOf_genG3_one_mul_two (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    orderOf (genG3 K 1 * genG3 K 2) = 12 := by
  refine LieSuperalgebra.orderOf_perm_eq_of_witnesses (genG3 K 1 * genG3 K 2) (by decide) ?_ ?_
  · intro F; rcases exists_param_of_mem_fundamentalSystemsG3 K F.2 with ⟨p, hF_eq⟩
    apply Subtype.ext
    have hiter : ∀ k : ℕ, ((genG3 K 1 * genG3 K 2)^[k] F).1 = (step12G3 K)^[k] F.1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change step12G3 K _ = step12G3 K _; rw [ih]
    rw [hiter 12, hF_eq]
    simp only [step12G3_iter_map, (Finset.map_injective (vIntToVG3 K)).eq_iff]
    exact vIntStep12_period12 p
  · intro p hp hp12
    have hp_cases : p = 2 ∨ p = 3 := by
      have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hp12
      interval_cases p <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide) | omega
    rcases hp_cases with rfl | rfl
    · let F_iv : Finset (VG3 K) := fundamentalSystemCase2G3 K 1 (Equiv.swap 1 2)
      have hmem : F_iv ∈ fundamentalSystemsG3 K :=
        Finset.mem_image.mpr ⟨(1, true, Equiv.swap 1 2), Finset.mem_univ _, rfl⟩
      have hF_iv_map : F_iv = (vIntFundSys (1, true, Equiv.swap 1 2)).map (vIntToVG3 K) := by
        simpa [F_iv, fundSysByParam] using fundSysByParam_eq_map K (1, true, Equiv.swap 1 2)
      refine ⟨⟨F_iv, hmem⟩, ?_⟩
      simp only [Nat.iterate, Equiv.Perm.coe_mul, Function.comp_apply, genG3, Equiv.coe_fn_mk,
        hF_iv_map, reflFinsetG3_map]
      intro heq; have hint := Finset.map_injective (vIntToVG3 K) (Subtype.mk.inj heq)
      simp only [vIntFundSys, ← tripleToFinset_tripleRefl, ← tripleEq_iff] at hint
      revert hint; decide
    · have hstd := stdPiG3_eq_map K
      refine ⟨⟨stdPiG3 K, stdPiG3_mem_fundamentalSystemsG3 K⟩, ?_⟩
      simp only [Nat.iterate, Equiv.Perm.coe_mul, Function.comp_apply, genG3, Equiv.coe_fn_mk,
        hstd, reflFinsetG3_map]
      intro heq; have hint := Finset.map_injective (vIntToVG3 K) (Subtype.mk.inj heq)
      simp only [vIntStdPi, ← tripleToFinset_tripleRefl, ← tripleEq_iff] at hint
      revert hint; decide

private lemma vIntStep32_trivial_aux :
    allParamListG3.all (fun p ↦ let t := vIntTriple p
      !(!hasPm vIntBeta2 t && !hasPm (vIntAdd vIntδ vIntε₁) t) ||
        tripleEq ((tripleStep32)^[2] t) t) = true := by decide

private lemma vIntStep32_case_i_aux :
    allParamListG3.all (fun p ↦ let t := vIntTriple p
      !hasPm vIntBeta2 t ||
        (tripleEq ((tripleStep32)^[4] t) t && !tripleEq ((tripleStep32)^[2] t) t)) = true := by
  decide

private lemma vIntStep32_case_ii_aux :
    allParamListG3.all (fun p ↦ let t := vIntTriple p
      !hasPm (vIntAdd vIntδ vIntε₁) t ||
        (tripleEq ((tripleStep32)^[4] t) t && !tripleEq ((tripleStep32)^[2] t) t)) = true := by
  decide

private lemma vIntStep32_period4_aux :
    allParamListG3.all (fun p ↦
      tripleEq ((tripleStep32)^[4] (vIntTriple p)) (vIntTriple p)) = true := by decide

/-- Section 4.2 trivial case for
$\widehat{r}_{-2\delta} \cdot \widehat{r}_{\delta - \varepsilon_1}$. -/
theorem step32G3_case_trivial (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K)
    (h1 : δG3 K - ε₁G3 K ∉ F ∧ -(δG3 K - ε₁G3 K) ∉ F)
    (h2 : δG3 K + ε₁G3 K ∉ F ∧ -(δG3 K + ε₁G3 K) ∉ F) : (step32G3 K)^[2] F = F := by
  rcases exists_param_of_mem_fundamentalSystemsG3 K hF with ⟨p, rfl⟩
  simp only [← vIntToVG3_beta2 K, ← vIntToVG3_δε₁ K, ← vIntToVG3_neg, Finset.mem_map'] at h1 h2
  simp only [step32G3_iter_map, (Finset.map_injective (vIntToVG3 K)).eq_iff]
  have h := List.all_eq_true.mp vIntStep32_trivial_aux p (mem_allParamListG3 p)
  have hb1 : hasPm vIntBeta2 (vIntTriple p) = false := (not_hasPm_iff _ _).mpr h1
  have hb2 : hasPm (vIntAdd vIntδ vIntε₁) (vIntTriple p) = false := (not_hasPm_iff _ _).mpr h2
  simp only [hb1, hb2, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
    tripleEq_iff, tripleToFinset_step32_iter] at h
  exact h

/-- Section 4.2 Case (i): any fundamental system containing `±(δ - ε₁)` has exact period `4`
under $\widehat{r}_{-2\delta} \cdot \widehat{r}_{\delta - \varepsilon_1}$. -/
theorem step32G3_case_i (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K)
    (h1 : δG3 K - ε₁G3 K ∈ F ∨ -(δG3 K - ε₁G3 K) ∈ F) :
    (step32G3 K)^[4] F = F ∧ (step32G3 K)^[2] F ≠ F := by
  rcases exists_param_of_mem_fundamentalSystemsG3 K hF with ⟨p, rfl⟩
  simp only [← vIntToVG3_beta2 K, ← vIntToVG3_neg, Finset.mem_map'] at h1
  simp only [step32G3_iter_map, ne_eq, (Finset.map_injective (vIntToVG3 K)).eq_iff]
  have h := List.all_eq_true.mp vIntStep32_case_i_aux p (mem_allParamListG3 p)
  have hb1 : hasPm vIntBeta2 (vIntTriple p) = true := (hasPm_iff _ _).mpr h1
  simp only [hb1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, tripleEq_iff, tripleToFinset_step32_iter] at h
  exact h

/-- Section 4.2 Case (ii): any fundamental system containing `±(δ + ε₁)` has exact period `4`
under $\widehat{r}_{-2\delta} \cdot \widehat{r}_{\delta - \varepsilon_1}$. -/
theorem step32G3_case_ii (K : Type*) [Field K] [DecidableEq K] [CharZero K]
    {F : Finset (VG3 K)} (hF : F ∈ fundamentalSystemsG3 K)
    (h1 : δG3 K + ε₁G3 K ∈ F ∨ -(δG3 K + ε₁G3 K) ∈ F) :
    (step32G3 K)^[4] F = F ∧ (step32G3 K)^[2] F ≠ F := by
  rcases exists_param_of_mem_fundamentalSystemsG3 K hF with ⟨p, rfl⟩
  simp only [← vIntToVG3_δε₁ K, ← vIntToVG3_neg, Finset.mem_map'] at h1
  simp only [step32G3_iter_map, ne_eq, (Finset.map_injective (vIntToVG3 K)).eq_iff]
  have h := List.all_eq_true.mp vIntStep32_case_ii_aux p (mem_allParamListG3 p)
  have hb1 : hasPm (vIntAdd vIntδ vIntε₁) (vIntTriple p) = true := (hasPm_iff _ _).mpr h1
  simp only [hb1, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, tripleEq_iff, tripleToFinset_step32_iter] at h
  exact h

/-- Order of $\widehat{r}_{-2\delta} \cdot \widehat{r}_{\delta - \varepsilon_1}$ is `4`. -/
theorem orderOf_genG3_three_mul_two (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    orderOf (genG3 K 3 * genG3 K 2) = 4 := by
  refine LieSuperalgebra.orderOf_perm_eq_of_witnesses (genG3 K 3 * genG3 K 2) (by decide) ?_ ?_
  · intro F; rcases exists_param_of_mem_fundamentalSystemsG3 K F.2 with ⟨p, hF_eq⟩
    apply Subtype.ext
    have hiter : ∀ k : ℕ, ((genG3 K 3 * genG3 K 2)^[k] F).1 = (step32G3 K)^[k] F.1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          change step32G3 K _ = step32G3 K _; rw [ih]
    rw [hiter 4, hF_eq]
    simp only [step32G3_iter_map, (Finset.map_injective (vIntToVG3 K)).eq_iff]
    have h := List.all_eq_true.mp vIntStep32_period4_aux p (mem_allParamListG3 p)
    simpa only [vIntFundSys, ← tripleToFinset_step32_iter, ← tripleEq_iff] using h
  · intro p hp hp4
    have hp_eq : p = 2 := by
      have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hp4
      interval_cases p <;> first | rfl | exact absurd hp (by decide) | omega
    subst hp_eq
    have hstd := stdPiG3_eq_map K
    refine ⟨⟨stdPiG3 K, stdPiG3_mem_fundamentalSystemsG3 K⟩, ?_⟩
    simp only [Nat.iterate, Equiv.Perm.coe_mul, Function.comp_apply, genG3, Equiv.coe_fn_mk,
      hstd, reflFinsetG3_map]
    intro heq; have hint := Finset.map_injective (vIntToVG3 K) (Subtype.mk.inj heq)
    simp only [vIntStdPi, ← tripleToFinset_tripleRefl, ← tripleEq_iff] at hint
    revert hint; decide

/-- The Coxeter matrix of the super Weyl group of $G(3)$ associated to `genG3 K`. -/
noncomputable def coxeterMatrixG3 (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    CoxeterMatrix (Fin 4) :=
  LieSuperalgebra.coxeterMatrixOfInvolutions (genG3 K) (genG3_mul_self K) (genG3_injective K)

theorem coxeterMatrixG3_zero_one (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    coxeterMatrixG3 K 0 1 = 6 := orderOf_genG3_zero_mul_one K

theorem coxeterMatrixG3_one_two (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    coxeterMatrixG3 K 1 2 = 12 := orderOf_genG3_one_mul_two K

theorem coxeterMatrixG3_two_three (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    coxeterMatrixG3 K 2 3 = 4 := by
  rw [coxeterMatrixG3, LieSuperalgebra.coxeterMatrixOfInvolutions_apply]
  have hinv : (genG3 K 2 * genG3 K 3)⁻¹ = genG3 K 3 * genG3 K 2 := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (genG3_mul_self K 3),
      inv_eq_of_mul_eq_one_right (genG3_mul_self K 2)]
  rw [← orderOf_inv, hinv]; exact orderOf_genG3_three_mul_two K

theorem coxeterMatrixG3_zero_two (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    coxeterMatrixG3 K 0 2 = 2 := orderOf_genG3_zero_mul_two K

theorem coxeterMatrixG3_zero_three (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    coxeterMatrixG3 K 0 3 = 2 := orderOf_genG3_zero_mul_three K

theorem coxeterMatrixG3_one_three (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    coxeterMatrixG3 K 1 3 = 2 := orderOf_genG3_one_mul_three K

/-- The explicit $4 \times 4$ Coxeter matrix of $\wsc(G(3))$ corresponding to the labeled path
graph `0 - 1 - 2 - 3` with edge weights `6, 12, 4` and commuting non-edges `2`. -/
@[expose] def expectedCoxeterMatrixG3 : CoxeterMatrix (Fin 4) where
  M := ![
    ![1, 6, 2, 2],
    ![6, 1, 12, 2],
    ![2, 12, 1, 4],
    ![2, 2, 4, 1]]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢

theorem coxeterMatrixG3_eq (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    coxeterMatrixG3 K = expectedCoxeterMatrixG3 := by
  ext i j
  have hdiag (k : Fin 4) : coxeterMatrixG3 K k k = 1 := (coxeterMatrixG3 K).diagonal k
  have M01 := coxeterMatrixG3_zero_one K; have M12 := coxeterMatrixG3_one_two K
  have M23 := coxeterMatrixG3_two_three K; have M02 := coxeterMatrixG3_zero_two K
  have M03 := coxeterMatrixG3_zero_three K; have M13 := coxeterMatrixG3_one_three K
  have M10 : coxeterMatrixG3 K 1 0 = 6 := (coxeterMatrixG3 K).symmetric 1 0 ▸ M01
  have M21 : coxeterMatrixG3 K 2 1 = 12 := (coxeterMatrixG3 K).symmetric 2 1 ▸ M12
  have M32 : coxeterMatrixG3 K 3 2 = 4 := (coxeterMatrixG3 K).symmetric 3 2 ▸ M23
  have M20 : coxeterMatrixG3 K 2 0 = 2 := (coxeterMatrixG3 K).symmetric 2 0 ▸ M02
  have M30 : coxeterMatrixG3 K 3 0 = 2 := (coxeterMatrixG3 K).symmetric 3 0 ▸ M03
  have M31 : coxeterMatrixG3 K 3 1 = 2 := (coxeterMatrixG3 K).symmetric 3 1 ▸ M13
  fin_cases i <;> fin_cases j
  · exact hdiag 0
  · exact M01
  · exact M02
  · exact M03
  · exact M10
  · exact hdiag 1
  · exact M12
  · exact M13
  · exact M20
  · exact M21
  · exact hdiag 2
  · exact M23
  · exact M30
  · exact M31
  · exact M32
  · exact hdiag 3

/-- Canonical group homomorphism from the Coxeter group of `coxeterMatrixG3 K` onto
`superWeylGroupG3 K`. -/
noncomputable def coxeterQuotientG3 (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    (coxeterMatrixG3 K).Group →* superWeylGroupG3 K :=
  LieSuperalgebra.coxeterGroupQuotient (genG3 K) (genG3_mul_self K) (genG3_injective K)

/-- The canonical homomorphism from the Coxeter group of `coxeterMatrixG3 K` onto
`superWeylGroupG3 K` is surjective. -/
theorem coxeterQuotientG3_surjective (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    Function.Surjective (coxeterQuotientG3 K) :=
  LieSuperalgebra.coxeterGroupQuotient_surjective (genG3 K) (genG3_mul_self K) (genG3_injective K)

/-- **Theorem 4.1** (`arXiv:2603.28312v2`, Section 4.2):
The Coxeter matrix `coxeterMatrixG3 K` of $\wsc(G(3))$ equals `expectedCoxeterMatrixG3`, its
Coxeter graph is the path graph `0 - 1 - 2 - 3` with edge labels `M 0 1 = 6`, `M 1 2 = 12`,
`M 2 3 = 4` (and commuting non-edges `M 0 2 = M 0 3 = M 1 3 = 2`), and `coxeterQuotientG3 K` is
surjective. -/
theorem thm_excep_g (K : Type*) [Field K] [DecidableEq K] [CharZero K] :
    coxeterMatrixG3 K = expectedCoxeterMatrixG3 ∧
    (coxeterMatrixG3 K).graph =
      SimpleGraph.fromRel (fun i j : Fin 4 ↦
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)) ∧
    coxeterMatrixG3 K 0 1 = 6 ∧
    coxeterMatrixG3 K 1 2 = 12 ∧
    coxeterMatrixG3 K 2 3 = 4 ∧
    coxeterMatrixG3 K 0 2 = 2 ∧
    coxeterMatrixG3 K 0 3 = 2 ∧
    coxeterMatrixG3 K 1 3 = 2 ∧
    Function.Surjective (coxeterQuotientG3 K) := by
  refine ⟨coxeterMatrixG3_eq K, ?_, coxeterMatrixG3_zero_one K, coxeterMatrixG3_one_two K,
    coxeterMatrixG3_two_three K, coxeterMatrixG3_zero_two K, coxeterMatrixG3_zero_three K,
    coxeterMatrixG3_one_three K, coxeterQuotientG3_surjective K⟩
  ext i j; rw [CoxeterMatrix.graph_adj, SimpleGraph.fromRel_adj, coxeterMatrixG3_eq K]
  fin_cases i <;> fin_cases j <;> simp [expectedCoxeterMatrixG3]

end CoxeterGraph

end Papers.arxiv_2603_28312
