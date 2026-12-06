module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Hanfeng Li, Ruiwen Li, "On the
   denseness of distal points", arXiv:2607.26446v1, https://arxiv.org/abs/2607.26446v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple
public import TauCeti.GroupTheory.LocallyFinite

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Hall's Universal Countable Locally Finite Group

This module constructs Philip Hall's universal countable locally finite simple group $\mathbb{H}$
(`HallGroup`) as the directed union of finite permutation groups $H_0 = S_3$ and
$H_{k+1} = \mathrm{Sym}(H_k \times \mathrm{Fin}\,2)$ under the doubled left regular embedding, and
verifies its fundamental properties (used in Section 6.2 of Su Gao, Hanfeng Li, and Ruiwen Li,
*On the denseness of distal points*, `arXiv:2607.26446v1`) under standard Lean axioms:

- **Stage tower and colimit** (`hallStage`, `hallStep`, `hallMap`, `HallGroup`, `hallIncl`):
  each `hallStep k` is an injective homomorphism landing inside
  `alternatingGroup (hallStage k × Fin 2)`.
- **Basic structure** (`instGroupHallGroup`, `instCountableHallGroup`, `instInfiniteHallGroup`,
  `instIsLocallyFiniteHallGroup`, `instIsSimpleGroupHallGroup`): `HallGroup` is a countably
  infinite locally finite simple group.
- **Universality and ultrahomogeneity** (`exists_monoidHom_injective_hallGroup`,
  `exists_conj_eq_of_mulEquiv_finite_subgroup`): every finite group embeds into `HallGroup`, and
  every isomorphism between two finite subgroups of `HallGroup` is realized by conjugation in
  `HallGroup`.
-/

public section

open Function

namespace Papers.arxiv_2607_26446

/-! ### 1. Inductive Stage Tower and Embeddings into Alternating Subgroups -/

/-- The $k$-th finite stage $H_k$ of Hall's tower, starting with $H_0 = S_3$ and iterating
$H_{k+1} = \mathrm{Sym}(H_k \times \mathrm{Fin}\,2)$. -/
@[expose] def hallStage : ℕ → Type
  | 0 => Equiv.Perm (Fin 3)
  | k + 1 => Equiv.Perm (hallStage k × Fin 2)

/-- Group structure on each stage `hallStage k`. -/
instance instGroupHallStage : ∀ k : ℕ, Group (hallStage k)
  | 0 => Equiv.Perm.permGroup
  | _ + 1 => Equiv.Perm.permGroup

/-- Finite-type and decidable-equality data for `hallStage k`. -/
noncomputable def hallStageFin : ∀ k : ℕ, Fintype (hallStage k) × DecidableEq (hallStage k)
  | 0 => ⟨inferInstanceAs (Fintype (Equiv.Perm (Fin 3))),
      inferInstanceAs (DecidableEq (Equiv.Perm (Fin 3)))⟩
  | k + 1 =>
    let _ := (hallStageFin k).1
    let _ := (hallStageFin k).2
    ⟨inferInstanceAs (Fintype (Equiv.Perm (hallStage k × Fin 2))),
      inferInstanceAs (DecidableEq (Equiv.Perm (hallStage k × Fin 2)))⟩

/-- Finite-type instance on each stage `hallStage k`. -/
noncomputable instance instFintypeHallStage (k : ℕ) : Fintype (hallStage k) :=
  (hallStageFin k).1

/-- Decidable equality on each stage `hallStage k`. -/
noncomputable instance instDecidableEqHallStage (k : ℕ) : DecidableEq (hallStage k) :=
  (hallStageFin k).2

/-- Explicit group isomorphism identifying `hallStage (k + 1)` with
`Equiv.Perm (hallStage k × Fin 2)`. -/
def hallPerm (k : ℕ) : hallStage (k + 1) ≃* Equiv.Perm (hallStage k × Fin 2) :=
  MulEquiv.refl (Equiv.Perm (hallStage k × Fin 2))

/-- Lower bound $6 \le |H_k|$ and strict growth $k < |H_k|$ for stages `hallStage k`. -/
theorem six_le_card_hallStage_and_lt (k : ℕ) :
    6 ≤ Fintype.card (hallStage k) ∧ k < Fintype.card (hallStage k) := by
  induction k with
  | zero =>
    have heq : Fintype.card (hallStage 0) = Fintype.card (Equiv.Perm (Fin 3)) :=
      Fintype.card_congr (Equiv.refl (Equiv.Perm (Fin 3)))
    rw [heq, Fintype.card_perm, Fintype.card_fin]
    decide
  | succ k ih =>
    have heq : Fintype.card (hallStage (k + 1)) =
        Fintype.card (Equiv.Perm (hallStage k × Fin 2)) :=
      Fintype.card_congr (hallPerm k).toEquiv
    have hcard : Fintype.card (hallStage (k + 1)) =
        Nat.factorial (2 * Fintype.card (hallStage k)) := by
      rw [heq, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, mul_comm]
    have hle : 2 * Fintype.card (hallStage k) ≤
        Nat.factorial (2 * Fintype.card (hallStage k)) :=
      Nat.self_le_factorial _
    omega

/-- Transition embedding $H_k \hookrightarrow H_{k+1} = \mathrm{Sym}(H_k \times \mathrm{Fin}\,2)$
acting by left multiplication on each copy of $H_k$. -/
def hallStep (k : ℕ) : hallStage k →* hallStage (k + 1) where
  toFun g := (hallPerm k).symm
    { toFun p := (g * p.1, p.2)
      invFun p := (g⁻¹ * p.1, p.2)
      left_inv p := by simp [← mul_assoc]
      right_inv p := by simp [← mul_assoc] }
  map_one' := (hallPerm k).injective <| Equiv.ext fun ⟨x, i⟩ ↦ by
    change ((1 : hallStage k) * x, i) = (x, i)
    simp
  map_mul' g₁ g₂ := (hallPerm k).injective <| Equiv.ext fun ⟨x, i⟩ ↦ by
    change ((g₁ * g₂) * x, i) = (g₁ * (g₂ * x), i)
    simp [mul_assoc]

@[simp]
theorem hallPerm_hallStep_apply (k : ℕ) (g : hallStage k) (p : hallStage k × Fin 2) :
    hallPerm k (hallStep k g) p = (g * p.1, p.2) := by rfl

/-- Injectivity of the transition map `hallStep k`. -/
theorem hallStep_injective (k : ℕ) : Injective (hallStep k) := fun g₁ g₂ h ↦ by
  have h1 := congrArg (fun σ : hallStage (k + 1) ↦ (hallPerm k σ (1, 0)).1) h
  simpa using h1

/-- Every element in the image of `hallStep k` is an even permutation in
`alternatingGroup (hallStage k × Fin 2)`. -/
theorem hallStep_mem_alternatingGroup (k : ℕ) (g : hallStage k) :
    hallPerm k (hallStep k g) ∈ alternatingGroup (hallStage k × Fin 2) := by
  let σ : Equiv.Perm (hallStage k) :=
    { toFun x := g * x
      invFun x := g⁻¹ * x
      left_inv x := by simp [← mul_assoc]
      right_inv x := by simp [← mul_assoc] }
  let p0 : hallStage k × Fin 2 → Prop := fun p ↦ p.2 = 0
  let p1 : hallStage k × Fin 2 → Prop := fun p ↦ p.2 = 1
  let e0 : hallStage k ≃ Subtype p0 :=
    { toFun x := ⟨(x, 0), rfl⟩
      invFun y := y.1.1
      left_inv _ := rfl
      right_inv y := Subtype.ext (Prod.ext rfl y.2.symm) }
  let e1 : hallStage k ≃ Subtype p1 :=
    { toFun x := ⟨(x, 1), rfl⟩
      invFun y := y.1.1
      left_inv _ := rfl
      right_inv y := Subtype.ext (Prod.ext rfl y.2.symm) }
  have hsplit : hallPerm k (hallStep k g) = σ.extendDomain e0 * σ.extendDomain e1 := by
    apply Equiv.ext
    rintro ⟨x, i⟩
    fin_cases i
    · have hp1 : ¬ p1 (x, (0 : Fin 2)) := by simp [p1]
      have he0 : Equiv.Perm.extendDomain σ e0 (x, (0 : Fin 2)) = (σ x, 0) :=
        Equiv.Perm.extendDomain_apply_image σ e0 x
      change (g * x, (0 : Fin 2)) = Equiv.Perm.extendDomain σ e0
        (Equiv.Perm.extendDomain σ e1 (x, 0))
      rw [Equiv.Perm.extendDomain_apply_not_subtype σ e1 hp1, he0]
      rfl
    · have hp0 : ¬ p0 (σ x, (1 : Fin 2)) := by simp [p0]
      have he1 : Equiv.Perm.extendDomain σ e1 (x, (1 : Fin 2)) = (σ x, 1) :=
        Equiv.Perm.extendDomain_apply_image σ e1 x
      change (g * x, (1 : Fin 2)) = Equiv.Perm.extendDomain σ e0
        (Equiv.Perm.extendDomain σ e1 (x, 1))
      rw [he1, Equiv.Perm.extendDomain_apply_not_subtype σ e0 hp0]
      rfl
  refine Equiv.Perm.mem_alternatingGroup.mpr ?_
  rw [hsplit, map_mul, Equiv.Perm.sign_extendDomain, Equiv.Perm.sign_extendDomain]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Transition homomorphism `hallMap h : hallStage m →* hallStage n` for `m ≤ n`. -/
def hallMap : ∀ {m n : ℕ}, m ≤ n → hallStage m →* hallStage n
  | m, n, h =>
    if heq : m = n then heq ▸ MonoidHom.id (hallStage m)
    else match n, h with
      | n' + 1, h' => (hallStep n').comp (hallMap (Nat.le_of_lt_succ (lt_of_le_of_ne h' heq)))
      | 0, h' => absurd (Nat.eq_zero_of_le_zero h') heq

@[simp]
theorem hallMap_self (m : ℕ) : hallMap (le_refl m) = MonoidHom.id (hallStage m) := by
  rw [hallMap]
  split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp]
theorem hallMap_succ {m n : ℕ} (h : m ≤ n) :
    hallMap (Nat.le_succ_of_le h) = (hallStep n).comp (hallMap h) := by
  rw [hallMap]
  have hne : m ≠ n + 1 := by omega
  simp [hne]

/-- Functorial composition of transition maps in Hall's tower. -/
theorem hallMap_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (hallMap hmn).comp (hallMap hkm) = hallMap (hkm.trans hmn) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
    simp
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [hallMap_succ hmn', hallMap_succ (hkm.trans hmn'), MonoidHom.comp_assoc, ih hmn']

@[simp]
theorem hallMap_apply_hallMap {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (x : hallStage k) :
    hallMap hmn (hallMap hkm x) = hallMap (hkm.trans hmn) x :=
  congrFun (congrArg DFunLike.coe (hallMap_comp hkm hmn)) x

/-- Injectivity of every transition homomorphism `hallMap h`. -/
theorem hallMap_injective {m n : ℕ} (h : m ≤ n) : Injective (hallMap h) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    simpa using injective_id
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simpa using injective_id
    · have h' : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [hallMap_succ h']
      exact (hallStep_injective n).comp (ih h')

/-! ### 2. Directed Colimit `HallGroup` and Stage Inclusions -/

/-- Equivalence relation identifying elements across stages of Hall's tower. -/
def hallRel (x y : Σ k : ℕ, hallStage k) : Prop :=
  ∃ k : ℕ, ∃ (hx : x.1 ≤ k) (hy : y.1 ≤ k), hallMap hx x.2 = hallMap hy y.2

private theorem hallRel_refl (x : Σ k : ℕ, hallStage k) : hallRel x x :=
  ⟨x.1, le_rfl, le_rfl, rfl⟩

private theorem hallRel_symm {x y : Σ k : ℕ, hallStage k} (h : hallRel x y) : hallRel y x :=
  let ⟨k, hx, hy, heq⟩ := h
  ⟨k, hy, hx, heq.symm⟩

private theorem hallRel_trans {x y z : Σ k : ℕ, hallStage k}
    (hxy : hallRel x y) (hyz : hallRel y z) : hallRel x z := by
  obtain ⟨k₁, hx₁, hy₁, heq₁⟩ := hxy
  obtain ⟨k₂, hy₂, hz₂, heq₂⟩ := hyz
  let k := max k₁ k₂
  refine ⟨k, hx₁.trans (le_max_left _ _), hz₂.trans (le_max_right _ _), ?_⟩
  have h1 : hallMap (hx₁.trans (le_max_left k₁ k₂)) x.2 =
      hallMap (hy₁.trans (le_max_left k₁ k₂)) y.2 := by
    rw [← hallMap_apply_hallMap hx₁ (le_max_left k₁ k₂),
      ← hallMap_apply_hallMap hy₁ (le_max_left k₁ k₂)]
    exact congrArg (hallMap (le_max_left k₁ k₂)) heq₁
  have h2 : hallMap (hy₂.trans (le_max_right k₁ k₂)) y.2 =
      hallMap (hz₂.trans (le_max_right k₁ k₂)) z.2 := by
    rw [← hallMap_apply_hallMap hy₂ (le_max_right k₁ k₂),
      ← hallMap_apply_hallMap hz₂ (le_max_right k₁ k₂)]
    exact congrArg (hallMap (le_max_right k₁ k₂)) heq₂
  exact h1.trans h2

/-- Setoid on the disjoint union `Σ k : ℕ, hallStage k` defining `HallGroup`. -/
def hallSetoid : Setoid (Σ k : ℕ, hallStage k) where
  r := hallRel
  iseqv := ⟨hallRel_refl, hallRel_symm, hallRel_trans⟩

/-- Hall's universal countable locally finite group $\mathbb{H}$, constructed as the directed
union $\varinjlim_{k} H_k$ of the finite permutation tower `hallStage k`. -/
@[ext]
structure HallGroup : Type where
  /-- Underlying equivalence class in the direct-limit quotient. -/
  toQuot : Quotient hallSetoid

/-- Canonical representative map from stage `k` into `HallGroup`. -/
def hallMk (k : ℕ) (a : hallStage k) : HallGroup :=
  ⟨Quotient.mk hallSetoid ⟨k, a⟩⟩

theorem hallMk_eq_iff {m n : ℕ} {a : hallStage m} {b : hallStage n} :
    hallMk m a = hallMk n b ↔
      ∃ k : ℕ, ∃ (hm : m ≤ k) (hn : n ≤ k), hallMap hm a = hallMap hn b := by
  refine ⟨fun h ↦ Quotient.exact (congrArg HallGroup.toQuot h),
    fun ⟨k, hm, hn, heq⟩ ↦ HallGroup.ext (Quotient.sound ⟨k, hm, hn, heq⟩)⟩

private theorem exists_hallMk (a : HallGroup) : ∃ k : ℕ, ∃ x : hallStage k, hallMk k x = a := by
  rcases a with ⟨q⟩
  obtain ⟨⟨k, x⟩, hq⟩ := Quotient.exists_rep q
  exact ⟨k, x, HallGroup.ext hq⟩

private theorem hallMul_congr (x₁ y₁ x₂ y₂ : Σ k : ℕ, hallStage k)
    (hx : hallSetoid x₁ x₂) (hy : hallSetoid y₁ y₂) :
    Quotient.mk hallSetoid
      ⟨max x₁.1 y₁.1,
        hallMap (le_max_left x₁.1 y₁.1) x₁.2 * hallMap (le_max_right x₁.1 y₁.1) y₁.2⟩ =
    Quotient.mk hallSetoid
      ⟨max x₂.1 y₂.1,
        hallMap (le_max_left x₂.1 y₂.1) x₂.2 * hallMap (le_max_right x₂.1 y₂.1) y₂.2⟩ := by
  obtain ⟨kx, hx₁, hx₂, hxeq⟩ := hx
  obtain ⟨ky, hy₁, hy₂, hyeq⟩ := hy
  let K := max (max x₁.1 y₁.1) (max (max x₂.1 y₂.1) (max kx ky))
  have hK1 : max x₁.1 y₁.1 ≤ K := le_max_left _ _
  have hK2 : max x₂.1 y₂.1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKx : kx ≤ K := (le_max_left kx ky).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKy : ky ≤ K := (le_max_right kx ky).trans ((le_max_right _ _).trans (le_max_right _ _))
  apply Quotient.sound
  refine ⟨K, hK1, hK2, ?_⟩
  simp only [map_mul, hallMap_apply_hallMap]
  have hx' : hallMap (hx₁.trans hKx) x₁.2 = hallMap (hx₂.trans hKx) x₂.2 := by
    rw [← hallMap_apply_hallMap hx₁ hKx, ← hallMap_apply_hallMap hx₂ hKx]
    exact congrArg (hallMap hKx) hxeq
  have hy' : hallMap (hy₁.trans hKy) y₁.2 = hallMap (hy₂.trans hKy) y₂.2 := by
    rw [← hallMap_apply_hallMap hy₁ hKy, ← hallMap_apply_hallMap hy₂ hKy]
    exact congrArg (hallMap hKy) hyeq
  exact congrArg₂ (· * ·) hx' hy'

/-- Multiplication of representatives lifted to `HallGroup`. -/
noncomputable def hallGroupMul (a b : HallGroup) : HallGroup :=
  ⟨Quotient.lift₂
    (fun x y : Σ k : ℕ, hallStage k ↦ Quotient.mk hallSetoid
      ⟨max x.1 y.1, hallMap (le_max_left x.1 y.1) x.2 * hallMap (le_max_right x.1 y.1) y.2⟩)
    hallMul_congr a.toQuot b.toQuot⟩

/-- Inverse lifted to `HallGroup`. -/
noncomputable def hallGroupInv (a : HallGroup) : HallGroup :=
  ⟨Quotient.lift (fun x : Σ k : ℕ, hallStage k ↦ Quotient.mk hallSetoid ⟨x.1, x.2⁻¹⟩)
    (fun _ _ hrel ↦ by
      obtain ⟨k, hx, hy, h⟩ := hrel
      exact Quotient.sound ⟨k, hx, hy, by rw [map_inv, map_inv, h]⟩)
    a.toQuot⟩

@[simp]
theorem hallGroupMul_mk (m n : ℕ) (a : hallStage m) (b : hallStage n) :
    hallGroupMul (hallMk m a) (hallMk n b) =
      hallMk (max m n) (hallMap (le_max_left m n) a * hallMap (le_max_right m n) b) := by rfl

@[simp]
theorem hallGroupInv_mk (k : ℕ) (a : hallStage k) :
    hallGroupInv (hallMk k a) = hallMk k a⁻¹ := by rfl

/-- Group structure on `HallGroup`. -/
noncomputable instance instGroupHallGroup : Group HallGroup where
  mul := hallGroupMul
  one := hallMk 0 1
  inv := hallGroupInv
  mul_assoc a b c := by
    obtain ⟨i, x, rfl⟩ := exists_hallMk a
    obtain ⟨j, y, rfl⟩ := exists_hallMk b
    obtain ⟨k, z, rfl⟩ := exists_hallMk c
    change hallGroupMul (hallGroupMul (hallMk i x) (hallMk j y)) (hallMk k z) =
      hallGroupMul (hallMk i x) (hallGroupMul (hallMk j y) (hallMk k z))
    rw [hallGroupMul_mk, hallGroupMul_mk, hallGroupMul_mk, hallGroupMul_mk, hallMk_eq_iff]
    let K := max (max i j) k
    have hK1 : max (max i j) k ≤ K := le_rfl
    have hK2 : max i (max j k) ≤ K :=
      max_le ((le_max_left i j).trans (le_max_left (max i j) k))
        (max_le ((le_max_right i j).trans (le_max_left (max i j) k)) (le_max_right (max i j) k))
    refine ⟨K, hK1, hK2, ?_⟩
    simp only [map_mul, hallMap_apply_hallMap, mul_assoc]
  one_mul a := by
    obtain ⟨k, x, rfl⟩ := exists_hallMk a
    change hallGroupMul (hallMk 0 1) (hallMk k x) = hallMk k x
    rw [hallGroupMul_mk, hallMk_eq_iff]
    exact ⟨max 0 k, le_rfl, le_max_right 0 k, by simp⟩
  mul_one a := by
    obtain ⟨k, x, rfl⟩ := exists_hallMk a
    change hallGroupMul (hallMk k x) (hallMk 0 1) = hallMk k x
    rw [hallGroupMul_mk, hallMk_eq_iff]
    exact ⟨max k 0, le_rfl, le_max_left k 0, by simp⟩
  inv_mul_cancel a := by
    obtain ⟨k, x, rfl⟩ := exists_hallMk a
    change hallGroupMul (hallGroupInv (hallMk k x)) (hallMk k x) = hallMk 0 1
    rw [hallGroupInv_mk, hallGroupMul_mk, hallMk_eq_iff]
    exact ⟨max k k, le_rfl, Nat.zero_le (max k k), by simp⟩

/-- Canonical stage inclusion $H_k \hookrightarrow \mathbb{H}$. -/
noncomputable def hallIncl (k : ℕ) : hallStage k →* HallGroup where
  toFun := hallMk k
  map_one' := hallMk_eq_iff.mpr ⟨k, le_rfl, Nat.zero_le k, by simp⟩
  map_mul' a b := by
    change hallMk k (a * b) = hallGroupMul (hallMk k a) (hallMk k b)
    rw [hallGroupMul_mk, hallMk_eq_iff]
    refine ⟨le_max_left k k |> fun _ ↦ max k k, le_max_left k k, le_rfl, ?_⟩
    simp only [map_mul, hallMap_apply_hallMap]

@[simp]
theorem hallIncl_apply (k : ℕ) (a : hallStage k) : hallIncl k a = hallMk k a := by rfl

/-- Injectivity of each stage inclusion `hallIncl k : hallStage k →* HallGroup`. -/
theorem hallIncl_injective (k : ℕ) : Injective (hallIncl k) := fun a b h ↦ by
  rw [hallIncl_apply, hallIncl_apply, hallMk_eq_iff] at h
  obtain ⟨m, hkm, _, heq⟩ := h
  exact hallMap_injective hkm heq

/-- Compatibility of stage inclusions with transition maps `hallMap`. -/
@[simp]
theorem hallIncl_comp_hallMap {m n : ℕ} (h : m ≤ n) :
    (hallIncl n).comp (hallMap h) = hallIncl m := by
  refine MonoidHom.ext fun a ↦ ?_
  rw [MonoidHom.comp_apply, hallIncl_apply, hallIncl_apply, hallMk_eq_iff]
  exact ⟨n, le_rfl, h, by simp⟩

/-- Compatibility of stage inclusions with `hallStep k`. -/
theorem hallIncl_hallStep (k : ℕ) (a : hallStage k) :
    hallIncl (k + 1) (hallStep k a) = hallIncl k a := by
  rw [hallIncl_apply, hallIncl_apply, hallMk_eq_iff]
  exact ⟨k + 1, le_rfl, Nat.le_succ k, by simp⟩

/-- Every element of `HallGroup` comes from some finite stage `hallStage k`. -/
theorem exists_hallIncl_eq (x : HallGroup) : ∃ k : ℕ, ∃ a : hallStage k, hallIncl k a = x :=
  exists_hallMk x

/-- Every finite subset of `HallGroup` is contained in the image of a single stage `hallIncl k`. -/
theorem exists_stage_finset (s : Finset HallGroup) :
    ∃ k : ℕ, ∀ x ∈ s, x ∈ (hallIncl k).range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ by simp at h⟩
  | @insert x s _ ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    obtain ⟨k₂, a, rfl⟩ := exists_hallIncl_eq x
    refine ⟨max k₁ k₂, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hys
    · refine ⟨hallMap (le_max_right k₁ k₂) a, ?_⟩
      exact congrFun (congrArg DFunLike.coe (hallIncl_comp_hallMap (le_max_right k₁ k₂))) a
    · obtain ⟨b, rfl⟩ := hk₁ y hys
      refine ⟨hallMap (le_max_left k₁ k₂) b, ?_⟩
      exact congrFun (congrArg DFunLike.coe (hallIncl_comp_hallMap (le_max_left k₁ k₂))) b

/-! ### 3. Countability, Infinity, Local Finiteness, and Simplicity -/

/-- Countability of `HallGroup`. -/
instance instCountableHallGroup : Countable HallGroup := by
  have _ : ∀ k : ℕ, Countable (hallStage k) := fun _ ↦ inferInstance
  let f : Quotient hallSetoid → HallGroup := HallGroup.mk
  have hf : Surjective f := fun ⟨q⟩ ↦ ⟨q, rfl⟩
  exact (hf.comp (Quotient.mk'_surjective (s := hallSetoid))).countable

/-- Infinity of `HallGroup`. -/
instance instInfiniteHallGroup : Infinite HallGroup := by
  refine not_finite_iff_infinite.mp fun hfin ↦ ?_
  let _ : Fintype HallGroup := Fintype.ofFinite HallGroup
  let n := Fintype.card HallGroup
  have hle : Fintype.card (hallStage n) ≤ n :=
    Fintype.card_le_of_injective (hallIncl n) (hallIncl_injective n)
  have hgt := (six_le_card_hallStage_and_lt n).2
  omega

/-- Local finiteness of `HallGroup`: every finitely generated subgroup is finite. -/
instance instIsLocallyFiniteHallGroup : TauCeti.Group.IsLocallyFinite HallGroup := by
  refine ⟨fun s hs ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_stage_finset hs.toFinset
  have hsub : Subgroup.closure s ≤ (hallIncl k).range :=
    (Subgroup.closure_le _).mpr fun x hx ↦ hk x (hs.mem_toFinset.mpr hx)
  have _ : Finite (hallStage k) := inferInstance
  have _ : Finite (hallIncl k).range := Set.finite_range _
  exact Finite.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)

/-- Simplicity of `HallGroup` (`IsSimpleGroup HallGroup`). -/
instance instIsSimpleGroupHallGroup : IsSimpleGroup HallGroup := by
  refine { exists_pair_ne := Nontrivial.exists_pair_ne, eq_bot_or_eq_top_of_normal := ?_ }
  intro N hN
  have _ : N.Normal := hN
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    have hex : ∃ x ∈ N, x ≠ 1 := by
      by_contra h
      push Not at h
      exact hbot ((Subgroup.eq_bot_iff_forall N).mpr h)
    obtain ⟨x, hxN, hx1⟩ := hex
    obtain ⟨k, xk, rfl⟩ := exists_hallIncl_eq x
    intro z _
    obtain ⟨m, zm, rfl⟩ := exists_hallIncl_eq z
    let M := max k m
    let xM : hallStage M := hallMap (le_max_left k m) xk
    have hxM_incl : hallIncl M xM = hallIncl k xk :=
      congrFun (congrArg DFunLike.coe (hallIncl_comp_hallMap (le_max_left k m))) xk
    have hxM_ne : hallStep M xM ≠ 1 := fun h1 ↦ hx1 <| by
      rw [← hxM_incl]
      have hxM1 : xM = 1 := hallStep_injective M (h1.trans (map_one _).symm)
      rw [hxM1, map_one]
    let N' : Subgroup (hallStage (M + 1)) := N.comap (hallIncl (M + 1))
    have hN'_normal : N'.Normal := Subgroup.Normal.comap hN (hallIncl (M + 1))
    have hstep_mem : hallStep M xM ∈ N' := by
      change hallIncl (M + 1) (hallStep M xM) ∈ N
      rwa [hallIncl_hallStep, hxM_incl]
    let N'' : Subgroup (Equiv.Perm (hallStage M × Fin 2)) := N'.map (hallPerm M).toMonoidHom
    have _ : N''.Normal := hN'_normal.map (hallPerm M).toMonoidHom (hallPerm M).surjective
    have hN''_nontriv : Nontrivial N'' := by
      refine ⟨⟨hallPerm M (hallStep M xM), ⟨hallStep M xM, hstep_mem, rfl⟩⟩, 1, fun h ↦ ?_⟩
      exact hxM_ne ((hallPerm M).injective ((congrArg Subtype.val h).trans (map_one _).symm))
    have hcard : 5 ≤ Nat.card (hallStage M × Fin 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
      have h6 := (six_le_card_hallStage_and_lt M).1
      omega
    have halt : alternatingGroup (hallStage M × Fin 2) ≤ N'' :=
      Equiv.Perm.alternatingGroup_le_of_normal hcard hN''_nontriv
    let zM : hallStage M := hallMap (le_max_right k m) zm
    have hzM_incl : hallIncl M zM = hallIncl m zm :=
      congrFun (congrArg DFunLike.coe (hallIncl_comp_hallMap (le_max_right k m))) zm
    obtain ⟨w, hwN', hw⟩ := halt (hallStep_mem_alternatingGroup M zM)
    have hweq : w = hallStep M zM := (hallPerm M).injective hw
    change hallIncl m zm ∈ N
    rw [← hzM_incl, ← hallIncl_hallStep M zM, ← hweq]
    exact hwN'

/-! ### 4. Universal Embedding of Finite Groups and Conjugacy of Isomorphic Finite Subgroups -/

/-- **Universality of `HallGroup`**: every finite group admits an injective homomorphism into
`HallGroup`. -/
theorem exists_monoidHom_injective_hallGroup (F : Type*) [Group F] [Finite F] :
    ∃ φ : F →* HallGroup, Injective φ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let k := Fintype.card F
  have hk : Fintype.card F ≤ Fintype.card (hallStage k × Fin 2) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hgt := (six_le_card_hallStage_and_lt k).2
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
  let leftReg : F →* Equiv.Perm F := MulAction.toPermHom F F
  have hleftReg_inj : Injective leftReg := fun f₁ f₂ h ↦ by
    have h1 := congrArg (fun σ : Equiv.Perm F ↦ σ 1) h
    simpa [leftReg] using h1
  let eRange : F ≃ Set.range e := Equiv.ofInjective e e.injective
  let congRange : Equiv.Perm F →* Equiv.Perm (Set.range e) :=
    { toFun := eRange.permCongr
      map_one' := Equiv.ext fun x ↦ by simp
      map_mul' := eRange.permCongr_mul }
  have hcongRange_inj : Injective congRange := eRange.permCongr.injective
  let extPerm : Equiv.Perm (Set.range e) →* Equiv.Perm (hallStage k × Fin 2) :=
    Equiv.Perm.ofSubtype (p := (· ∈ Set.range e))
  have hextPerm_inj : Injective extPerm := Equiv.Perm.ofSubtype_injective
  refine ⟨(hallIncl (k + 1)).comp
    ((hallPerm k).symm.toMonoidHom.comp (extPerm.comp (congRange.comp leftReg))), ?_⟩
  exact (hallIncl_injective (k + 1)).comp
    ((hallPerm k).symm.injective.comp (hextPerm_inj.comp (hcongRange_inj.comp hleftReg_inj)))

/-- **Ultrahomogeneity of `HallGroup`**: any group isomorphism $\theta : A \simeq^* B$ between two
finite subgroups $A, B \le \mathbb{H}$ is realized by conjugation $a \mapsto c a c^{-1}$ for some
element $c \in \mathbb{H}$. -/
theorem exists_conj_eq_of_mulEquiv_finite_subgroup {A B : Subgroup HallGroup}
    [Finite A] [Finite B] (θ : A ≃* B) :
    ∃ c : HallGroup, ∀ a : A, c * (a : HallGroup) * c⁻¹ = (θ a : HallGroup) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let s : Finset HallGroup := (Finset.univ.image (Subtype.val : A → HallGroup)) ∪
    (Finset.univ.image (Subtype.val : B → HallGroup))
  obtain ⟨k, hk⟩ := exists_stage_finset s
  let incl := hallIncl k
  have hincl_inj : Injective incl := hallIncl_injective k
  let A₀ : Subgroup (hallStage k) := A.comap incl
  let B₀ : Subgroup (hallStage k) := B.comap incl
  have hA_surj : ∀ a : A, ∃ a₀ : A₀, incl a₀ = a := fun a ↦ by
    obtain ⟨a₀, ha₀⟩ := hk a.1
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    exact ⟨⟨a₀, by change incl a₀ ∈ A; rw [ha₀]; exact a.2⟩, ha₀⟩
  have hB_surj : ∀ b : B, ∃ b₀ : B₀, incl b₀ = b := fun b ↦ by
    obtain ⟨b₀, hb₀⟩ := hk b.1
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
    exact ⟨⟨b₀, by change incl b₀ ∈ B; rw [hb₀]; exact b.2⟩, hb₀⟩
  let eA : A₀ ≃* A :=
    { toFun a₀ := ⟨incl a₀, a₀.2⟩
      invFun a := ⟨(hA_surj a).choose, (hA_surj a).choose.2⟩
      left_inv a₀ := Subtype.ext (hincl_inj (hA_surj ⟨incl a₀, a₀.2⟩).choose_spec)
      right_inv a := Subtype.ext (hA_surj a).choose_spec
      map_mul' a₁ a₂ := Subtype.ext (incl.map_mul a₁ a₂) }
  let eB : B₀ ≃* B :=
    { toFun b₀ := ⟨incl b₀, b₀.2⟩
      invFun b := ⟨(hB_surj b).choose, (hB_surj b).choose.2⟩
      left_inv b₀ := Subtype.ext (hincl_inj (hB_surj ⟨incl b₀, b₀.2⟩).choose_spec)
      right_inv b := Subtype.ext (hB_surj b).choose_spec
      map_mul' b₁ b₂ := Subtype.ext (incl.map_mul b₁ b₂) }
  let θ₀ : A₀ ≃* B₀ := (eA.trans θ).trans eB.symm
  let _ : MulAction A₀ (hallStage k) :=
    { smul a x := (a : hallStage k) * x
      one_smul x := one_mul x
      mul_smul a₁ a₂ x := mul_assoc (a₁ : hallStage k) a₂ x }
  let _ : MulAction B₀ (hallStage k) :=
    { smul b x := (b : hallStage k) * x
      one_smul x := one_mul x
      mul_smul b₁ b₂ x := mul_assoc (b₁ : hallStage k) b₂ x }
  let QA := MulAction.orbitRel.Quotient A₀ (hallStage k)
  let QB := MulAction.orbitRel.Quotient B₀ (hallStage k)
  let ΦA_fun : A₀ × QA → hallStage k := fun p ↦ (p.1 : hallStage k) * Quotient.out p.2
  have hΦA_bij : Bijective ΦA_fun := by
    refine ⟨fun p₁ p₂ heq ↦ ?_, fun x ↦ ?_⟩
    · have horb : MulAction.orbitRel A₀ (hallStage k) (Quotient.out p₁.2) (Quotient.out p₂.2) :=
        ⟨p₁.1⁻¹ * p₂.1, by
          change ((p₁.1⁻¹ * p₂.1 : A₀) : hallStage k) * Quotient.out p₂.2 = Quotient.out p₁.2
          have heq' : (p₁.1 : hallStage k) * Quotient.out p₁.2 =
              (p₂.1 : hallStage k) * Quotient.out p₂.2 := heq
          rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← heq', inv_mul_cancel_left]⟩
      have hq : p₁.2 = p₂.2 := by
        rw [← Quotient.out_eq p₁.2, ← Quotient.out_eq p₂.2]; exact Quotient.sound horb
      have heq' : (p₁.1 : hallStage k) * Quotient.out p₂.2 =
          (p₂.1 : hallStage k) * Quotient.out p₂.2 := by
        simpa [ΦA_fun, hq] using heq
      exact Prod.ext (Subtype.ext (mul_right_cancel heq')) hq
    · have horb : MulAction.orbitRel A₀ (hallStage k) (Quotient.out ⟦x⟧) x :=
        Quotient.exact (Quotient.out_eq (⟦x⟧ : QA))
      obtain ⟨a, ha⟩ := horb
      have hx : ((a⁻¹ : A₀) : hallStage k) * Quotient.out (⟦x⟧ : QA) = x := by
        have ha' : (a : hallStage k) * x = Quotient.out (⟦x⟧ : QA) := ha
        rw [Subgroup.coe_inv, ← ha', inv_mul_cancel_left]
      exact ⟨(a⁻¹, ⟦x⟧), hx⟩
  let ΦA := Equiv.ofBijective ΦA_fun hΦA_bij
  let ΦB_fun : B₀ × QB → hallStage k := fun p ↦ (p.1 : hallStage k) * Quotient.out p.2
  have hΦB_bij : Bijective ΦB_fun := by
    refine ⟨fun p₁ p₂ heq ↦ ?_, fun x ↦ ?_⟩
    · have horb : MulAction.orbitRel B₀ (hallStage k) (Quotient.out p₁.2) (Quotient.out p₂.2) :=
        ⟨p₁.1⁻¹ * p₂.1, by
          change ((p₁.1⁻¹ * p₂.1 : B₀) : hallStage k) * Quotient.out p₂.2 = Quotient.out p₁.2
          have heq' : (p₁.1 : hallStage k) * Quotient.out p₁.2 =
              (p₂.1 : hallStage k) * Quotient.out p₂.2 := heq
          rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← heq', inv_mul_cancel_left]⟩
      have hq : p₁.2 = p₂.2 := by
        rw [← Quotient.out_eq p₁.2, ← Quotient.out_eq p₂.2]; exact Quotient.sound horb
      have heq' : (p₁.1 : hallStage k) * Quotient.out p₂.2 =
          (p₂.1 : hallStage k) * Quotient.out p₂.2 := by
        simpa [ΦB_fun, hq] using heq
      exact Prod.ext (Subtype.ext (mul_right_cancel heq')) hq
    · have horb : MulAction.orbitRel B₀ (hallStage k) (Quotient.out ⟦x⟧) x :=
        Quotient.exact (Quotient.out_eq (⟦x⟧ : QB))
      obtain ⟨b, hb⟩ := horb
      have hx : ((b⁻¹ : B₀) : hallStage k) * Quotient.out (⟦x⟧ : QB) = x := by
        have hb' : (b : hallStage k) * x = Quotient.out (⟦x⟧ : QB) := hb
        rw [Subgroup.coe_inv, ← hb', inv_mul_cancel_left]
      exact ⟨(b⁻¹, ⟦x⟧), hx⟩
  let ΦB := Equiv.ofBijective ΦB_fun hΦB_bij
  let _ : Fintype QA := Fintype.ofFinite QA
  let _ : Fintype QB := Fintype.ofFinite QB
  have hcard_Q : Fintype.card QA = Fintype.card QB := by
    have h1 := Fintype.card_congr ΦA
    have h2 := Fintype.card_congr ΦB
    have hA_eq_B : Fintype.card A₀ = Fintype.card B₀ := Fintype.card_congr θ₀.toEquiv
    rw [Fintype.card_prod] at h1 h2
    rw [hA_eq_B] at h1
    have hpos : 0 < Fintype.card B₀ := Fintype.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
  let ψ : QA ≃ QB := Fintype.equivOfCardEq hcard_Q
  let σ₀ : Equiv.Perm (hallStage k) :=
    ΦA.symm.trans ((θ₀.toEquiv.prodCongr ψ).trans ΦB)
  have hσ₀_mul (a : A₀) (x : hallStage k) :
      σ₀ ((a : hallStage k) * x) = (θ₀ a : hallStage k) * σ₀ x := by
    obtain ⟨⟨a₁, q⟩, rfl⟩ := ΦA.surjective x
    have hmul : (a : hallStage k) * ΦA (a₁, q) = ΦA (a * a₁, q) := by
      change (a : hallStage k) * ((a₁ : hallStage k) * Quotient.out q) =
        ((a * a₁ : A₀) : hallStage k) * Quotient.out q
      simp [mul_assoc]
    rw [hmul]
    simp only [σ₀, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
    change ((θ₀ (a * a₁) : B₀) : hallStage k) * Quotient.out (ψ q) =
      (θ₀ a : hallStage k) * (((θ₀ a₁ : B₀) : hallStage k) * Quotient.out (ψ q))
    rw [map_mul, Subgroup.coe_mul, mul_assoc]
  let σPerm : Equiv.Perm (hallStage k × Fin 2) := Equiv.prodCongr σ₀ (Equiv.refl (Fin 2))
  let σ : hallStage (k + 1) := (hallPerm k).symm σPerm
  refine ⟨hallIncl (k + 1) σ, fun a ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := hA_surj a
  have hstep_conj : σ * hallStep k a₀.1 * σ⁻¹ = hallStep k (θ₀ a₀).1 := by
    apply (hallPerm k).injective
    rw [map_mul, map_mul, map_inv, (hallPerm k).apply_symm_apply σPerm]
    apply Equiv.ext
    rintro ⟨y, i⟩
    have h1 := hσ₀_mul a₀ (σ₀.symm y)
    rw [σ₀.apply_symm_apply y] at h1
    apply Prod.ext
    · simpa [σPerm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using h1
    · simp [σPerm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have ha_eq : (a : HallGroup) = hallIncl (k + 1) (hallStep k a₀.1) := by
    rw [hallIncl_hallStep, ha₀]
  have hθa_eq : (θ a : HallGroup) = hallIncl (k + 1) (hallStep k (θ₀ a₀).1) := by
    rw [hallIncl_hallStep]
    have heA : eA a₀ = a := Subtype.ext ha₀
    have hθ0 : θ₀ a₀ = eB.symm (θ a) := by simp [θ₀, heA]
    change (θ a : HallGroup) = (eB (θ₀ a₀) : HallGroup)
    rw [hθ0, eB.apply_symm_apply]
  rw [ha_eq, hθa_eq, ← map_inv, ← map_mul, ← map_mul, hstep_conj]

end Papers.arxiv_2607_26446
