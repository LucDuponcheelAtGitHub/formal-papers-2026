module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, "On the normal subgroups of
   a split extension", arXiv:2606.08591v1, https://arxiv.org/abs/2606.08591v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2606_08591.MinimalNonNilpotent

import PaperLib.GroupTheory.PGroup.Frattini

/-!
# Counterexamples and Non-Vacuity Witnesses for Minimal Non-Nilpotent Split Extensions

This module provides compiling counterexamples and joint non-vacuity witnesses accompanying
Theorem 4.7 of Prashun Kumar, *On the normal subgroups of a split extension* (`arXiv:2606.08591`),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2606.08591».v4ActionModThree`, `Papers.«arxiv-2606.08591».v4ActionModNine`,
  `Papers.«arxiv-2606.08591».q8ActionModThree`: explicit actions realizing `V_4 ⋊ C_3 ≅ A_4`,
  `V_4 ⋊ C_9`, and `Q_8 ⋊ C_3 ≅ SL(2, 3)`.
* `Papers.«arxiv-2606.08591».counterexample_minimal_non_nilpotent_center_not_normal`: compiling
  counterexample on `A_4 ≅ V_4 ⋊ C_3` showing that proper subgroups `S ≤ Z(N)` need not be
  normal in `G` when `N` is abelian.
* `Papers.«arxiv-2606.08591».nonvacuity_minimal_non_nilpotent`: non-vacuity witness on
  `V_4 ⋊ C_9` (`Φ(C_9) ≠ ⊥`, realizing the third branch outside `V_4` and `Φ(C_9)`).
* `Papers.«arxiv-2606.08591».nonvacuity_minimal_non_nilpotent_nonabelian`: non-vacuity witness
  on `Q_8 ⋊ C_3` (`¬ IsMulCommutative Q_8`, `Φ(Q_8) = Z(Q_8) ≠ ⊥`).

## Source correspondence

* Theorem 4.7 (`On_the_normal_subgroups_of_a_split_extension.tex:484-495`) →
  `counterexample_minimal_non_nilpotent_center_not_normal`, `nonvacuity_minimal_non_nilpotent`,
  `nonvacuity_minimal_non_nilpotent_nonabelian`

## Formalization notes

* On `A_4 ≅ V_4 ⋊ C_3` (`counterexample_minimal_non_nilpotent_center_not_normal`), `V_4` is
  elementary abelian so `Z(V_4) = V_4` while `Φ(V_4) = ⊥`; the proper order-2 subgroup
  `S ≤ Z(V_4)` fails to be normal in `A_4`, demonstrating why Theorem 4.7 requires `Φ(N)` rather
  than `Z(N)` when `N` is abelian (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2606_08591

open PaperLib SemidirectProduct
open scoped commutatorElement

section CounterexampleAndNonVacuity

private def zmodThreeAction {G : Type*} [Group G] (α : MulAut G) (hα : α ^ 3 = 1) :
    Multiplicative (ZMod 3) →* MulAut G where
  toFun x := α ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    change α ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      α ^ (Multiplicative.toAdd x).val * α ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, ← pow_add]
    have hd := Nat.mod_add_div ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 3
    conv_rhs => rw [← hd, pow_add, pow_mul, hα, one_pow, mul_one]

private def v4OrderThreeAut : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun x := Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1 + x.toAdd.2)
  invFun y := Multiplicative.ofAdd (y.toAdd.1 + y.toAdd.2, y.toAdd.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Action of `C_3 = Multiplicative (ZMod 3)` on `V_4 = Multiplicative (ZMod 2 × ZMod 2)` via
`(a, b) ↦ (b, a + b)`, realizing `V_4 ⋊ C_3 ≅ A_4`. -/
@[nolint defsWithUnderscore]
def v4ActionModThree : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  zmodThreeAction v4OrderThreeAut (MulEquiv.ext (by decide))

/-- Action of `C_9 = Multiplicative (ZMod 9)` on `V_4 = Multiplicative (ZMod 2 × ZMod 2)` via the
canonical quotient `ZMod 9 →+* ZMod 3`, with kernel `Φ(C_9) = ⟨3⟩`. -/
@[nolint defsWithUnderscore]
def v4ActionModNine : Multiplicative (ZMod 9) →* MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  v4ActionModThree.comp
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAddMonoidHom.toMultiplicative

private lemma isCyclic_multiplicative_zmod (n : ℕ) [NeZero n] :
    IsCyclic (Multiplicative (ZMod n)) :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨Multiplicative.ofAdd 1,
    (Subgroup.eq_top_iff' _).mpr fun x ↦ Subgroup.mem_zpowers_iff.mpr
      ⟨(Multiplicative.toAdd x).val, Multiplicative.toAdd.injective (by simp)⟩⟩

private lemma centralizerInQ_zmod_three_eq_frattini {G : Type*} [Group G]
    (φ : Multiplicative (ZMod 3) →* MulAut G) {x₀ : G}
    (hx₀ : φ (Multiplicative.ofAdd 1) x₀ ≠ x₀) :
    centralizerInQ φ = frattini (Multiplicative (ZMod 3)) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcyc : IsCyclic (Multiplicative (ZMod 3)) := isCyclic_multiplicative_zmod 3
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 ^ 1 := by simp
  have hfrat : frattini (Multiplicative (ZMod 3)) = ⊥ :=
    (IsPGroup.of_card hcard).frattini_eq_bot_iff.mpr
      ⟨⟨⟨(IsCyclic.commGroup (α := Multiplicative (ZMod 3))).mul_comm⟩⟩, by decide⟩
  rw [hfrat, eq_bot_iff]; intro k hk; rw [Subgroup.mem_bot]
  have hcases : ∀ x : Multiplicative (ZMod 3),
      x = 1 ∨ x = Multiplicative.ofAdd 1 ∨ x = (Multiplicative.ofAdd 1)⁻¹ := by decide +revert
  rcases hcases k with rfl | rfl | rfl
  · rfl
  · exact absurd (DFunLike.congr_fun ((mem_centralizerInQ φ).mp hk) x₀) hx₀
  · exact absurd (DFunLike.congr_fun
      ((mem_centralizerInQ φ).mp ((centralizerInQ φ).inv_mem hk)) x₀) hx₀

private lemma v4_conj_irreducible {K : Type*} [Group K]
    {φ : K →* MulAut (Multiplicative (ZMod 2 × ZMod 2))} {k₀ : K}
    (hk₀ : φ k₀ = v4OrderThreeAut) (M : Subgroup (Multiplicative (ZMod 2 × ZMod 2)))
    (hM : ∀ m ∈ M, ∃ n : Multiplicative (ZMod 2 × ZMod 2), n * φ k₀ m * n⁻¹ ∈ M) :
    M ≤ frattini (Multiplicative (ZMod 2 × ZMod 2)) ∨ M = ⊤ := by
  have hM_inv : ∀ m ∈ M, v4OrderThreeAut m ∈ M := fun m hm ↦ by
    obtain ⟨n, hn⟩ := hM m hm
    rwa [hk₀, mul_comm' n (v4OrderThreeAut m), mul_inv_cancel_right] at hn
  by_cases hM_bot : M ≤ ⊥
  · exact Or.inl (frattini_multiplicative_zmod_two_prod.symm ▸ hM_bot)
  · right
    obtain ⟨m, hm, hm_ne⟩ : ∃ m ∈ M, m ≠ 1 := by
      by_contra hall; push Not at hall; exact hM_bot fun m hm ↦ Subgroup.mem_bot.mpr (hall m hm)
    have hM_pow : ∀ i : ℕ, (v4OrderThreeAut ^ i) m ∈ M := fun i ↦ by
      induction i with | zero => simpa | succ k ih => rw [pow_succ']; exact hM_inv _ ih
    have hgen : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ≠ 1 →
        ∀ y : Multiplicative (ZMod 2 × ZMod 2),
          y = 1 ∨ ∃ k : Fin 3, y = (v4OrderThreeAut ^ k.val) x := by decide
    exact (Subgroup.eq_top_iff' M).mpr fun y ↦
      (hgen m hm_ne y).elim (· ▸ M.one_mem) fun ⟨k, hk⟩ ↦ hk ▸ hM_pow k.val

/-- Compiling counterexample on `A_4 ≅ V_4 ⋊ C_3` (`|V_4| = 2^2`, `|C_3| = 3^1`, `C_3` cyclic,
`Group.IsMinimalNonNilpotent (V_4 ⋊ C_3)`): since `V_4` is abelian (`Z(V_4) = V_4`), the cyclic
subgroup `S = ⟨(1, 0)⟩` of order `2` is a proper subgroup satisfying `S ≤ Z(V_4)`, yet `S` is not
normal in `V_4 ⋊ C_3` (whereas `Φ(V_4) = ⊥` accurately excludes `S`). -/
theorem counterexample_minimal_non_nilpotent_center_not_normal :
    let N := Multiplicative (ZMod 2 × ZMod 2)
    let K := Multiplicative (ZMod 3)
    let G := N ⋊[v4ActionModThree] K
    let S : Subgroup G :=
      (Subgroup.zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))).map inl
    Nat.card N = 2 ^ 2 ∧ Nat.card K = 3 ^ 1 ∧ IsCyclic K ∧ Group.IsMinimalNonNilpotent G ∧
    S < ⊤ ∧ S ≤ (Subgroup.center N).map inl ∧ ¬ S.Normal := by
  dsimp only
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : IsCyclic (Multiplicative (ZMod 3)) := isCyclic_multiplicative_zmod 3
  have _ : Nontrivial (Multiplicative (ZMod 2 × ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  have _ : Nontrivial (Multiplicative (ZMod 3)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hN_card : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 2 ^ 2 := by simp
  have hK_card : Nat.card (Multiplicative (ZMod 3)) = 3 ^ 1 := by simp
  have hfratN := frattini_multiplicative_zmod_two_prod
  have hmin : Group.IsMinimalNonNilpotent
      (Multiplicative (ZMod 2 × ZMod 2) ⋊[v4ActionModThree] Multiplicative (ZMod 3)) :=
    isMinimalNonNilpotent_of_conj_invariant (by decide : 2 ≠ 3) hN_card hK_card
      (centralizerInQ_zmod_three_eq_frattini v4ActionModThree
        (x₀ := Multiplicative.ofAdd (1, 0)) (by decide))
      (hfratN ▸ bot_le) (hfratN ▸ bot_le) (Multiplicative.ofAdd 1)
      (v4_conj_irreducible (MulEquiv.ext (by decide)))
  refine ⟨hN_card, hK_card, inferInstance, hmin, lt_top_iff_ne_top.mpr fun htop ↦ ?_,
    by rw [Subgroup.center_eq_top]; exact Subgroup.map_mono le_top, ?_⟩
  · rcases (htop ▸ Subgroup.mem_top (inr (Multiplicative.ofAdd 1)) :
      (inr (Multiplicative.ofAdd (1 : ZMod 3)) :
        Multiplicative (ZMod 2 × ZMod 2) ⋊[v4ActionModThree] Multiplicative (ZMod 3)) ∈ _)
      with ⟨_, -, heq⟩
    exact absurd (by simpa using congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.right) heq)
      (by decide : (0 : ZMod 3) ≠ 1)
  · rw [normal_map_inl_iff]; rintro ⟨-, hact⟩
    have hle : Subgroup.zpowers (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) ≤
        ((AddMonoidHom.snd (ZMod 2) (ZMod 2)).toMultiplicative).ker := Subgroup.zpowers_le.mpr rfl
    exact (by decide : (v4ActionModThree (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))).toAdd.2 ≠ 0)
      (hle (hact (Multiplicative.ofAdd 1) _ (Subgroup.mem_zpowers _)))

/-- Non-vacuity witness on `V_4 ⋊ C_9` (`|V_4| = 2^2`, `|C_9| = 3^2`, `C_9` cyclic,
`Group.IsMinimalNonNilpotent (V_4 ⋊ C_9)`): here `Φ(C_9) = ⟨3⟩ ≠ ⊥`, so `S = V_4 × Φ(C_9)` is a
proper normal subgroup of order `12` realizing the third classification branch while lying
strictly outside both `V_4` and `Φ(C_9)`. -/
theorem nonvacuity_minimal_non_nilpotent :
    let N := Multiplicative (ZMod 2 × ZMod 2)
    let K := Multiplicative (ZMod 9)
    let G := N ⋊[v4ActionModNine] K
    let S : Subgroup G := semiProdSubgroup v4ActionModNine ⊤ (frattini K)
    Nat.card N = 2 ^ 2 ∧ Nat.card K = 3 ^ 2 ∧ IsCyclic K ∧ Group.IsMinimalNonNilpotent G ∧
    frattini K ≠ ⊥ ∧ S < ⊤ ∧ S.Normal ∧
    ¬ (S = (⊤ : Subgroup N).map inl ∨ S ≤ (frattini N).map inl) ∧
    ¬ S ≤ (frattini K).map inr := by
  dsimp only
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := Multiplicative (ZMod 2 × ZMod 2)
  let K := Multiplicative (ZMod 9)
  have _ : IsCyclic K := isCyclic_multiplicative_zmod 9
  have _ : Nontrivial N :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  have _ : Nontrivial K := ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hN_card : Nat.card N = 2 ^ 2 := by simp [N]
  have hK_card : Nat.card K = 3 ^ 2 := by simp [K]
  have hK : IsPGroup 3 K := IsPGroup.of_card hK_card
  have _ : Group.IsNilpotent K := hK.isNilpotent
  let π₃ : K →* Multiplicative (ZMod 3) :=
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)).toAddMonoidHom.toMultiplicative
  have hπ₃_surj : Function.Surjective π₃ := fun y ↦ by
    refine ⟨Multiplicative.ofAdd (y.toAdd.val : ZMod 9), Multiplicative.toAdd.injective ?_⟩
    change ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (y.toAdd.val : ZMod 9) = y.toAdd
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hCQ_ker : centralizerInQ v4ActionModNine = π₃.ker := by
    ext k; rw [mem_centralizerInQ, MonoidHom.mem_ker]
    change v4ActionModThree (π₃ k) = 1 ↔ π₃ k = 1
    rw [← mem_centralizerInQ, centralizerInQ_zmod_three_eq_frattini v4ActionModThree
      (x₀ := Multiplicative.ofAdd (1, 0)) (by decide)]
    have h3 : Nat.card (Multiplicative (ZMod 3)) = 3 ^ 1 := by simp
    have _ : IsCyclic (Multiplicative (ZMod 3)) := isCyclic_multiplicative_zmod 3
    rw [(IsPGroup.of_card h3).frattini_eq_bot_iff.mpr
      ⟨⟨⟨(IsCyclic.commGroup (α := Multiplicative (ZMod 3))).mul_comm⟩⟩, by decide⟩,
      Subgroup.mem_bot]
  have hCQ_idx : (centralizerInQ v4ActionModNine).index = 3 := by
    rw [hCQ_ker, Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective π₃ hπ₃_surj,
      Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hCQ : centralizerInQ v4ActionModNine = frattini K :=
    IsCyclic.subgroup_eq_iff_index_eq.mpr
      (hCQ_idx.trans (hK.isCoatom_iff_index_eq_prime.mp (isCoatom_frattini_of_isCyclic hK)).symm)
  let g₃ : K := Multiplicative.ofAdd (3 : ZMod 9)
  have hg₃_frat : g₃ ∈ frattini K :=
    hCQ ▸ (mem_centralizerInQ _).mpr (MulEquiv.ext (by decide))
  have hfratK_ne_bot : frattini K ≠ ⊥ := fun hbot ↦ (by decide : (3 : ZMod 9) ≠ 0)
    (congr_arg Multiplicative.toAdd (Subgroup.mem_bot.mp (hbot ▸ hg₃_frat)))
  have hfratN : frattini N = ⊥ := frattini_multiplicative_zmod_two_prod
  have hmin : Group.IsMinimalNonNilpotent (N ⋊[v4ActionModNine] K) :=
    isMinimalNonNilpotent_of_conj_invariant (by decide : 2 ≠ 3) hN_card hK_card
      hCQ (hfratN ▸ bot_le) (hfratN ▸ bot_le) (Multiplicative.ofAdd 1)
      (v4_conj_irreducible (MulEquiv.ext (by decide)))
  obtain ⟨hS_lt, hS_norm⟩ := normal_and_lt_top_of_minimal_non_nilpotent_cases hN_card hK_card hmin
    (Or.inr (Or.inr ⟨⊤, frattini K, rfl, Or.inl rfl, le_rfl⟩))
  refine ⟨hN_card, hK_card, inferInstance, hmin, hfratK_ne_bot, hS_lt, hS_norm,
    fun h1 ↦ ?_, fun hleK ↦ ?_⟩
  · rcases (h1.elim Eq.le fun hle ↦ hle.trans (Subgroup.map_mono le_top))
      (inr_mem_semiProdSubgroup v4ActionModNine hg₃_frat) with ⟨_, -, heq⟩
    have h03 : (0 : ZMod 9) = 3 := by
      simpa [g₃] using congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.right) heq
    exact (by decide : (0 : ZMod 9) ≠ 3) h03
  · rcases hleK (inl_mem_semiProdSubgroup v4ActionModNine
      (Subgroup.mem_top (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)))) with ⟨_, -, heq⟩
    exact absurd (by simpa using congr_arg (Multiplicative.toAdd ∘ SemidirectProduct.left) heq)
      (by decide : (0 : ZMod 2 × ZMod 2) ≠ (1, 0))

private def q8OrderThreeAut : MulAut (QuaternionGroup 2) where
  toFun
    | .a 0 => .a 0 | .a 2 => .a 2 | .a 1 => .xa 0 | .a 3 => .xa 2
    | .xa 0 => .xa 1 | .xa 2 => .xa 3 | .xa 1 => .a 1 | .xa 3 => .a 3
  invFun
    | .a 0 => .a 0 | .a 2 => .a 2 | .xa 0 => .a 1 | .xa 2 => .a 3
    | .xa 1 => .xa 0 | .xa 3 => .xa 2 | .a 1 => .xa 1 | .a 3 => .xa 3
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Action of `C_3 = Multiplicative (ZMod 3)` on `Q_8 = QuaternionGroup 2` cycling the three
order-`4` cyclic subgroups (`a 1 ↦ xa 0 ↦ xa 1 ↦ a 1`), realizing `Q_8 ⋊ C_3 ≅ SL(2, 3)`. -/
@[nolint defsWithUnderscore]
def q8ActionModThree : Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2) :=
  zmodThreeAction q8OrderThreeAut (MulEquiv.ext (by decide))

/-- Non-vacuity witness on `Q_8 ⋊ C_3` (`|Q_8| = 2^3`, `|C_3| = 3^1`, `¬ IsMulCommutative Q_8`,
`C_3` cyclic, `Group.IsMinimalNonNilpotent (Q_8 ⋊ C_3)`), jointly inhabiting all hypotheses of
`thm_normal_subgroups_minimal_non_nilpotent_of_nonabelian` with `Φ(Q_8) = Z(Q_8) = ⟨a 2⟩ ≠ ⊥`. -/
theorem nonvacuity_minimal_non_nilpotent_nonabelian :
    let N := QuaternionGroup 2
    let K := Multiplicative (ZMod 3)
    let G := N ⋊[q8ActionModThree] K
    Nat.card N = 2 ^ 3 ∧ Nat.card K = 3 ^ 1 ∧ ¬ IsMulCommutative N ∧ IsCyclic K ∧
    Group.IsMinimalNonNilpotent G ∧ frattini N = Subgroup.center N ∧ Subgroup.center N ≠ ⊥ := by
  dsimp only
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := QuaternionGroup 2
  let K := Multiplicative (ZMod 3)
  have _ : IsCyclic K := isCyclic_multiplicative_zmod 3
  have _ : Nontrivial K := ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hN_card : Nat.card N = 2 ^ 3 := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
  have hK_card : Nat.card K = 3 ^ 1 := by simp [K]
  have hnc : ¬ IsMulCommutative N := fun h ↦
    (by decide : (QuaternionGroup.a 1 : N) * .xa 0 ≠ .xa 0 * .a 1) (mul_comm' _ _)
  have hfratN : frattini N = Subgroup.zpowers (QuaternionGroup.a 2) := by
    rw [(IsPGroup.of_card hN_card).frattini_eq_top_agemo_sup_commutator]
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
    · rw [sup_le_iff, Subgroup.agemo_le_iff, pow_one,
        _root_.commutator_def, Subgroup.commutator_le]
      refine ⟨fun x _ ↦ ((by decide : ∀ g : N, g ^ 2 = 1 ∨ g ^ 2 = .a 2) x).elim
          (· ▸ Subgroup.one_mem _) (· ▸ Subgroup.mem_zpowers _),
        fun x _ y _ ↦ ((by decide : ∀ g₁ g₂ : N,
          ⁅g₁, g₂⁆ = 1 ∨ ⁅g₁, g₂⁆ = QuaternionGroup.a 2) x y).elim
          (· ▸ Subgroup.one_mem _) (· ▸ Subgroup.mem_zpowers _)⟩
    · rw [show (QuaternionGroup.a 2 : N) = (QuaternionGroup.a 1) ^ (2 ^ 1) by decide]
      exact Subgroup.mem_sup_left (Subgroup.pow_mem_agemo (Subgroup.mem_top _))
  have ha2_Z : (QuaternionGroup.a 2 : N) ∈ Subgroup.center N :=
    Subgroup.mem_center_iff.mpr (by decide)
  have hfratN_C : frattini N ≤ centralizerInN q8ActionModThree ⊤ := by
    rw [hfratN, Subgroup.zpowers_le, mem_centralizerInN]; rintro k -; revert k; decide
  have hmin : Group.IsMinimalNonNilpotent (N ⋊[q8ActionModThree] K) :=
    isMinimalNonNilpotent_of_conj_invariant (by decide : 2 ≠ 3) hN_card hK_card
      (centralizerInQ_zmod_three_eq_frattini q8ActionModThree (x₀ := .a 1) (by decide))
      (hfratN ▸ Subgroup.zpowers_le.mpr ha2_Z) hfratN_C (Multiplicative.ofAdd 1) fun M hM ↦ by
        by_cases hM_le : M ≤ frattini N
        · exact Or.inl hM_le
        · right
          obtain ⟨m, hm, hm_not⟩ : ∃ m ∈ M, m ∉ frattini N := by
            by_contra hall; push Not at hall; exact hM_le hall
          have hm0 : m ≠ .a 0 := fun h ↦ hm_not (h ▸ (frattini N).one_mem)
          have hm2 : m ≠ .a 2 := fun h ↦ hm_not (h ▸ hfratN ▸ Subgroup.mem_zpowers _)
          have ha2_M : (QuaternionGroup.a 2 : N) ∈ M :=
            (by decide : ∀ x : N, x ≠ .a 0 → x ≠ .a 2 → x ^ 2 = .a 2) m hm0 hm2 ▸ M.pow_mem hm 2
          have hconj : ∀ n x : N,
              n * q8ActionModThree (Multiplicative.ofAdd 1) x * n⁻¹ = q8OrderThreeAut x ∨
              .a 2 * (n * q8ActionModThree (Multiplicative.ofAdd 1) x * n⁻¹) =
                q8OrderThreeAut x := by decide
          have hM_inv : ∀ x ∈ M, q8OrderThreeAut x ∈ M := fun x hx ↦ by
            obtain ⟨n, hn⟩ := hM x hx; exact (hconj n x).elim (· ▸ hn) (· ▸ M.mul_mem ha2_M hn)
          have hM_pow : ∀ i : ℕ, (q8OrderThreeAut ^ i) m ∈ M := fun i ↦ by
            induction i with | zero => simpa | succ k ih => rw [pow_succ']; exact hM_inv _ ih
          have hgen : ∀ x : N, x ≠ .a 0 → x ≠ .a 2 → ∀ y : N, y = 1 ∨ y = .a 2 ∨
              ∃ k : Fin 3, y = (q8OrderThreeAut ^ k.val) x ∨
                y = .a 2 * (q8OrderThreeAut ^ k.val) x := by decide
          refine (Subgroup.eq_top_iff' M).mpr fun y ↦ ?_
          rcases hgen m hm0 hm2 y with rfl | rfl | ⟨k, rfl | rfl⟩
          exacts [M.one_mem, ha2_M, hM_pow k.val, M.mul_mem ha2_M (hM_pow k.val)]
  exact ⟨hN_card, hK_card, hnc, inferInstance, hmin,
    frattini_eq_center_of_not_isMulCommutative hN_card hK_card hmin hnc,
    fun hbot ↦ (by decide : (QuaternionGroup.a 2 : N) ≠ 1) (Subgroup.mem_bot.mp (hbot ▸ ha2_Z))⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2606_08591
