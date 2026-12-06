module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Ishizuka, "The Closure of LCD-to-GI
   Reductions via Generalized Inner Products", arXiv:2605.23120 (v2),
   https://arxiv.org/abs/2605.23120v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
import PaperLib.LinearAlgebra.BilinearForm.IsotropicCount
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Symplectic Subspaces and Enumeration in Alternating Spaces

This module isolates the nondegenerate-restriction (`symplectic`) subspace splitting lemmas and
finite-field alternating subspace enumeration (`symplecticCount_two`, `symplecticCount_two_mul`)
supporting Appendix A.3 of Keita Ishizuka, *"The Closure of LCD-to-GI Reductions via Generalized
Inner Products"* (`arXiv:2605.23120v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23120.symplecticOverEquiv`: bijection between `d`-step nondegenerate
  extensions of `P` and `d`-dimensional nondegenerate-restriction subspaces of `B.orthogonal P`.
* `Papers.arxiv_2605_23120.symplecticCount`,
  `Papers.arxiv_2605_23120.symplecticCount_two`,
  `Papers.arxiv_2605_23120.symplecticCount_two_mul`: exact count of `2r`-dimensional
  nondegenerate-restriction subspaces in a `2m`-dimensional nondegenerate alternating space over
  `𝔽_q`.

## Source correspondence

* Appendix A.3: supporting symplectic splitting and counting
  machinery for `CharTwoMass.lean`.

## Formalization notes

None in the results formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_23120

open Module Submodule

section CountingHelpers

/-- Partition `Nat.card α` by a predicate `p : α → Prop`. -/
theorem natCard_eq_add_not {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card α = Nat.card {a : α // p a} + Nat.card {a : α // ¬ p a} := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p).symm

/-- Constant-fiber counting lemma: if every fiber of `f : α → β` has cardinality `c`, then
`Nat.card α = Nat.card β * c`. -/
theorem natCard_eq_mul_of_fiber {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (c : ℕ) (hf : ∀ b : β, Nat.card {a : α // f a = b} = c) :
    Nat.card α = Nat.card β * c := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ b : β, Fintype.card {a : α // f a = b} = c := fun b => by
    rw [← Nat.card_eq_fintype_card, hf b]
  simp [hfib, Nat.card_eq_fintype_card]

/-- Double counting for a regular bipartite relation `R : A → B → Prop`. -/
theorem natCard_mul_eq_mul_of_rel {A B : Type*} [Finite A] [Finite B]
    (R : A → B → Prop) (cA cB : ℕ)
    (hA : ∀ a : A, Nat.card {b : B // R a b} = cA)
    (hB : ∀ b : B, Nat.card {a : A // R a b} = cB) :
    Nat.card B * cB = Nat.card A * cA := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype B
  have h1 : Nat.card (Σ b : B, {a : A // R a b}) = Nat.card B * cB := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hB]
    simp [Nat.card_eq_fintype_card]
  have h2 : Nat.card (Σ a : A, {b : B // R a b}) = Nat.card A * cA := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hA]
    simp [Nat.card_eq_fintype_card]
  have heq : (Σ b : B, {a : A // R a b}) ≃ (Σ a : A, {b : B // R a b}) :=
    { toFun := fun ⟨b, a, h⟩ => ⟨a, b, h⟩
      invFun := fun ⟨a, b, h⟩ => ⟨b, a, h⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← h1, ← h2, Nat.card_congr heq]

/-- Embedding a submodule `W ≤ T` into `V` preserves `Module.finrank`. -/
theorem finrank_map_subtype {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Submodule F V) (W : Submodule F T) :
    Module.finrank F (W.map T.subtype) = Module.finrank F W :=
  (Submodule.equivMapOfInjective _ T.injective_subtype W).finrank_eq.symm

/-- Pulling a submodule `S ≤ T` back along `T.subtype` preserves `Module.finrank`. -/
theorem finrank_comap_subtype_of_le {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {S T : Submodule F V} (hST : S ≤ T) :
    Module.finrank F (S.comap T.subtype) = Module.finrank F S := by
  rw [← finrank_map_subtype T (S.comap T.subtype), Submodule.map_comap_subtype,
    inf_of_le_right hST]

private theorem qBinom_succ_succ_mul_one {Q m r : ℕ} (hQ : 2 ≤ Q) (hr : r ≤ m) :
    qBinom Q (m + 1) (r + 1) * qBinom Q (r + 1) 1 =
      qBinom Q (m + 1) 1 * qBinom Q m r := by
  apply Nat.mul_right_cancel (by omega : 0 < Q - 1)
  have hL : qBinom Q (m + 1) (r + 1) * qBinom Q (r + 1) 1 * (Q - 1) =
      qBinom Q (m + 1) (r + 1) * (Q ^ (r + 1) - 1) := by
    rw [mul_assoc, qBinom_one_right_mul_sub_one]
  have hR : qBinom Q (m + 1) 1 * qBinom Q m r * (Q - 1) =
      qBinom Q m r * (Q ^ (m + 1) - 1) := by
    calc qBinom Q (m + 1) 1 * qBinom Q m r * (Q - 1)
        = qBinom Q m r * (qBinom Q (m + 1) 1 * (Q - 1)) := by ring
      _ = qBinom Q m r * (Q ^ (m + 1) - 1) := by rw [qBinom_one_right_mul_sub_one]
  rw [hL, hR, qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one,
    mul_left_comm (Q ^ (r + 1)), ← mul_add, Nat.mul_sub_left_distrib, mul_one, ← pow_add,
    (by omega : r + 1 + (m - r) = m + 1)]
  have hle : Q ^ (r + 1) ≤ Q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : 1 ≤ Q ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
  congr 1; omega

end CountingHelpers

section SymplecticSubmodules

private theorem nondegenerate_restrict_sup {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : LinearMap.BilinForm R M} (hB : B.IsRefl) {U W : Submodule R M}
    (hU : (B.restrict U).Nondegenerate) (hW : (B.restrict W).Nondegenerate)
    (hUW : W ≤ B.orthogonal U) :
    (B.restrict (U ⊔ W)).Nondegenerate := by
  rw [B.restrict_nondegenerate_iff_disjoint_orthogonal hB, disjoint_iff, Submodule.eq_bot_iff]
  have hUdisj : Disjoint U (B.orthogonal U) := B.disjoint_orthogonal_of_restrict_nondegenerate hU
  have hWdisj : Disjoint W (B.orthogonal W) := B.disjoint_orthogonal_of_restrict_nondegenerate hW
  intro x ⟨hxSup, hxOrth⟩
  rw [SetLike.mem_coe, Submodule.mem_sup] at hxSup
  obtain ⟨u, hu, w, hw, rfl⟩ := hxSup
  have huOrth : u ∈ B.orthogonal U := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u' hu'
    have hsum : B u' (u + w) = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp hxOrth u' (Submodule.mem_sup_left hu')
    have hwu : B u' w = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp (hUW hw) u' hu'
    change B u' (u + w) = 0 at hsum
    rw [map_add, hwu, add_zero] at hsum
    exact hsum
  have hu0 : u = 0 := (Submodule.mem_bot R).mp (hUdisj.le_bot ⟨hu, huOrth⟩)
  subst hu0
  rw [zero_add] at hxOrth ⊢
  have hwOrth : w ∈ B.orthogonal W := B.orthogonal_le le_sup_right hxOrth
  exact (Submodule.mem_bot R).mp (hWdisj.le_bot ⟨hw, hwOrth⟩)

/-- Every submodule `U` admits a complement `S ≤ U` to its radical `U ⊓ B.orthogonal U`. -/
private theorem exists_compl_inf_orthogonal {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (U : Submodule F V) :
    ∃ S : Submodule F V, S ≤ U ∧ Disjoint S (U ⊓ B.orthogonal U) ∧
      S ⊔ (U ⊓ B.orthogonal U) = U := by
  let R₀ : Submodule F U := (U ⊓ B.orthogonal U).comap U.subtype
  obtain ⟨S₀, hcompl⟩ := Submodule.exists_isCompl R₀
  refine ⟨S₀.map U.subtype, Submodule.map_subtype_le U S₀, ?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro _ ⟨⟨s, hsS, rfl⟩, hsR⟩
    have hs0 : s = 0 := (Submodule.mem_bot F).mp (hcompl.disjoint.le_bot ⟨hsR, hsS⟩)
    simp [hs0]
  · have hR₀_map : R₀.map U.subtype = U ⊓ B.orthogonal U := by
      rw [Submodule.map_comap_subtype, inf_of_le_right inf_le_left]
    rw [← hR₀_map, sup_comm, ← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype]

/-- For a reflexive bilinear form `B`, the restriction of `B` to any complement `S ≤ U` of the
radical `U ⊓ B.orthogonal U` is nondegenerate. -/
private theorem nondegenerate_restrict_compl_of_inf_orthogonal {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {B : LinearMap.BilinForm F V} (hB : B.IsRefl)
    {U S : Submodule F V} (hSU : S ≤ U) (hdisj : Disjoint S (U ⊓ B.orthogonal U))
    (hsup : S ⊔ (U ⊓ B.orthogonal U) = U) :
    (B.restrict S).Nondegenerate := by
  apply B.nondegenerate_restrict_of_disjoint_orthogonal hB
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x ⟨hxS, hxOrthS⟩
  have hxU : x ∈ U := hSU hxS
  have hxOrthU : x ∈ B.orthogonal U := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    rw [← hsup, Submodule.mem_sup] at hu
    obtain ⟨s, hsS, r, hrR, rfl⟩ := hu
    have hs0 : B s x = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hxOrthS s hsS
    have hr0 : B r x = 0 := hB.eq_zero (LinearMap.BilinForm.mem_orthogonal_iff.mp hrR.2 x hxU)
    change B (s + r) x = 0
    rw [map_add, LinearMap.add_apply, hs0, hr0, add_zero]
  exact (Submodule.mem_bot F).mp (hdisj.le_bot ⟨hxS, hxU, hxOrthU⟩)

end SymplecticSubmodules

section OrthogonalSplittingBijection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private theorem sup_inf_of_isCompl_of_le {P Q U : Submodule F V} (hPQ : IsCompl P Q)
    (hPU : P ≤ U) : P ⊔ (U ⊓ Q) = U := by
  calc
    P ⊔ (U ⊓ Q) = P ⊔ (Q ⊓ U) := by rw [inf_comm]
    _ = (P ⊔ Q) ⊓ U := (sup_inf_assoc_of_le Q hPU).symm
    _ = ⊤ ⊓ U := by rw [hPQ.sup_eq_top]
    _ = U := top_inf_eq U

/-- Bijection between `(finrank F P + d)`-dimensional nondegenerate-restriction extensions
`U ≥ P` and `d`-dimensional nondegenerate-restriction subspaces `W ≤ B.orthogonal P`. -/
def symplecticOverEquiv {B : LinearMap.BilinForm F V} (hB : B.IsRefl)
    {P : Submodule F V} (hP : (B.restrict P).Nondegenerate) (d : ℕ) :
    {U : Submodule F V //
      Module.finrank F U = Module.finrank F P + d ∧
        (B.restrict U).Nondegenerate ∧ P ≤ U} ≃
    {W : Submodule F (B.orthogonal P) //
      Module.finrank F W = d ∧
        ((B.restrict (B.orthogonal P)).restrict W).Nondegenerate} where
  toFun := fun ⟨U, hUdim, hUnd, hPU⟩ =>
    let U' : Submodule F V := U ⊓ B.orthogonal P
    ⟨U'.comap (B.orthogonal P).subtype, by
      have hcompl := (B.restrict_nondegenerate_iff_isCompl_orthogonal hB).mp hP
      have hsup := sup_inf_of_isCompl_of_le hcompl hPU
      have hinf : P ⊓ U' = ⊥ := by
        calc
          P ⊓ (U ⊓ B.orthogonal P) = U ⊓ (P ⊓ B.orthogonal P) := by ac_rfl
          _ = U ⊓ ⊥ := by rw [hcompl.inf_eq_bot]
          _ = ⊥ := inf_bot_eq U
      have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq P U'
      rw [hsup, hinf, finrank_bot, add_zero] at hdim_sum
      rw [finrank_comap_subtype_of_le inf_le_right]
      change Module.finrank F U' = d
      omega, by
      have hB_orth : (B.restrict (B.orthogonal P)).IsRefl := fun x y h => hB.eq_zero h
      rw [(B.restrict (B.orthogonal P)).restrict_nondegenerate_iff_disjoint_orthogonal hB_orth,
        disjoint_iff, Submodule.eq_bot_iff]
      intro w ⟨hwW, hwOrth⟩
      have hcompl := (B.restrict_nondegenerate_iff_isCompl_orthogonal hB).mp hP
      have hwUorth : (w : V) ∈ B.orthogonal U := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro u hu
        rw [← sup_inf_of_isCompl_of_le hcompl hPU, Submodule.mem_sup] at hu
        obtain ⟨p, hp, q, hq, rfl⟩ := hu
        have hp0 : B p (w : V) = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp w.2 p hp
        have hq0 : B q (w : V) = 0 :=
          LinearMap.BilinForm.mem_orthogonal_iff.mp hwOrth ⟨q, hq.2⟩ hq
        change B (p + q) (w : V) = 0
        rw [map_add, LinearMap.add_apply, hp0, hq0, add_zero]
      have hUdisj := B.disjoint_orthogonal_of_restrict_nondegenerate hUnd
      exact Subtype.ext ((Submodule.mem_bot F).mp (hUdisj.le_bot ⟨hwW.1, hwUorth⟩))⟩
  invFun := fun ⟨W, hWdim, hWnd⟩ =>
    let U' : Submodule F V := W.map (B.orthogonal P).subtype
    ⟨P ⊔ U', by
      have hU'le : U' ≤ B.orthogonal P := Submodule.map_subtype_le (B.orthogonal P) W
      have hcompl := (B.restrict_nondegenerate_iff_isCompl_orthogonal hB).mp hP
      have hinf : P ⊓ U' = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_left P hU'le).trans hcompl.inf_eq_bot.le)
      have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq P U'
      rw [hinf, finrank_bot, add_zero, finrank_map_subtype] at hdim_sum
      omega, by
      have hU'nd : (B.restrict U').Nondegenerate := by
        rw [B.restrict_nondegenerate_iff_disjoint_orthogonal hB, disjoint_iff, Submodule.eq_bot_iff]
        rintro _ ⟨⟨w, hwW, rfl⟩, hwOrth⟩
        have hwWorth : w ∈ (B.restrict (B.orthogonal P)).orthogonal W :=
          LinearMap.BilinForm.mem_orthogonal_iff.mpr fun w' hw' =>
            LinearMap.BilinForm.mem_orthogonal_iff.mp hwOrth (w' : V)
              (Submodule.mem_map_of_mem hw')
        have hWdisj :=
          (B.restrict (B.orthogonal P)).disjoint_orthogonal_of_restrict_nondegenerate hWnd
        have hw0 : w = 0 := (Submodule.mem_bot F).mp (hWdisj.le_bot ⟨hwW, hwWorth⟩)
        simp [hw0]
      exact nondegenerate_restrict_sup hB hP hU'nd (Submodule.map_subtype_le (B.orthogonal P) W),
        le_sup_left⟩
  left_inv := fun ⟨U, _, _, hPU⟩ => by
    apply Subtype.ext
    dsimp only
    rw [Submodule.map_comap_subtype, inf_of_le_right inf_le_right]
    exact sup_inf_of_isCompl_of_le ((B.restrict_nondegenerate_iff_isCompl_orthogonal hB).mp hP) hPU
  right_inv := fun ⟨W, _, _⟩ => by
    apply Subtype.ext; dsimp only
    have hU'le := Submodule.map_subtype_le (B.orthogonal P) W
    have hcompl := (B.restrict_nondegenerate_iff_isCompl_orthogonal hB).mp hP
    rw [sup_comm, sup_inf_assoc_of_le P hU'le, hcompl.inf_eq_bot, sup_bot_eq]
    exact Submodule.comap_map_eq_of_injective (B.orthogonal P).injective_subtype W

/-- Forward map formula for `symplecticOverEquiv`. -/
@[simp]
theorem symplecticOverEquiv_apply_coe {B : LinearMap.BilinForm F V} (hB : B.IsRefl)
    {P : Submodule F V} (hP : (B.restrict P).Nondegenerate) (d : ℕ)
    (U : {U : Submodule F V //
      Module.finrank F U = Module.finrank F P + d ∧
        (B.restrict U).Nondegenerate ∧ P ≤ U}) :
    (symplecticOverEquiv hB hP d U : Submodule F (B.orthogonal P)) =
      (U.1 ⊓ B.orthogonal P).comap (B.orthogonal P).subtype := by
  rfl

end OrthogonalSplittingBijection

section SymplecticEnumeration

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

/-- Number of `d`-dimensional nondegenerate-restriction subspaces of `(W, ω)`. -/
def symplecticCount (ω : LinearMap.BilinForm F W) (d : ℕ) : ℕ :=
  Nat.card {U : Submodule F W // Module.finrank F U = d ∧ (ω.restrict U).Nondegenerate}

/-- Definitional unfolding of `symplecticCount`. -/
theorem symplecticCount_def (ω : LinearMap.BilinForm F W) (d : ℕ) :
    symplecticCount ω d =
      Nat.card {U : Submodule F W // Module.finrank F U = d ∧ (ω.restrict U).Nondegenerate} := by
  rfl

variable [FiniteDimensional F W]

/-- For an alternating form `ω` and an even-dimensional subspace `U`, its radical
`U ⊓ ω.orthogonal U` also has even dimension. -/
theorem even_finrank_inf_orthogonal_of_even {ω : LinearMap.BilinForm F W}
    (hω : ω.IsAlt) {U : Submodule F W} (hU : Even (Module.finrank F U)) :
    Even (Module.finrank F ↥(U ⊓ ω.orthogonal U)) := by
  obtain ⟨S, hSU, hdisj, hsup⟩ := exists_compl_inf_orthogonal ω U
  have hSnd : (ω.restrict S).Nondegenerate :=
    nondegenerate_restrict_compl_of_inf_orthogonal hω.isRefl hSU hdisj hsup
  have hSalt : (ω.restrict S).IsAlt := fun x => hω x
  have hSeven : Even (Module.finrank F S) := hSalt.even_finrank hSnd
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S (U ⊓ ω.orthogonal U)
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hdim
  obtain ⟨a, ha⟩ := hU
  obtain ⟨b, hb⟩ := hSeven
  exact ⟨a - b, by omega⟩

/-- A `2`-dimensional subspace in an alternating space has nondegenerate restriction if and only if
it is not totally isotropic. -/
private theorem nondegenerate_restrict_iff_not_isIsotropic_of_finrank_two
    {ω : LinearMap.BilinForm F W} (hω : ω.IsAlt) {P : Submodule F W}
    (hP : Module.finrank F P = 2) :
    (ω.restrict P).Nondegenerate ↔ ¬ PaperLib.LinearMap.BilinForm.IsIsotropic ω P := by
  constructor
  · intro hnd hiso
    have hbot : P = ⊥ :=
      le_bot_iff.mp (ω.disjoint_orthogonal_of_restrict_nondegenerate hnd le_rfl hiso)
    rw [hbot, finrank_bot] at hP
    omega
  · intro hniso
    rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall] at hniso
    push Not at hniso
    obtain ⟨x, hxP, y, hyP, hxy⟩ := hniso
    have hli : LinearIndependent F ![((⟨x, hxP⟩ : P)), ⟨y, hyP⟩] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hval : c 0 • x + c 1 • y = 0 := by
        simpa [Fin.sum_univ_two] using congrArg Subtype.val hc
      fin_cases i
      · have hy0 := congrArg (ω · y) hval
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hω y, mul_zero, add_zero, map_zero, LinearMap.zero_apply] at hy0
        exact (mul_eq_zero.mp hy0).resolve_right hxy
      · have hx0 := congrArg (ω x ·) hval
        simp only [map_add, map_smul, smul_eq_mul, hω x, mul_zero, zero_add, map_zero] at hx0
        exact (mul_eq_zero.mp hx0).resolve_right hxy
    have hspan : Submodule.span F (Set.range ![((⟨x, hxP⟩ : P)), ⟨y, hyP⟩]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, hP]
    rw [ω.restrict_nondegenerate_iff_disjoint_orthogonal hω.isRefl, disjoint_iff,
      Submodule.eq_bot_iff]
    intro z ⟨hzP, hzOrth⟩
    have hz_mem : (⟨z, hzP⟩ : P) ∈ Submodule.span F (Set.range ![((⟨x, hxP⟩ : P)), ⟨y, hyP⟩]) :=
      hspan ▸ Submodule.mem_top
    rw [mem_span_range_iff_exists_fun] at hz_mem
    obtain ⟨c, hc⟩ := hz_mem
    have hz_eq : c 0 • x + c 1 • y = z := by
      simpa [Fin.sum_univ_two] using congrArg Subtype.val hc
    have hc1 : c 1 = 0 := by
      have h1 : ω x z = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hzOrth x hxP
      rw [← hz_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hω x, mul_zero,
        zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right hxy
    have hc0 : c 0 = 0 := by
      have h0 : ω y z = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hzOrth y hyP
      have hyx : ω x y = -ω y x := (hω.neg_eq y x).symm
      have hyx_ne : ω y x ≠ 0 := fun h0' => hxy (by rw [hyx, h0', neg_zero])
      rw [← hz_eq, hc1, zero_smul, add_zero, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_right hyx_ne
    rw [← hz_eq, hc0, hc1, zero_smul, zero_smul, add_zero]

/-- Exact count of `2`-dimensional symplectic subspaces in a `2m`-dimensional nondegenerate
alternating space over `F`. -/
theorem symplecticCount_two [Fintype F] {ω : LinearMap.BilinForm F W}
    (hω : ω.IsAlt) (hnd : ω.Nondegenerate) {m : ℕ} (hW : Module.finrank F W = 2 * m) :
    symplecticCount ω 2 =
      Fintype.card F ^ (2 * (m - 1)) * qBinom (Fintype.card F ^ 2) m 1 := by
  rcases m with _ | m'
  · rw [Nat.mul_zero] at hW
    rw [qBinom_zero_left_succ, mul_zero, symplecticCount]
    apply Nat.card_eq_zero.mpr
    left
    exact ⟨fun ⟨P, hP, _⟩ => by have hle := Submodule.finrank_le P; omega⟩
  · have : Finite W := Module.finite_of_finite F
    let q := Fintype.card F
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hqsq : 4 ≤ q ^ 2 := by nlinarith
    let AllTwo := {P : Submodule F W // Module.finrank F P = 2}
    have hall : Nat.card AllTwo = qBinom q (2 * (m' + 1)) 2 := by
      simpa [AllTwo, q, hW, Nat.card_eq_fintype_card] using
        (Submodule.natCard_finrank_eq (F := F) (V := W) 2)
    have hsplit := natCard_eq_add_not (α := AllTwo) (fun P => (ω.restrict P.1).Nondegenerate)
    have hsymp_card : Nat.card {P : AllTwo // (ω.restrict P.1).Nondegenerate} =
        symplecticCount ω 2 :=
      Nat.card_congr
        { toFun := fun ⟨⟨P, hP⟩, hs⟩ => ⟨P, hP, hs⟩
          invFun := fun ⟨P, hP, hs⟩ => ⟨⟨P, hP⟩, hs⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    have hiso_card : Nat.card {P : AllTwo // ¬ (ω.restrict P.1).Nondegenerate} =
        LinearMap.BilinForm.isotropicSubspaceCount q (2 * (m' + 1)) 2 := by
      have heq : {P : AllTwo // ¬ (ω.restrict P.1).Nondegenerate} ≃
          {P : Submodule F W |
            PaperLib.LinearMap.BilinForm.IsIsotropic ω P ∧ Module.finrank F P = 2} :=
        { toFun := fun ⟨⟨P, hP⟩, hns⟩ =>
            ⟨P, by
              rwa [nondegenerate_restrict_iff_not_isIsotropic_of_finrank_two hω hP, not_not]
                at hns, hP⟩
          invFun := fun ⟨P, hiso, hP⟩ =>
            ⟨⟨P, hP⟩, by
              rw [nondegenerate_restrict_iff_not_isIsotropic_of_finrank_two hω hP]
              exact not_not.mpr hiso⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [Nat.card_congr heq]
      simpa [q, Nat.card_eq_fintype_card] using
        LinearMap.BilinForm.natCard_isotropicSubspace_eq hω hnd hW 2
    rw [hall, hsymp_card, hiso_card] at hsplit
    change symplecticCount ω 2 = q ^ (2 * (m' + 1 - 1)) * qBinom (q ^ 2) (m' + 1) 1
    rw [Nat.add_sub_cancel]
    have hpos : 0 < (q ^ 2 - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
    apply Nat.mul_right_cancel hpos
    apply Nat.add_right_cancel
      (m := LinearMap.BilinForm.isotropicSubspaceCount q (2 * (m' + 1)) 2 *
        ((q ^ 2 - 1) * (q - 1)))
    rw [← add_mul, hsplit.symm]
    have hRHS : qBinom q (2 * (m' + 1)) 2 * ((q ^ 2 - 1) * (q - 1)) =
        (q ^ (2 * m' + 2) - 1) * (q ^ (2 * m' + 1) - 1) := by
      rw [← mul_assoc, (by omega : 2 * (m' + 1) = 2 * m' + 2),
        qBinom_mul_pow_sub_one q (2 * m' + 2) 1, Nat.add_sub_assoc (by decide : 1 ≤ 2),
        mul_right_comm, qBinom_one_right_mul_sub_one]
    have hiso_mul :
        LinearMap.BilinForm.isotropicSubspaceCount q (2 * (m' + 1)) 2 *
          ((q ^ 2 - 1) * (q - 1)) =
        (q ^ (2 * m' + 2) - 1) * (q ^ (2 * m') - 1) := by
      rw [LinearMap.BilinForm.isotropicSubspaceCount_def]
      have h1 : (q + 1) * (q - 1) = q ^ 2 - 1 := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by omega]; ring
      have h2 : (q ^ 2 + 1) * (q ^ 2 - 1) = (q ^ 2) ^ 2 - 1 := by
        zify [show 1 ≤ q ^ 2 by omega, (by nlinarith : 1 ≤ (q ^ 2) ^ 2)]; ring
      have hprod : (∏ j ∈ Finset.range 2, (q ^ (j + 1) + 1)) * ((q ^ 2 - 1) * (q - 1)) =
          ((q ^ 2) ^ 2 - 1) * (q ^ 2 - 1) := by
        rw [Finset.prod_range_succ, Finset.prod_range_one, pow_one, (by decide : 1 + 1 = 2)]
        rw [show (q + 1) * (q ^ 2 + 1) * ((q ^ 2 - 1) * (q - 1)) =
          ((q ^ 2 + 1) * (q ^ 2 - 1)) * ((q + 1) * (q - 1)) by ring, h1, h2]
      rw [(by omega : 2 * (m' + 1) / 2 = m' + 1), mul_assoc, hprod, ← mul_assoc,
        qBinom_mul_pow_sub_one (q ^ 2) (m' + 1) 1, Nat.add_sub_cancel, mul_right_comm,
        qBinom_one_right_mul_sub_one, ← pow_mul, ← pow_mul,
        (by omega : 2 * (m' + 1) = 2 * m' + 2)]
    have hwant_mul :
        q ^ (2 * m') * qBinom (q ^ 2) (m' + 1) 1 * ((q ^ 2 - 1) * (q - 1)) =
        q ^ (2 * m') * (q ^ (2 * m' + 2) - 1) * (q - 1) := by
      rw [← mul_assoc, mul_assoc (q ^ (2 * m')), qBinom_one_right_mul_sub_one, ← pow_mul,
        (by omega : 2 * (m' + 1) = 2 * m' + 2)]
    rw [hRHS, hiso_mul, hwant_mul]
    have hp0 : 1 ≤ q := by omega
    zify [hp0, Nat.one_le_pow (2 * m') q hp0, Nat.one_le_pow (2 * m' + 1) q hp0,
      Nat.one_le_pow (2 * m' + 2) q hp0]
    ring

/-- Exact count of `2r`-dimensional symplectic subspaces in a `2m`-dimensional nondegenerate
alternating space over `F`. -/
theorem symplecticCount_two_mul [Fintype F] :
    ∀ (r : ℕ) {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      {ω : LinearMap.BilinForm F W}, ω.IsAlt → ω.Nondegenerate → ∀ {m : ℕ},
      Module.finrank F W = 2 * m →
      symplecticCount ω (2 * r) =
        Fintype.card F ^ (2 * r * (m - r)) * qBinom (Fintype.card F ^ 2) m r
  | 0, W, _, _, _, ω, _, _, m, _ => by
      simp only [Nat.mul_zero, Nat.zero_mul, pow_zero, qBinom_zero_right, mul_one,
        symplecticCount]
      have hbot_nd : (ω.restrict (⊥ : Submodule F W)).Nondegenerate :=
        ⟨fun x _ => Subsingleton.elim x 0, fun x _ => Subsingleton.elim x 0⟩
      have _ : Unique {U : Submodule F W //
          Module.finrank F U = 0 ∧ (ω.restrict U).Nondegenerate} :=
        { default := ⟨⊥, finrank_bot F W, hbot_nd⟩
          uniq := fun ⟨U, hU, _⟩ => Subtype.ext (Submodule.finrank_eq_zero.mp hU) }
      exact Nat.card_unique
  | r + 1, W, _, _, _, ω, hω, hnd, m, hW => by
      rcases lt_or_ge m (r + 1) with hlt | hle
      · rw [qBinom_eq_zero_of_lt _ hlt, mul_zero, symplecticCount]
        apply Nat.card_eq_zero.mpr
        left
        exact ⟨fun ⟨U, hU, _⟩ => by have hleU := Submodule.finrank_le U; omega⟩
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hrm' : r ≤ m' := by omega
        have : Finite W := Module.finite_of_finite F
        let q := Fintype.card F
        have hq2 : 2 ≤ q := Fintype.one_lt_card
        let Planes := {P : Submodule F W // Module.finrank F P = 2 ∧ (ω.restrict P).Nondegenerate}
        let Subs := {U : Submodule F W //
          Module.finrank F U = 2 * (r + 1) ∧ (ω.restrict U).Nondegenerate}
        have heq_pairs :
            symplecticCount ω (2 * (r + 1)) * (q ^ (2 * r) * qBinom (q ^ 2) (r + 1) 1) =
              symplecticCount ω 2 * (q ^ (2 * r * (m' - r)) * qBinom (q ^ 2) m' r) := by
          refine natCard_mul_eq_mul_of_rel (A := Planes) (B := Subs) (fun P U => P.1 ≤ U.1)
            (q ^ (2 * r * (m' - r)) * qBinom (q ^ 2) m' r)
            (q ^ (2 * r) * qBinom (q ^ 2) (r + 1) 1) ?_ ?_
          · rintro ⟨P, hPdim, hPnd⟩
            have heq1 : {U : Subs // P ≤ U.1} ≃
                {U : Submodule F W // Module.finrank F U = Module.finrank F P + 2 * r ∧
                  (ω.restrict U).Nondegenerate ∧ P ≤ U} :=
              { toFun := fun ⟨⟨U, hUdim, hUnd⟩, hPU⟩ => ⟨U, by omega, hUnd, hPU⟩
                invFun := fun ⟨U, hUdim, hUnd, hPU⟩ => ⟨⟨U, by omega, hUnd⟩, hPU⟩
                left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
                right_inv := fun ⟨_, _, _, _⟩ => rfl }
            rw [Nat.card_congr (heq1.trans (symplecticOverEquiv hω.isRefl hPnd (2 * r)))]
            have hcompl := (ω.restrict_nondegenerate_iff_isCompl_orthogonal hω.isRefl).mp hPnd
            have hndOrth :=
              LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_isCompl hω.isRefl hnd hcompl
            have haltOrth : (ω.restrict (ω.orthogonal P)).IsAlt := fun x => hω x
            have hdimOrth : Module.finrank F (ω.orthogonal P) = 2 * m' := by
              have hsum := Submodule.finrank_sup_add_finrank_inf_eq P (ω.orthogonal P)
              rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hW,
                hPdim] at hsum
              omega
            simpa [symplecticCount, q] using
              symplecticCount_two_mul r haltOrth hndOrth hdimOrth
          · rintro ⟨U, hUdim, hUnd⟩
            have heq2 : {P : Planes // P.1 ≤ U} ≃
                {P' : Submodule F U //
                  Module.finrank F P' = 2 ∧ ((ω.restrict U).restrict P').Nondegenerate} :=
              { toFun := fun ⟨⟨P, hPdim, hPnd⟩, hPU⟩ =>
                  ⟨P.comap U.subtype, (finrank_comap_subtype_of_le hPU).trans hPdim, by
                    have hUalt : (ω.restrict U).IsAlt := fun x => hω x
                    rw [(ω.restrict U).restrict_nondegenerate_iff_disjoint_orthogonal hUalt.isRefl,
                      disjoint_iff, Submodule.eq_bot_iff]
                    intro p ⟨hpP, hpOrth⟩
                    have hPdisj := ω.disjoint_orthogonal_of_restrict_nondegenerate hPnd
                    have hp0 : (p : W) = 0 :=
                      (Submodule.mem_bot F).mp (hPdisj.le_bot ⟨hpP,
                        LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy =>
                          LinearMap.BilinForm.mem_orthogonal_iff.mp hpOrth ⟨y, hPU hy⟩ hy⟩)
                    exact Subtype.ext hp0⟩
                invFun := fun ⟨P', hP'dim, hP'nd⟩ =>
                  ⟨⟨P'.map U.subtype, (finrank_map_subtype U P').trans hP'dim, by
                    rw [ω.restrict_nondegenerate_iff_disjoint_orthogonal hω.isRefl,
                      disjoint_iff, Submodule.eq_bot_iff]
                    rintro _ ⟨⟨p, hp, rfl⟩, hpOrth⟩
                    have hp' : p ∈ (ω.restrict U).orthogonal P' :=
                      LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy =>
                        LinearMap.BilinForm.mem_orthogonal_iff.mp hpOrth (y : W)
                          (Submodule.mem_map_of_mem hy)
                    have hP'disj :=
                      (ω.restrict U).disjoint_orthogonal_of_restrict_nondegenerate hP'nd
                    have hp0 : p = 0 := (Submodule.mem_bot F).mp (hP'disj.le_bot ⟨hp, hp'⟩)
                    simp [hp0]⟩, Submodule.map_subtype_le U P'⟩
                left_inv := fun ⟨⟨P, _, _⟩, hPU⟩ => by
                  apply Subtype.ext; apply Subtype.ext
                  dsimp only
                  rw [Submodule.map_comap_subtype, inf_of_le_right hPU]
                right_inv := fun ⟨P', _, _⟩ => by
                  apply Subtype.ext
                  exact Submodule.comap_map_eq_of_injective U.injective_subtype P' }
            rw [Nat.card_congr heq2]
            have haltU : (ω.restrict U).IsAlt := fun x => hω x
            simpa [symplecticCount, q] using symplecticCount_two haltU hUnd hUdim
        rw [symplecticCount_two hω hnd hW] at heq_pairs
        have hpos_fib : 0 < q ^ (2 * r) * qBinom (q ^ 2) (r + 1) 1 :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.qBinom_pos (q ^ 2) (by omega))
        apply Nat.mul_right_cancel hpos_fib
        change symplecticCount ω (2 * (r + 1)) * (q ^ (2 * r) * qBinom (q ^ 2) (r + 1) 1) =
          q ^ (2 * (r + 1) * (m' + 1 - (r + 1))) * qBinom (q ^ 2) (m' + 1) (r + 1) *
            (q ^ (2 * r) * qBinom (q ^ 2) (r + 1) 1)
        rw [heq_pairs]
        have hqb := qBinom_succ_succ_mul_one (Q := q ^ 2) (by nlinarith) hrm'
        have hexp : 2 * (r + 1) * (m' + 1 - (r + 1)) + 2 * r = 2 * m' + 2 * r * (m' - r) := by
          rw [Nat.add_sub_add_right]
          have : 2 * (r + 1) * (m' - r) = 2 * r * (m' - r) + 2 * (m' - r) := by ring
          omega
        calc
          q ^ (2 * (m' + 1 - 1)) * qBinom (q ^ 2) (m' + 1) 1 *
              (q ^ (2 * r * (m' - r)) * qBinom (q ^ 2) m' r)
            = (q ^ (2 * m') * q ^ (2 * r * (m' - r))) *
                (qBinom (q ^ 2) (m' + 1) 1 * qBinom (q ^ 2) m' r) := by
              rw [Nat.add_sub_cancel]; ring
          _ = q ^ (2 * (r + 1) * (m' + 1 - (r + 1)) + 2 * r) *
                (qBinom (q ^ 2) (m' + 1) (r + 1) * qBinom (q ^ 2) (r + 1) 1) := by
              rw [← pow_add, ← hexp, hqb]
          _ = q ^ (2 * (r + 1) * (m' + 1 - (r + 1))) * qBinom (q ^ 2) (m' + 1) (r + 1) *
                (q ^ (2 * r) * qBinom (q ^ 2) (r + 1) 1) := by
              rw [pow_add]; ring

end SymplecticEnumeration

end Papers.arxiv_2605_23120
