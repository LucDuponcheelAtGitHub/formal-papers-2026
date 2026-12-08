module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.DifferenceOperator
public import Papers.arxiv_2610_14135.Prerequisites.Combinatorics.SimpleGraph.TokenGraph.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corrected Fourth-Moment Identity for Two-Token Graphs

Formalization under standard Lean axioms of Section 5.2 ("Two-step coefficients and the fourth
moment") of Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs*
(`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- `Papers.arxiv_2610_14135.mem_complPair_of_adj`: membership in `({v, w} : Set V)ᶜ` for any
  common neighbor of `v` and `w`.
- `Papers.arxiv_2610_14135.correctedMomentOp`: the corrected fourth-moment operator
  `K_G = T_G^4 - 3 T_G^2 \Pi T_G^2`, together with `correctedMomentOp_def`,
  `correctedMomentOp_apply`, and `isoPermVec_correctedMomentOp`.
- `Papers.arxiv_2610_14135.corrected_moment_eq`,
  `Papers.arxiv_2610_14135.two_mul_sum_diffAdj_sq_le_corrected_moment`,
  `Papers.arxiv_2610_14135.corrected_moment_nonneg`, and
  `Papers.arxiv_2610_14135.isTwins_of_corrected_moment_eq_zero`: Lemma
  `\label{lem:corrected-moment}` (`\eqref{eq:corrected-moment}`), its nonnegativity, and the
  equality-case characterization forcing `v, w` to be twins.

## Source correspondence

`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`, Section 5.2:
- `\label{lem:corrected-moment}` / `\eqref{eq:corrected-moment}`:
  `correctedMomentOp`, `corrected_moment_eq`, `two_mul_sum_diffAdj_sq_le_corrected_moment`,
  `corrected_moment_nonneg`, `isTwins_of_corrected_moment_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Matrix

section CorrectedMoment

variable {V W : Type*}

/-- Any vertex adjacent to both `v` and `w` lies in `({v, w} : Set V)ᶜ`. -/
theorem mem_complPair_of_adj {G : SimpleGraph V} {v w z : V}
    (hvz : G.Adj v z) (hwz : G.Adj w z) : z ∈ ({v, w} : Set V)ᶜ := by
  simp [hvz.ne.symm, hwz.ne.symm]

/-- Corrected fourth-moment operator `K_G = T_G^4 - 3 T_G^2 \Pi T_G^2`. -/
noncomputable def correctedMomentOp (G : SimpleGraph V) [Finite V] {v w x y : V}
    (hvw : v ≠ w) (hxy : x ≠ y) :
    ({s : Finset V // s.card = 2} → ℝ) →ₗ[ℝ] ({s : Finset V // s.card = 2} → ℝ) :=
  tokenShiftOp G ^ 4 -
    (3 : ℝ) • ((tokenShiftOp G ^ 2) ∘ₗ diagProj hvw hxy ∘ₗ (tokenShiftOp G ^ 2))

/-- Definitional unfolding of `correctedMomentOp`. -/
theorem correctedMomentOp_def (G : SimpleGraph V) [Finite V] {v w x y : V}
    (hvw : v ≠ w) (hxy : x ≠ y) :
    correctedMomentOp G hvw hxy =
      tokenShiftOp G ^ 4 -
        (3 : ℝ) • ((tokenShiftOp G ^ 2) ∘ₗ diagProj hvw hxy ∘ₗ (tokenShiftOp G ^ 2)) := by
  rfl

@[simp]
theorem correctedMomentOp_apply (G : SimpleGraph V) [Finite V] {v w x y : V}
    (hvw : v ≠ w) (hxy : x ≠ y) (u : {s : Finset V // s.card = 2} → ℝ) :
    correctedMomentOp G hvw hxy u =
      (tokenShiftOp G ^ 4) u -
        (3 : ℝ) • (tokenShiftOp G ^ 2) (diagProj hvw hxy ((tokenShiftOp G ^ 2) u)) := by
  rfl

/-- Isomorphisms intertwine `correctedMomentOp` whenever the unordered diagonal supports match. -/
theorem isoPermVec_correctedMomentOp {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] (φ : G.twoTokenGraph ≃g H.twoTokenGraph)
    {v w x y : V} (hvw : v ≠ w) (hxy : x ≠ y)
    {P Q R S : W} (hPQ : P ≠ Q) (hRS : R ≠ S) (hneq : tokenPair hPQ ≠ tokenPair hRS)
    (hset : ({φ (tokenPair hvw), φ (tokenPair hxy)} : Set {s : Finset W // s.card = 2}) =
      {tokenPair hPQ, tokenPair hRS})
    (u : {s : Finset V // s.card = 2} → ℝ) :
    isoPermVec φ (correctedMomentOp G hvw hxy u) =
      correctedMomentOp H hPQ hRS (isoPermVec φ u) := by
  simp only [correctedMomentOp_apply, isoPermVec_sub, isoPermVec_smul,
    isoPermVec_tokenShiftOp_pow, isoPermVec_diagProj_of_pair_eq φ hvw hxy hPQ hRS hneq hset]

private lemma tokenPair_fst_ne_snd' {a b : V} (hab : a ≠ b) (x y : ↥({a, b} : Set V)ᶜ) :
    tokenPair (ne_fst_of_mem_compl x) ≠ tokenPair (ne_snd_of_mem_compl y) := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hab h1
  · exact ne_fst_of_mem_compl y h1

private lemma tokenPair_fst_ne_self' {a b : V} (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    tokenPair (ne_fst_of_mem_compl x) ≠ tokenPair hab := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
  · exact ne_snd_of_mem_compl x h1.symm
  · exact hab h1

private lemma tokenPair_snd_ne_self' {a b : V} (hab : a ≠ b) (x : ↥({a, b} : Set V)ᶜ) :
    tokenPair (ne_snd_of_mem_compl x) ≠ tokenPair hab := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact hab h1.symm
  · exact ne_fst_of_mem_compl x h1.symm

private lemma tokenPair_compl_ne_fst' {a b : V} {i j y : ↥({a, b} : Set V)ᶜ} (hij : i ≠ j) :
    tokenPair (Subtype.coe_ne_coe.mpr hij) ≠ tokenPair (ne_fst_of_mem_compl y) := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact ne_fst_of_mem_compl i h1.symm
  · exact ne_fst_of_mem_compl j h1.symm

private lemma tokenPair_compl_ne_snd' {a b : V} {i j y : ↥({a, b} : Set V)ᶜ} (hij : i ≠ j) :
    tokenPair (Subtype.coe_ne_coe.mpr hij) ≠ tokenPair (ne_snd_of_mem_compl y) := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · exact ne_snd_of_mem_compl i h1.symm
  · exact ne_snd_of_mem_compl j h1.symm

private lemma tokenPair_compl_ne_self' {a b : V} {i j : ↥({a, b} : Set V)ᶜ} (hij : i ≠ j)
    (hab : a ≠ b) : tokenPair (Subtype.coe_ne_coe.mpr hij) ≠ tokenPair hab := by
  intro h; rw [tokenPair_eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ne_fst_of_mem_compl i h1.symm
  · exact ne_snd_of_mem_compl i h1.symm

private lemma tokenPair_fst_inj' {a b : V} {x y : ↥({a, b} : Set V)ᶜ}
    (h : tokenPair (ne_fst_of_mem_compl x) = tokenPair (ne_fst_of_mem_compl y)) : x = y := by
  rw [tokenPair_eq_iff] at h
  rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
  · exact Subtype.ext h1
  · exact (ne_fst_of_mem_compl y h1).elim

private lemma tokenPair_snd_inj' {a b : V} {x y : ↥({a, b} : Set V)ᶜ}
    (h : tokenPair (ne_snd_of_mem_compl x) = tokenPair (ne_snd_of_mem_compl y)) : x = y := by
  rw [tokenPair_eq_iff] at h
  rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
  · exact Subtype.ext h1
  · exact (ne_snd_of_mem_compl y h1).elim

private lemma tokenPair_partition' {a b : V} (hab : a ≠ b) (P : {s : Finset V // s.card = 2}) :
    P = tokenPair hab ∨
      (∃ i : ↥({a, b} : Set V)ᶜ, P = tokenPair (ne_fst_of_mem_compl i)) ∨
      (∃ i : ↥({a, b} : Set V)ᶜ, P = tokenPair (ne_snd_of_mem_compl i)) ∨
      (∃ (i j : ↥({a, b} : Set V)ᶜ) (hij : i ≠ j),
        P = tokenPair (Subtype.coe_ne_coe.mpr hij)) := by
  obtain ⟨p, q, hpq, rfl⟩ := exists_tokenPair_eq P
  have mem_compl : ∀ {z : V}, z ≠ a → z ≠ b → z ∈ ({a, b} : Set V)ᶜ := by
    intro z hza hzb; simp [hza, hzb]
  by_cases hpa : p = a
  · subst hpa; by_cases hqb : q = b
    · subst hqb; exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨⟨q, mem_compl hpq.symm hqb⟩, rfl⟩)
  · by_cases hpb : p = b
    · subst hpb; by_cases hqa : q = a
      · subst hqa; exact Or.inl (tokenPair_comm hpq)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨q, mem_compl hqa hpq.symm⟩, rfl⟩))
    · have hp_mem := mem_compl hpa hpb
      by_cases hqa : q = a
      · subst hqa; exact Or.inr (Or.inl ⟨⟨p, hp_mem⟩, tokenPair_comm hpq⟩)
      · by_cases hqb : q = b
        · subst hqb; exact Or.inr (Or.inr (Or.inl ⟨⟨p, hp_mem⟩, tokenPair_comm hpq⟩))
        · have hq_mem := mem_compl hqa hqb
          have hij : (⟨p, hp_mem⟩ : ↥({a, b} : Set V)ᶜ) ≠ ⟨q, hq_mem⟩ :=
            fun h ↦ hpq (congrArg Subtype.val h)
          exact Or.inr (Or.inr (Or.inr ⟨⟨p, hp_mem⟩, ⟨q, hq_mem⟩, hij, rfl⟩))

private lemma tokenShiftOp_sq_diffVec_eq (G : SimpleGraph V) [Finite V] {v w : V}
    [Fintype ↥({v, w} : Set V)ᶜ] [DecidableEq V] (hvw : v ≠ w)
    (z : ↥({v, w} : Set V)ᶜ) :
    (tokenShiftOp G ^ 2) (diffVec hvw z) =
      (∑ j : ↥({v, w} : Set V)ᶜ, (deletedShiftMat G hvw ^ 2) j z • diffVec hvw j) +
        (∑ i : ↥({v, w} : Set V)ᶜ, deletedShiftMat G hvw i z • remVec G hvw i) +
        tokenShiftOp G (remVec G hvw z) := by
  rw [sq, mul_apply_eq_comp, tokenShiftOp_diffVec G hvw z, map_add, map_sum]
  simp_rw [map_smul, tokenShiftOp_diffVec G hvw, smul_add, Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hB2 : ∑ x : ↥({v, w} : Set V)ᶜ, ∑ i : ↥({v, w} : Set V)ᶜ,
      (deletedShiftMat G hvw i z * deletedShiftMat G hvw x i) • diffVec hvw x =
      ∑ j : ↥({v, w} : Set V)ᶜ, (deletedShiftMat G hvw ^ 2) j z • diffVec hvw j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext P
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hB2, add_assoc]

private lemma tokenShiftOp_remVec_eq_sum (G : SimpleGraph V) [Finite V] {v w : V}
    [Fintype ↥({v, w} : Set V)ᶜ] (hvw : v ≠ w) {z : ↥({v, w} : Set V)ᶜ}
    (hzΔ : diffAdj G hvw z = 0) :
    tokenShiftOp G (remVec G hvw z) =
      ∑ i : ↥({v, w} : Set V)ᶜ, let _ := Classical.propDecidable;
        if hiz : i = z then 0
        else diffAdj G hvw i •
          tokenShiftOp G
            (tokenBasisVec (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz)))) := by
  classical
  rw [remVec_eq_sum, hzΔ, zero_smul, sub_zero, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only; split_ifs <;> simp

private noncomputable def cCoeff (G : SimpleGraph V) {v w : V} (hvw : v ≠ w)
    [Fintype ↥({v, w} : Set V)ᶜ] (z : ↥({v, w} : Set V)ᶜ) : ℝ :=
  let _ := Classical.propDecidable
  ∑ i : ↥({v, w} : Set V)ᶜ, if G.Adj z.1 i.1 then diffAdj G hvw i else 0

private lemma tokenShiftOp_sq_diffVec_apply_self (G : SimpleGraph V) [Finite V] {v w : V}
    [Fintype ↥({v, w} : Set V)ᶜ] (hvw : v ≠ w) {z : ↥({v, w} : Set V)ᶜ}
    (hzΔ : diffAdj G hvw z = 0) :
    (tokenShiftOp G ^ 2) (diffVec hvw z) (tokenPair hvw) = -cCoeff G hvw z := by
  classical
  rw [tokenShiftOp_sq_diffVec_eq G hvw z, Pi.add_apply, Pi.add_apply,
    tokenShiftOp_remVec_eq_sum G hvw hzΔ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, remVec_apply_tokenPair_self]
  have h1 : ∑ j : ↥({v, w} : Set V)ᶜ,
      (deletedShiftMat G hvw ^ 2) j z * diffVec hvw j (tokenPair hvw) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [diffVec_apply, (tokenPair_fst_ne_self' hvw j).symm,
        (tokenPair_snd_ne_self' hvw j).symm]
  have h2 : ∑ i : ↥({v, w} : Set V)ᶜ, deletedShiftMat G hvw i z * (-diffAdj G hvw i) =
      -cCoeff G hvw z := by
    rw [cCoeff, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiz : i = z
    · subst hiz; simp [hzΔ]
    · rw [deletedShiftMat_apply_ne hvw hiz, G.adj_comm i.1 z.1]
      split_ifs <;> ring
  rw [h1, h2, zero_add, add_eq_left]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [dite_apply]
  split_ifs with hiz
  · rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hne : tokenPair hvw ≠
        tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz)) :=
      (tokenPair_compl_ne_self' (Ne.symm hiz) hvw).symm
    have hnad : ¬ G.twoTokenGraph.Adj (tokenPair hvw)
        (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz))) :=
      not_adj_tokenPair_of_ne G hvw (Subtype.coe_ne_coe.mpr (Ne.symm hiz))
        (ne_fst_of_mem_compl z) (ne_fst_of_mem_compl i)
        (ne_snd_of_mem_compl z) (ne_snd_of_mem_compl i)
    rw [tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj G hne hnad, mul_zero]

private lemma tokenShiftOp_sq_diffVec_apply_fst (G : SimpleGraph V) [Finite V] {v w : V}
    [Fintype ↥({v, w} : Set V)ᶜ] [DecidableEq V] (hvw : v ≠ w)
    {z k : ↥({v, w} : Set V)ᶜ} (hzΔ : diffAdj G hvw z = 0)
    (hvz : G.Adj v z.1) (hkz : k ≠ z) :
    (tokenShiftOp G ^ 2) (diffVec hvw z) (tokenPair (ne_fst_of_mem_compl k)) =
      (deletedShiftMat G hvw ^ 2) k z + diffAdj G hvw k := by
  rw [tokenShiftOp_sq_diffVec_eq G hvw z, Pi.add_apply, Pi.add_apply,
    tokenShiftOp_remVec_eq_sum G hvw hzΔ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, remVec_apply_tokenPair_fst,
    mul_zero, Finset.sum_const_zero, add_zero]
  have h1 : ∑ j : ↥({v, w} : Set V)ᶜ, (deletedShiftMat G hvw ^ 2) j z *
      diffVec hvw j (tokenPair (ne_fst_of_mem_compl k)) = (deletedShiftMat G hvw ^ 2) k z := by
    rw [Finset.sum_eq_single k]
    · simp [diffVec_apply, tokenPair_fst_ne_snd' hvw k k]
    · intro j _ hjk
      have ha : tokenPair (ne_fst_of_mem_compl k) ≠ tokenPair (ne_fst_of_mem_compl j) :=
        fun h ↦ hjk (tokenPair_fst_inj' h).symm
      have hb : tokenPair (ne_fst_of_mem_compl k) ≠ tokenPair (ne_snd_of_mem_compl j) :=
        tokenPair_fst_ne_snd' hvw k j
      simp [diffVec_apply, ha, hb]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [h1]
  congr 1
  rw [Finset.sum_eq_single k]
  · split_ifs with h
    · exact (hkz h).elim
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hadj : G.twoTokenGraph.Adj (tokenPair (ne_fst_of_mem_compl k))
          (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hkz))) := by
        rw [tokenPair_comm (ne_fst_of_mem_compl k),
          tokenPair_comm (Subtype.coe_ne_coe.mpr (Ne.symm hkz)),
          tokenGraph_two_adj_tokenPair_left]
        exact hvz
      rw [tokenShiftOp_tokenBasisVec_apply_of_adj G hadj, mul_one]
  · intro i _ hik
    split_ifs with hiz
    · rfl
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hne := (tokenPair_compl_ne_fst' (Ne.symm hiz) (y := k)).symm
      have hnad : ¬ G.twoTokenGraph.Adj (tokenPair (ne_fst_of_mem_compl k))
          (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz))) :=
        not_adj_tokenPair_of_ne G _ _ (ne_fst_of_mem_compl z) (ne_fst_of_mem_compl i)
          (Subtype.coe_ne_coe.mpr hkz) (Subtype.coe_ne_coe.mpr hik.symm)
      rw [tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj G hne hnad, mul_zero]
  · intro h; exact (h (Finset.mem_univ k)).elim

private lemma tokenShiftOp_sq_diffVec_apply_snd (G : SimpleGraph V) [Finite V] {v w : V}
    [Fintype ↥({v, w} : Set V)ᶜ] [DecidableEq V] (hvw : v ≠ w)
    {z k : ↥({v, w} : Set V)ᶜ} (hzΔ : diffAdj G hvw z = 0)
    (hwz : G.Adj w z.1) (hkz : k ≠ z) :
    (tokenShiftOp G ^ 2) (diffVec hvw z) (tokenPair (ne_snd_of_mem_compl k)) =
      -(deletedShiftMat G hvw ^ 2) k z + diffAdj G hvw k := by
  rw [tokenShiftOp_sq_diffVec_eq G hvw z, Pi.add_apply, Pi.add_apply,
    tokenShiftOp_remVec_eq_sum G hvw hzΔ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, remVec_apply_tokenPair_snd,
    mul_zero, Finset.sum_const_zero, add_zero]
  have h1 : ∑ j : ↥({v, w} : Set V)ᶜ, (deletedShiftMat G hvw ^ 2) j z *
      diffVec hvw j (tokenPair (ne_snd_of_mem_compl k)) = -(deletedShiftMat G hvw ^ 2) k z := by
    rw [Finset.sum_eq_single k]
    · simp [diffVec_apply, (tokenPair_fst_ne_snd' hvw k k).symm]
    · intro j _ hjk
      have ha : tokenPair (ne_snd_of_mem_compl k) ≠ tokenPair (ne_fst_of_mem_compl j) :=
        (tokenPair_fst_ne_snd' hvw j k).symm
      have hb : tokenPair (ne_snd_of_mem_compl k) ≠ tokenPair (ne_snd_of_mem_compl j) :=
        fun h ↦ hjk (tokenPair_snd_inj' h).symm
      simp [diffVec_apply, ha, hb]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [h1]
  congr 1
  rw [Finset.sum_eq_single k]
  · split_ifs with h
    · exact (hkz h).elim
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hadj : G.twoTokenGraph.Adj (tokenPair (ne_snd_of_mem_compl k))
          (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hkz))) := by
        rw [tokenPair_comm (ne_snd_of_mem_compl k),
          tokenPair_comm (Subtype.coe_ne_coe.mpr (Ne.symm hkz)),
          tokenGraph_two_adj_tokenPair_left]
        exact hwz
      rw [tokenShiftOp_tokenBasisVec_apply_of_adj G hadj, mul_one]
  · intro i _ hik
    split_ifs with hiz
    · rfl
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hne := (tokenPair_compl_ne_snd' (Ne.symm hiz) (y := k)).symm
      have hnad : ¬ G.twoTokenGraph.Adj (tokenPair (ne_snd_of_mem_compl k))
          (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz))) :=
        not_adj_tokenPair_of_ne G _ _ (ne_snd_of_mem_compl z) (ne_snd_of_mem_compl i)
          (Subtype.coe_ne_coe.mpr hkz) (Subtype.coe_ne_coe.mpr hik.symm)
      rw [tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj G hne hnad, mul_zero]
  · intro h; exact (h (Finset.mem_univ k)).elim

private lemma tokenShiftOp_sq_diffVec_apply_pair_eq_cCoeff (G : SimpleGraph V) [Finite V]
    {v w : V} [Fintype ↥({v, w} : Set V)ᶜ] (hvw : v ≠ w)
    {z k : ↥({v, w} : Set V)ᶜ} (hzk : z ≠ k)
    (hzΔ : diffAdj G hvw z = 0) (hkΔ : diffAdj G hvw k = 0) :
    (tokenShiftOp G ^ 2) (diffVec hvw z) (tokenPair (Subtype.coe_ne_coe.mpr hzk)) =
      cCoeff G hvw k := by
  classical
  rw [tokenShiftOp_sq_diffVec_eq G hvw z, Pi.add_apply, Pi.add_apply,
    tokenShiftOp_remVec_eq_sum G hvw hzΔ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ j : ↥({v, w} : Set V)ᶜ, (deletedShiftMat G hvw ^ 2) j z *
      diffVec hvw j (tokenPair (Subtype.coe_ne_coe.mpr hzk)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [diffVec_apply, tokenPair_compl_ne_fst' hzk (y := j),
        tokenPair_compl_ne_snd' hzk (y := j)]
  have h2 : ∑ i : ↥({v, w} : Set V)ᶜ, deletedShiftMat G hvw i z *
      remVec G hvw i (tokenPair (Subtype.coe_ne_coe.mpr hzk)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      by_cases hiz : i = z
      · subst hiz; rw [remVec_apply_tokenPair_compl G hvw hzk, hkΔ, mul_zero]
      · by_cases hik : i = k
        · subst hik; rw [tokenPair_comm (Subtype.coe_ne_coe.mpr hzk),
            remVec_apply_tokenPair_compl G hvw hzk.symm, hzΔ, mul_zero]
        · rw [remVec_apply_tokenPair_compl_of_ne G hvw hzk (Ne.symm hiz) (Ne.symm hik),
            mul_zero]
  rw [h1, h2, zero_add, zero_add, cCoeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hiz : i = z
  · subst hiz; split_ifs <;> simp [hzΔ]
  · by_cases hik : i = k
    · subst hik; split_ifs <;> simp [hkΔ]
    · by_cases hadj : G.Adj k.1 i.1
      · split_ifs
        simp only [Pi.smul_apply, smul_eq_mul]
        have hadj2 : G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hzk))
            (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz))) :=
          (tokenGraph_two_adj_tokenPair_left G _ _).mpr hadj
        rw [tokenShiftOp_tokenBasisVec_apply_of_adj G hadj2, mul_one]
      · split_ifs
        simp only [Pi.smul_apply, smul_eq_mul]
        have hne : tokenPair (Subtype.coe_ne_coe.mpr hzk) ≠
            tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz)) := by
          intro h'; rw [tokenPair_eq_iff] at h'
          rcases h' with ⟨_, h1'⟩ | ⟨h1', _⟩
          · exact hik (Subtype.ext h1'.symm)
          · exact hiz (Subtype.ext h1'.symm)
        have hnad2 : ¬ G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hzk))
            (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz))) := by
          rw [tokenGraph_two_adj_tokenPair_left]; exact hadj
        rw [tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj G hne hnad2, mul_zero]

private lemma tokenShiftOp_sq_diffVec_apply_compl_other (G : SimpleGraph V) [Finite V]
    {v w : V} (hvw : v ≠ w) {z i j : ↥({v, w} : Set V)ᶜ} (hij : i ≠ j)
    (hzΔ : diffAdj G hvw z = 0) (hiΔ : diffAdj G hvw i = 0)
    (hnadj : ¬ G.Adj i.1 z.1) (hiz : i ≠ z) (hjz : j ≠ z) :
    (tokenShiftOp G ^ 2) (diffVec hvw z) (tokenPair (Subtype.coe_ne_coe.mpr hij)) = 0 := by
  classical
  let _ : Fintype ↥({v, w} : Set V)ᶜ := Fintype.ofFinite _
  rw [tokenShiftOp_sq_diffVec_eq G hvw z, Pi.add_apply, Pi.add_apply,
    tokenShiftOp_remVec_eq_sum G hvw hzΔ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ m : ↥({v, w} : Set V)ᶜ, (deletedShiftMat G hvw ^ 2) m z *
      diffVec hvw m (tokenPair (Subtype.coe_ne_coe.mpr hij)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      simp [diffVec_apply, tokenPair_compl_ne_fst' hij (y := m),
        tokenPair_compl_ne_snd' hij (y := m)]
  have h2 : ∑ m : ↥({v, w} : Set V)ᶜ, deletedShiftMat G hvw m z *
      remVec G hvw m (tokenPair (Subtype.coe_ne_coe.mpr hij)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      by_cases hmi : m = i
      · subst hmi; rw [deletedShiftMat_apply_ne hvw hiz]; simp [hnadj]
      · by_cases hmj : m = j
        · subst hmj; rw [tokenPair_comm (Subtype.coe_ne_coe.mpr hij),
            remVec_apply_tokenPair_compl G hvw hij.symm, hiΔ, mul_zero]
        · rw [remVec_apply_tokenPair_compl_of_ne G hvw hij (Ne.symm hmi) (Ne.symm hmj),
            mul_zero]
  rw [h1, h2, zero_add, zero_add]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  split_ifs with hmz
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hne : tokenPair (Subtype.coe_ne_coe.mpr hij) ≠
        tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hmz)) := by
      intro h; rw [tokenPair_eq_iff] at h
      rcases h with ⟨h1', _⟩ | ⟨_, h1'⟩
      · exact hiz (Subtype.ext h1')
      · exact hjz (Subtype.ext h1')
    by_cases hmi : m = i
    · subst hmi; simp [hiΔ]
    · by_cases hmj : m = j
      · subst hmj
        have hnad : ¬ G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
            (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hmz))) := by
          rw [tokenPair_comm (Subtype.coe_ne_coe.mpr hij),
            tokenPair_comm (Subtype.coe_ne_coe.mpr (Ne.symm hmz)),
            tokenGraph_two_adj_tokenPair_left]
          exact hnadj
        rw [tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj G hne hnad, mul_zero]
      · have hnad : ¬ G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
            (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hmz))) :=
          not_adj_tokenPair_of_ne G _ _ (Subtype.coe_ne_coe.mpr hiz)
            (Subtype.coe_ne_coe.mpr (Ne.symm hmi)) (Subtype.coe_ne_coe.mpr hjz)
            (Subtype.coe_ne_coe.mpr (Ne.symm hmj))
        rw [tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj G hne hnad, mul_zero]

private lemma tokenShiftOp_sq_diffVec_apply_compl_clean (G : SimpleGraph V) [Finite V]
    {v w : V} (hvw : v ≠ w) {z i j : ↥({v, w} : Set V)ᶜ} (hij : i ≠ j)
    (hzΔ : diffAdj G hvw z = 0) (hiz : i ≠ z) (hjz : j ≠ z) :
    (tokenShiftOp G ^ 2) (diffVec hvw z) (tokenPair (Subtype.coe_ne_coe.mpr hij)) =
      let _ := Classical.propDecidable
      2 * ((if G.Adj z.1 i.1 then diffAdj G hvw j else 0) +
        (if G.Adj z.1 j.1 then diffAdj G hvw i else 0)) := by
  classical
  let _ : Fintype ↥({v, w} : Set V)ᶜ := Fintype.ofFinite _
  rw [tokenShiftOp_sq_diffVec_eq G hvw z, Pi.add_apply, Pi.add_apply,
    tokenShiftOp_remVec_eq_sum G hvw hzΔ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ m : ↥({v, w} : Set V)ᶜ, (deletedShiftMat G hvw ^ 2) m z *
      diffVec hvw m (tokenPair (Subtype.coe_ne_coe.mpr hij)) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      simp [diffVec_apply, tokenPair_compl_ne_fst' hij (y := m),
        tokenPair_compl_ne_snd' hij (y := m)]
  have h2 : ∑ m : ↥({v, w} : Set V)ᶜ, deletedShiftMat G hvw m z *
      remVec G hvw m (tokenPair (Subtype.coe_ne_coe.mpr hij)) =
      (if G.Adj z.1 i.1 then diffAdj G hvw j else 0) +
        (if G.Adj z.1 j.1 then diffAdj G hvw i else 0) := by
    have hsplit : ∑ m : ↥({v, w} : Set V)ᶜ, deletedShiftMat G hvw m z *
        remVec G hvw m (tokenPair (Subtype.coe_ne_coe.mpr hij)) =
        deletedShiftMat G hvw i z *
            remVec G hvw i (tokenPair (Subtype.coe_ne_coe.mpr hij)) +
          deletedShiftMat G hvw j z *
            remVec G hvw j (tokenPair (Subtype.coe_ne_coe.mpr hij)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have h0 : ∑ m ∈ (Finset.univ.erase i).erase j, deletedShiftMat G hvw m z *
          remVec G hvw m (tokenPair (Subtype.coe_ne_coe.mpr hij)) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ by
          have hmj := (Finset.mem_erase.mp hm).1
          have hmi := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          rw [remVec_apply_tokenPair_compl_of_ne G hvw hij (Ne.symm hmi) (Ne.symm hmj),
            mul_zero]
      rw [h0, add_zero]
    rw [hsplit, remVec_apply_tokenPair_compl G hvw hij,
      tokenPair_comm (Subtype.coe_ne_coe.mpr hij),
      remVec_apply_tokenPair_compl G hvw hij.symm, deletedShiftMat_apply_ne hvw hiz,
      deletedShiftMat_apply_ne hvw hjz, G.adj_comm i.1 z.1, G.adj_comm j.1 z.1]
    split_ifs <;> ring
  rw [h1, h2, zero_add, two_mul]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  refine Eq.trans (congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_eq_zero fun m hm ↦ ?_))) ?_
  · have hmj := (Finset.mem_erase.mp hm).1
    have hmi := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    split_ifs with hmz
    · rfl
    · simp only [Pi.smul_apply, smul_eq_mul]
      have hne : tokenPair (Subtype.coe_ne_coe.mpr hij) ≠
          tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hmz)) := by
        intro h; rw [tokenPair_eq_iff] at h
        rcases h with ⟨h1', _⟩ | ⟨_, h1'⟩
        · exact hiz (Subtype.ext h1')
        · exact hjz (Subtype.ext h1')
      have hnad : ¬ G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
          (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hmz))) :=
        not_adj_tokenPair_of_ne G _ _ (Subtype.coe_ne_coe.mpr hiz)
          (Subtype.coe_ne_coe.mpr (Ne.symm hmi)) (Subtype.coe_ne_coe.mpr hjz)
          (Subtype.coe_ne_coe.mpr (Ne.symm hmj))
      rw [tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj G hne hnad, mul_zero]
  · rw [add_zero, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases hadj : G.Adj z.1 i.1
      · rw [dite_apply]; split_ifs with h
        · exact (hjz h).elim
        · simp only [Pi.smul_apply, smul_eq_mul]
          have hadj2 : G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
              (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hjz))) := by
            rw [tokenPair_comm (Subtype.coe_ne_coe.mpr hij),
              tokenPair_comm (Subtype.coe_ne_coe.mpr (Ne.symm hjz)),
              tokenGraph_two_adj_tokenPair_left, G.adj_comm]
            exact hadj
          rw [tokenShiftOp_tokenBasisVec_apply_of_adj G hadj2, mul_one]
      · rw [dite_apply]; split_ifs with h
        · exact (hjz h).elim
        · simp only [Pi.smul_apply, smul_eq_mul]
          have hne : tokenPair (Subtype.coe_ne_coe.mpr hij) ≠
              tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hjz)) := by
            intro h'; rw [tokenPair_eq_iff] at h'
            rcases h' with ⟨h1', _⟩ | ⟨_, h1'⟩
            · exact hiz (Subtype.ext h1')
            · exact hjz (Subtype.ext h1')
          have hnad2 : ¬ G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
              (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hjz))) := by
            rw [tokenPair_comm (Subtype.coe_ne_coe.mpr hij),
              tokenPair_comm (Subtype.coe_ne_coe.mpr (Ne.symm hjz)),
              tokenGraph_two_adj_tokenPair_left, G.adj_comm]
            exact hadj
          rw [tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj G hne hnad2, mul_zero]
    · by_cases hadj : G.Adj z.1 j.1
      · rw [dite_apply]; split_ifs with h
        · exact (hiz h).elim
        · simp only [Pi.smul_apply, smul_eq_mul]
          have hadj2 : G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
              (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz))) := by
            rw [tokenPair_comm (Subtype.coe_ne_coe.mpr (Ne.symm hiz)),
              tokenGraph_two_adj_tokenPair_left, G.adj_comm]
            exact hadj
          rw [tokenShiftOp_tokenBasisVec_apply_of_adj G hadj2, mul_one]
      · rw [dite_apply]; split_ifs with h
        · exact (hiz h).elim
        · simp only [Pi.smul_apply, smul_eq_mul]
          have hne : tokenPair (Subtype.coe_ne_coe.mpr hij) ≠
              tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz)) := by
            intro h'; rw [tokenPair_eq_iff] at h'
            rcases h' with ⟨h1', _⟩ | ⟨_, h1'⟩
            · exact hiz (Subtype.ext h1')
            · exact hjz (Subtype.ext h1')
          have hnad2 : ¬ G.twoTokenGraph.Adj (tokenPair (Subtype.coe_ne_coe.mpr hij))
              (tokenPair (Subtype.coe_ne_coe.mpr (Ne.symm hiz))) := by
            rw [tokenPair_comm (Subtype.coe_ne_coe.mpr (Ne.symm hiz)),
              tokenGraph_two_adj_tokenPair_left, G.adj_comm]
            exact hadj
          rw [tokenShiftOp_tokenBasisVec_apply_of_ne_of_not_adj G hne hnad2, mul_zero]

private lemma deletedShiftMat_sq_eq_zero_of_commonNeighbors (G : SimpleGraph V)
    {v w x y : V} [Fintype ↥({v, w} : Set V)ᶜ] [DecidableEq V]
    (hvw : v ≠ w) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hwx : G.Adj w x) (hvy : G.Adj v y) (hwy : G.Adj w y)
    (hnadj : ¬ G.Adj x y) (hcn : G.commonNeighbors x y = {v, w}) :
    (deletedShiftMat G hvw ^ 2)
        ⟨x, mem_complPair_of_adj hvx hwx⟩ ⟨y, mem_complPair_of_adj hvy hwy⟩ = 0 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let xU : ↥({v, w} : Set V)ᶜ := ⟨x, mem_complPair_of_adj hvx hwx⟩
  let yU : ↥({v, w} : Set V)ᶜ := ⟨y, mem_complPair_of_adj hvy hwy⟩
  have hxyU : xU ≠ yU := fun h ↦ hxy (congrArg Subtype.val h)
  rw [sq, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hkx : k = xU
  · subst hkx
    rw [deletedShiftMat_apply_ne hvw hxyU,
      ite_eq_right_iff.mpr fun h ↦ (hnadj h).elim, mul_zero]
  · by_cases hky : k = yU
    · subst hky
      rw [deletedShiftMat_apply_ne hvw hxyU,
        ite_eq_right_iff.mpr fun h ↦ (hnadj h).elim, zero_mul]
    · rw [deletedShiftMat_apply_ne hvw (Ne.symm hkx), deletedShiftMat_apply_ne hvw hky]
      by_cases hxk : G.Adj x k.1
      · have hnyk : ¬ G.Adj k.1 y := fun hky' ↦ by
          have hmem : k.1 ∈ G.commonNeighbors x y := ⟨hxk, hky'.symm⟩
          rw [hcn] at hmem
          exact k.2 hmem
        rw [ite_eq_right_iff.mpr fun h ↦ (hnyk h).elim, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hxk h).elim, zero_mul]

/-- Main corrected fourth-moment identity (`\label{lem:corrected-moment}`,
`\eqref{eq:corrected-moment}`). -/
theorem corrected_moment_eq (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] {v w x y : V}
    [Fintype ↥({v, w} : Set V)ᶜ] [DecidableEq V]
    (hvw : v ≠ w) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hwx : G.Adj w x) (hvy : G.Adj v y) (hwy : G.Adj w y)
    (hnadj : ¬ G.Adj x y) (hcn : G.commonNeighbors x y = {v, w}) :
    diffVec hvw ⟨x, mem_complPair_of_adj hvx hwx⟩ ⬝ᵥ
        correctedMomentOp G hvw hxy (diffVec hvw ⟨y, mem_complPair_of_adj hvy hwy⟩) =
      2 * (deletedShiftMat G hvw ^ 4)
          ⟨x, mem_complPair_of_adj hvx hwx⟩ ⟨y, mem_complPair_of_adj hvy hwy⟩ +
        2 * ∑ i : ↥({v, w} : Set V)ᶜ, (diffAdj G hvw i) ^ 2 := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let xU : ↥({v, w} : Set V)ᶜ := ⟨x, mem_complPair_of_adj hvx hwx⟩
  let yU : ↥({v, w} : Set V)ᶜ := ⟨y, mem_complPair_of_adj hvy hwy⟩
  have hxyU : xU ≠ yU := fun h ↦ hxy (congrArg Subtype.val h)
  have hxy_eq : tokenPair hxy = tokenPair (Subtype.coe_ne_coe.mpr hxyU) := rfl
  have hxΔ : diffAdj G hvw xU = 0 := diffAdj_eq_zero_of_adj hvw hvx hwx
  have hyΔ : diffAdj G hvw yU = 0 := diffAdj_eq_zero_of_adj hvw hvy hwy
  have hB2_xy : (deletedShiftMat G hvw ^ 2) xU yU = 0 :=
    deletedShiftMat_sq_eq_zero_of_commonNeighbors G hvw hxy hvx hwx hvy hwy hnadj hcn
  have hB2_yx : (deletedShiftMat G hvw ^ 2) yU xU = 0 := by
    have hsym := congrFun (congrFun (deletedShiftMat_pow_symm G hvw 2) yU) xU
    rw [Matrix.transpose_apply] at hsym
    exact hsym.symm.trans hB2_xy
  let ux := (tokenShiftOp G ^ 2) (diffVec hvw xU)
  let uy := (tokenShiftOp G ^ 2) (diffVec hvw yU)
  have hsplit_op : diffVec hvw xU ⬝ᵥ correctedMomentOp G hvw hxy (diffVec hvw yU) =
      ux ⬝ᵥ uy - 3 * (ux ⬝ᵥ diagProj hvw hxy uy) := by
    rw [correctedMomentOp_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have h4 : diffVec hvw xU ⬝ᵥ (tokenShiftOp G ^ 4) (diffVec hvw yU) = ux ⬝ᵥ uy := by
      have hp : tokenShiftOp G ^ 4 = tokenShiftOp G ^ 2 * tokenShiftOp G ^ 2 := by
        rw [← pow_add]
      rw [hp, mul_apply_eq_comp, dotProduct_tokenShiftOp_pow G 2]
    have h2 : diffVec hvw xU ⬝ᵥ
        (tokenShiftOp G ^ 2) (diagProj hvw hxy ((tokenShiftOp G ^ 2) (diffVec hvw yU))) =
        ux ⬝ᵥ diagProj hvw hxy uy := by
      rw [dotProduct_tokenShiftOp_pow G 2]
    rw [h4, h2]
  have hux_vw : ux (tokenPair hvw) = -cCoeff G hvw xU :=
    tokenShiftOp_sq_diffVec_apply_self G hvw hxΔ
  have huy_vw : uy (tokenPair hvw) = -cCoeff G hvw yU :=
    tokenShiftOp_sq_diffVec_apply_self G hvw hyΔ
  have hux_xy : ux (tokenPair hxy) = cCoeff G hvw yU := by
    dsimp only [ux]; rw [hxy_eq]
    exact tokenShiftOp_sq_diffVec_apply_pair_eq_cCoeff G hvw hxyU hxΔ hyΔ
  have huy_xy : uy (tokenPair hxy) = cCoeff G hvw xU := by
    dsimp only [uy]; rw [hxy_eq, tokenPair_comm]
    exact tokenShiftOp_sq_diffVec_apply_pair_eq_cCoeff G hvw hxyU.symm hyΔ hxΔ
  have hproj : ux ⬝ᵥ diagProj hvw hxy uy = 2 * cCoeff G hvw xU * cCoeff G hvw yU := by
    rw [diagProj_dotProduct, hux_vw, huy_vw, hux_xy, huy_xy]; ring
  let S_fst : Finset {s : Finset V // s.card = 2} :=
    Finset.univ.image (fun k : ↥({v, w} : Set V)ᶜ ↦ tokenPair (ne_fst_of_mem_compl k))
  let S_snd : Finset {s : Finset V // s.card = 2} :=
    Finset.univ.image (fun k : ↥({v, w} : Set V)ᶜ ↦ tokenPair (ne_snd_of_mem_compl k))
  let S_base : Finset {s : Finset V // s.card = 2} :=
    insert (tokenPair hvw) (insert (tokenPair hxy) (S_fst ∪ S_snd))
  let S_compl : Finset {s : Finset V // s.card = 2} := Finset.univ \ S_base
  have h_vw_xy : tokenPair hvw ≠ tokenPair hxy := by
    rw [hxy_eq]; exact (tokenPair_compl_ne_self' hxyU hvw).symm
  have h_vw_fst : tokenPair hvw ∉ S_fst := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, S_fst]
    intro k hk; exact (tokenPair_fst_ne_self' hvw k) hk
  have h_vw_snd : tokenPair hvw ∉ S_snd := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, S_snd]
    intro k hk; exact (tokenPair_snd_ne_self' hvw k) hk
  have h_xy_fst : tokenPair hxy ∉ S_fst := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, S_fst]
    rw [hxy_eq]
    intro k hk; exact (tokenPair_compl_ne_fst' hxyU (y := k)) hk.symm
  have h_xy_snd : tokenPair hxy ∉ S_snd := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, S_snd]
    rw [hxy_eq]
    intro k hk; exact (tokenPair_compl_ne_snd' hxyU (y := k)) hk.symm
  have h_fst_snd : Disjoint S_fst S_snd := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S_fst, S_snd]
    rintro P ⟨i, rfl⟩ ⟨j, hj⟩
    exact tokenPair_fst_ne_snd' hvw i j hj.symm
  let g : {s : Finset V // s.card = 2} → ℝ := fun P ↦ ux P * uy P
  have hsum_univ : ux ⬝ᵥ uy = g (tokenPair hvw) + g (tokenPair hxy) +
      (∑ P ∈ S_fst, g P) + (∑ P ∈ S_snd, g P) + ∑ P ∈ S_compl, g P := by
    change ∑ P : {s : Finset V // s.card = 2}, g P = _
    have huniv_eq : (Finset.univ : Finset {s : Finset V // s.card = 2}) = S_base ∪ S_compl :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ S_base)).symm
    rw [huniv_eq, Finset.sum_union disjoint_sdiff_self_right]
    simp only [S_base]
    rw [Finset.sum_insert (by simp [h_vw_xy, h_vw_fst, h_vw_snd]),
      Finset.sum_insert (by simp [h_xy_fst, h_xy_snd]),
      Finset.sum_union h_fst_snd]
    ring
  have hsum_fst : ∑ P ∈ S_fst, g P =
      ∑ k : ↥({v, w} : Set V)ᶜ, ux (tokenPair (ne_fst_of_mem_compl k)) *
        uy (tokenPair (ne_fst_of_mem_compl k)) :=
    Finset.sum_image fun _ _ _ _ h ↦ tokenPair_fst_inj' h
  have hsum_snd : ∑ P ∈ S_snd, g P =
      ∑ k : ↥({v, w} : Set V)ᶜ, ux (tokenPair (ne_snd_of_mem_compl k)) *
        uy (tokenPair (ne_snd_of_mem_compl k)) :=
    Finset.sum_image fun _ _ _ _ h ↦ tokenPair_snd_inj' h
  have hsum_star : (∑ P ∈ S_fst, g P) + (∑ P ∈ S_snd, g P) =
      2 * (deletedShiftMat G hvw ^ 4) xU yU +
        2 * ∑ i : ↥({v, w} : Set V)ᶜ, (diffAdj G hvw i) ^ 2 := by
    rw [hsum_fst, hsum_snd, ← Finset.sum_add_distrib]
    have hterm : ∀ k : ↥({v, w} : Set V)ᶜ,
        ux (tokenPair (ne_fst_of_mem_compl k)) * uy (tokenPair (ne_fst_of_mem_compl k)) +
          ux (tokenPair (ne_snd_of_mem_compl k)) * uy (tokenPair (ne_snd_of_mem_compl k)) =
        2 * (deletedShiftMat G hvw ^ 2) xU k * (deletedShiftMat G hvw ^ 2) k yU +
          2 * (diffAdj G hvw k) ^ 2 := by
      intro k
      have hsym_kx : (deletedShiftMat G hvw ^ 2) k xU = (deletedShiftMat G hvw ^ 2) xU k := by
        have hsym := congrFun (congrFun (deletedShiftMat_pow_symm G hvw 2) xU) k
        simpa [Matrix.transpose_apply] using hsym
      by_cases hkx : k = xU
      · subst hkx
        have huy_vx := tokenShiftOp_sq_diffVec_apply_fst G hvw hyΔ hvy hxyU
        have huy_wx := tokenShiftOp_sq_diffVec_apply_snd G hvw hyΔ hwy hxyU
        dsimp only [ux, uy]
        rw [huy_vx, huy_wx, hB2_xy, hxΔ]; ring
      · by_cases hky : k = yU
        · subst hky
          have hux_vy := tokenShiftOp_sq_diffVec_apply_fst G hvw hxΔ hvx hxyU.symm
          have hux_wy := tokenShiftOp_sq_diffVec_apply_snd G hvw hxΔ hwx hxyU.symm
          dsimp only [ux, uy]
          rw [hux_vy, hux_wy, hB2_yx, hB2_xy, hyΔ]; ring
        · have hux_vk := tokenShiftOp_sq_diffVec_apply_fst G hvw hxΔ hvx hkx
          have huy_vk := tokenShiftOp_sq_diffVec_apply_fst G hvw hyΔ hvy hky
          have hux_wk := tokenShiftOp_sq_diffVec_apply_snd G hvw hxΔ hwx hkx
          have huy_wk := tokenShiftOp_sq_diffVec_apply_snd G hvw hyΔ hwy hky
          dsimp only [ux, uy]
          rw [hux_vk, huy_vk, hux_wk, huy_wk, hsym_kx]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hB4 : (deletedShiftMat G hvw ^ 4) xU yU =
        ∑ k : ↥({v, w} : Set V)ᶜ,
          (deletedShiftMat G hvw ^ 2) xU k * (deletedShiftMat G hvw ^ 2) k yU := by
      have hp : (deletedShiftMat G hvw ^ 4) =
          (deletedShiftMat G hvw ^ 2) * (deletedShiftMat G hvw ^ 2) := by
        rw [← pow_add]
      rw [hp, Matrix.mul_apply]
    rw [hB4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  let fx : ↥({v, w} : Set V)ᶜ → ℝ := fun k ↦
    let _ := Classical.propDecidable; if G.Adj x k.1 then diffAdj G hvw k else 0
  let gy : ↥({v, w} : Set V)ᶜ → ℝ := fun k ↦
    let _ := Classical.propDecidable; if G.Adj y k.1 then diffAdj G hvw k else 0
  have hfx_x : fx xU = 0 := by simp [fx, hxΔ]
  have hfx_y : fx yU = 0 := by simp [fx, hyΔ]
  have hgy_x : gy xU = 0 := by simp [gy, hxΔ]
  have hgy_y : gy yU = 0 := by simp [gy, hyΔ]
  have hf_g_zero : ∀ k : ↥({v, w} : Set V)ᶜ, fx k * gy k = 0 := fun k ↦ by
    by_cases hkx : G.Adj x k.1
    · have hny : ¬ G.Adj y k.1 := fun hky ↦ by
        have hmem : k.1 ∈ G.commonNeighbors x y := ⟨hkx, hky⟩
        rw [hcn] at hmem
        exact k.2 hmem
      simp [fx, gy, hkx, hny]
    · simp [fx, hkx]
  have hcompl_term : ∀ {i j : ↥({v, w} : Set V)ᶜ} (hij : i ≠ j),
      tokenPair (Subtype.coe_ne_coe.mpr hij) ∈ S_compl →
      g (tokenPair (Subtype.coe_ne_coe.mpr hij)) = 4 * (fx i * gy j + fx j * gy i) := by
    intro i j hij hmem
    have hnot_xy : tokenPair (Subtype.coe_ne_coe.mpr hij) ≠ tokenPair hxy := fun h ↦ by
      have hb : tokenPair hxy ∈ S_base :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      dsimp only [S_compl] at hmem
      exact (Finset.mem_sdiff.mp hmem).2 (h ▸ hb)
    by_cases hix : i = xU
    · subst hix
      have hjy : j ≠ yU := fun hjy ↦ hnot_xy (by subst hjy; rfl)
      have h0 := tokenShiftOp_sq_diffVec_apply_compl_other G hvw hij hyΔ hxΔ
        hnadj hxyU hjy
      dsimp only [g, ux, uy]
      rw [h0, mul_zero, hfx_x, hgy_x]; ring
    · by_cases hjx : j = xU
      · subst hjx
        have hiy : i ≠ yU := fun hiy ↦ hnot_xy (by subst hiy; exact tokenPair_comm _)
        dsimp only [g, ux, uy]
        rw [tokenPair_comm (Subtype.coe_ne_coe.mpr hij)]
        have h0 := tokenShiftOp_sq_diffVec_apply_compl_other G hvw hij.symm hyΔ hxΔ
          hnadj hxyU hiy
        rw [h0, mul_zero, hfx_x, hgy_x]; ring
      · by_cases hiy : i = yU
        · subst hiy
          have h0 := tokenShiftOp_sq_diffVec_apply_compl_other G hvw hij hxΔ hyΔ
            (fun h ↦ hnadj h.symm) hxyU.symm hjx
          dsimp only [g, ux, uy]
          rw [h0, zero_mul, hfx_y, hgy_y]; ring
        · by_cases hjy : j = yU
          · subst hjy
            dsimp only [g, ux, uy]
            rw [tokenPair_comm (Subtype.coe_ne_coe.mpr hij)]
            have h0 := tokenShiftOp_sq_diffVec_apply_compl_other G hvw hij.symm hxΔ hyΔ
              (fun h ↦ hnadj h.symm) hxyU.symm hix
            rw [h0, zero_mul, hfx_y, hgy_y]; ring
          · have hux_ij := tokenShiftOp_sq_diffVec_apply_compl_clean G hvw hij hxΔ hix hjx
            have huy_ij := tokenShiftOp_sq_diffVec_apply_compl_clean G hvw hij hyΔ hiy hjy
            dsimp only [g, ux, uy]
            rw [hux_ij, huy_ij]
            have h_i0 : (let _ := Classical.propDecidable;
                  if G.Adj x i.1 then diffAdj G hvw j else 0) *
                (let _ := Classical.propDecidable;
                  if G.Adj y i.1 then diffAdj G hvw j else 0) = 0 := by
              by_cases hxi : G.Adj x i.1
              · have hny : ¬ G.Adj y i.1 := fun hyi ↦ by
                  have hm : i.1 ∈ G.commonNeighbors x y := ⟨hxi, hyi⟩
                  rw [hcn] at hm; exact i.2 hm
                simp [hxi, hny]
              · simp [hxi]
            have h_j0 : (let _ := Classical.propDecidable;
                  if G.Adj x j.1 then diffAdj G hvw i else 0) *
                (let _ := Classical.propDecidable;
                  if G.Adj y j.1 then diffAdj G hvw i else 0) = 0 := by
              by_cases hxj : G.Adj x j.1
              · have hny : ¬ G.Adj y j.1 := fun hyj ↦ by
                  have hm : j.1 ∈ G.commonNeighbors x y := ⟨hxj, hyj⟩
                  rw [hcn] at hm; exact j.2 hm
                simp [hxj, hny]
              · simp [hxj]
            have hcross1 : (let _ := Classical.propDecidable;
                  if G.Adj x i.1 then diffAdj G hvw j else 0) *
                (let _ := Classical.propDecidable;
                  if G.Adj y j.1 then diffAdj G hvw i else 0) = fx i * gy j := by
              dsimp only [fx, gy]; split_ifs <;> ring
            have hcross2 : (let _ := Classical.propDecidable;
                  if G.Adj x j.1 then diffAdj G hvw i else 0) *
                (let _ := Classical.propDecidable;
                  if G.Adj y i.1 then diffAdj G hvw j else 0) = fx j * gy i := by
              dsimp only [fx, gy]; split_ifs <;> ring
            calc 2 * ((let _ := Classical.propDecidable;
                    if G.Adj x i.1 then diffAdj G hvw j else 0) +
                  (let _ := Classical.propDecidable;
                    if G.Adj x j.1 then diffAdj G hvw i else 0)) *
                (2 * ((let _ := Classical.propDecidable;
                    if G.Adj y i.1 then diffAdj G hvw j else 0) +
                  (let _ := Classical.propDecidable;
                    if G.Adj y j.1 then diffAdj G hvw i else 0)))
                = 4 * ((let _ := Classical.propDecidable;
                      if G.Adj x i.1 then diffAdj G hvw j else 0) *
                    (let _ := Classical.propDecidable;
                      if G.Adj y i.1 then diffAdj G hvw j else 0) +
                    (let _ := Classical.propDecidable;
                      if G.Adj x j.1 then diffAdj G hvw i else 0) *
                    (let _ := Classical.propDecidable;
                      if G.Adj y j.1 then diffAdj G hvw i else 0) +
                    (let _ := Classical.propDecidable;
                      if G.Adj x i.1 then diffAdj G hvw j else 0) *
                    (let _ := Classical.propDecidable;
                      if G.Adj y j.1 then diffAdj G hvw i else 0) +
                    (let _ := Classical.propDecidable;
                      if G.Adj x j.1 then diffAdj G hvw i else 0) *
                    (let _ := Classical.propDecidable;
                      if G.Adj y i.1 then diffAdj G hvw j else 0)) := by ring
              _ = 4 * (fx i * gy j + fx j * gy i) := by
                    rw [h_i0, h_j0, hcross1, hcross2]; ring
  have hsum_compl : 2 * ∑ P ∈ S_compl, g P = 8 * cCoeff G hvw xU * cCoeff G hvw yU := by
    let pairSet : ↥({v, w} : Set V)ᶜ × ↥({v, w} : Set V)ᶜ → Finset V :=
      fun p ↦ {p.1.1, p.2.1}
    let A : Finset (↥({v, w} : Set V)ᶜ × ↥({v, w} : Set V)ᶜ) :=
      Finset.univ.filter fun p ↦ ∃ P ∈ S_compl, P.1 = pairSet p
    let wfn : ↥({v, w} : Set V)ᶜ × ↥({v, w} : Set V)ᶜ → ℝ :=
      fun p ↦ 4 * (fx p.1 * gy p.2 + fx p.2 * gy p.1)
    have hA_outside : ∀ p ∉ A, wfn p = 0 := by
      intro ⟨i, j⟩ hpA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, A] at hpA
      by_cases hij : i = j
      · subst hij; dsimp only [wfn]; rw [hf_g_zero i]; ring
      · have hnot_compl : tokenPair (Subtype.coe_ne_coe.mpr hij) ∉ S_compl := by
          intro hm; exact hpA _ hm (val_tokenPair _)
        have hmem_base : tokenPair (Subtype.coe_ne_coe.mpr hij) ∈ S_base := by
          dsimp only [S_compl] at hnot_compl
          by_contra hnb; exact hnot_compl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩)
        have h_eq_xy : tokenPair (Subtype.coe_ne_coe.mpr hij) = tokenPair hxy := by
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, S_base, S_fst, S_snd] at hmem_base
          rcases hmem_base with h | h | ⟨k, hk⟩ | ⟨k, hk⟩
          · exact absurd h (tokenPair_compl_ne_self' hij hvw)
          · exact h
          · exact absurd hk.symm (tokenPair_compl_ne_fst' hij (y := k))
          · exact absurd hk.symm (tokenPair_compl_ne_snd' hij (y := k))
        rw [hxy_eq, tokenPair_eq_iff] at h_eq_xy
        rcases h_eq_xy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hix : i = xU := Subtype.ext h1
          have hjy : j = yU := Subtype.ext h2
          dsimp only [wfn]; rw [hix, hjy, hfx_x, hgy_x, hfx_y, hgy_y]; ring
        · have hiy : i = yU := Subtype.ext h1
          have hjx : j = xU := Subtype.ext h2
          dsimp only [wfn]; rw [hiy, hjx, hfx_x, hgy_x, hfx_y, hgy_y]; ring
    have hsum_all_wfn : ∑ p ∈ A, wfn p = 8 * cCoeff G hvw xU * cCoeff G hvw yU := by
      have hA_eq : ∑ p ∈ A, wfn p = ∑ p : ↥({v, w} : Set V)ᶜ × ↥({v, w} : Set V)ᶜ, wfn p :=
        Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpA ↦ hA_outside p hpA
      rw [hA_eq, Fintype.sum_prod_type]
      simp only [wfn]
      have h1 : (∑ i : ↥({v, w} : Set V)ᶜ, ∑ j : ↥({v, w} : Set V)ᶜ, 4 * (fx i * gy j)) =
          4 * cCoeff G hvw xU * cCoeff G hvw yU := by
        have hfx : ∑ i : ↥({v, w} : Set V)ᶜ, fx i = cCoeff G hvw xU := rfl
        have hgy : ∑ j : ↥({v, w} : Set V)ᶜ, gy j = cCoeff G hvw yU := rfl
        calc ∑ i, ∑ j, 4 * (fx i * gy j)
            = ∑ i, (4 * fx i) * ∑ j, gy j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i, 4 * fx i) * ∑ j, gy j := by rw [← Finset.sum_mul]
          _ = 4 * ((∑ i, fx i) * ∑ j, gy j) := by rw [← Finset.mul_sum, mul_assoc]
          _ = 4 * cCoeff G hvw xU * cCoeff G hvw yU := by rw [hfx, hgy]; ring
      have h2 : (∑ i : ↥({v, w} : Set V)ᶜ, ∑ j : ↥({v, w} : Set V)ᶜ, 4 * (fx j * gy i)) =
          4 * cCoeff G hvw xU * cCoeff G hvw yU := by
        rw [Finset.sum_comm]
        have hfx : ∑ j : ↥({v, w} : Set V)ᶜ, fx j = cCoeff G hvw xU := rfl
        have hgy : ∑ i : ↥({v, w} : Set V)ᶜ, gy i = cCoeff G hvw yU := rfl
        calc ∑ j, ∑ i, 4 * (fx j * gy i)
            = ∑ j, (4 * fx j) * ∑ i, gy i := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ j, 4 * fx j) * ∑ i, gy i := by rw [← Finset.sum_mul]
          _ = 4 * ((∑ j, fx j) * ∑ i, gy i) := by rw [← Finset.mul_sum, mul_assoc]
          _ = 4 * cCoeff G hvw xU * cCoeff G hvw yU := by rw [hfx, hgy]; ring
      have hsplit : ∑ i : ↥({v, w} : Set V)ᶜ,
          ((∑ j : ↥({v, w} : Set V)ᶜ, 4 * (fx i * gy j)) +
            ∑ j : ↥({v, w} : Set V)ᶜ, 4 * (fx j * gy i)) =
          (∑ i, ∑ j, 4 * (fx i * gy j)) + (∑ i, ∑ j, 4 * (fx j * gy i)) :=
        Finset.sum_add_distrib
      have hdist : ∀ i : ↥({v, w} : Set V)ᶜ,
          (∑ j : ↥({v, w} : Set V)ᶜ, (4 * (fx i * gy j) + 4 * (fx j * gy i))) =
            (∑ j : ↥({v, w} : Set V)ᶜ, 4 * (fx i * gy j)) +
              ∑ j : ↥({v, w} : Set V)ᶜ, 4 * (fx j * gy i) := fun _ ↦ Finset.sum_add_distrib
      simp_rw [mul_add, hdist, hsplit, h1, h2]; ring
    have hfib := Finset.sum_fiberwise_of_maps_to (s := A) (t := S_compl.image Subtype.val)
      (g := pairSet) (f := wfn) fun p hp ↦ by
        obtain ⟨P, hP, hPp⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_image.mpr ⟨P, hP, hPp⟩
    rw [← hsum_all_wfn, ← hfib]
    rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPnot : P ∉ S_base := by
      dsimp only [S_compl] at hP
      exact (Finset.mem_sdiff.mp hP).2
    have hP_part := tokenPair_partition' hvw P
    have h_not_vw : P ≠ tokenPair hvw := fun h ↦ hPnot (by rw [h]; exact Finset.mem_insert_self _ _)
    have h_not_fst : ¬ ∃ i : ↥({v, w} : Set V)ᶜ, P = tokenPair (ne_fst_of_mem_compl i) := by
      rintro ⟨i, rfl⟩
      exact hPnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    have h_not_snd : ¬ ∃ i : ↥({v, w} : Set V)ᶜ, P = tokenPair (ne_snd_of_mem_compl i) := by
      rintro ⟨i, rfl⟩
      exact hPnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
    rcases hP_part with h | h | h | ⟨i, j, hij, rfl⟩
    · exact absurd h h_not_vw
    · exact absurd h h_not_fst
    · exact absurd h h_not_snd
    · have h_eq_wfn := hcompl_term hij hP
      have hfil : ({p ∈ A | pairSet p = (tokenPair (Subtype.coe_ne_coe.mpr hij)).1} :
          Finset _) = {(i, j), (j, i)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.ext_iff, A, pairSet]
        constructor
        · rintro ⟨_, hab_eq⟩
          rw [val_tokenPair] at hab_eq
          have ha : a.1 ∈ ({i.1, j.1} : Finset V) := hab_eq ▸ by simp
          have hb : b.1 ∈ ({i.1, j.1} : Finset V) := hab_eq ▸ by simp
          have hne_ab : a.1 ≠ b.1 := by
            intro heq
            have hcard : ({a.1, b.1} : Finset V).card = 1 := by simp [heq]
            rw [hab_eq, Finset.card_pair (Subtype.coe_ne_coe.mpr hij)] at hcard
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact absurd (ha.trans hb.symm) hne_ab
          · exact Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩
          · exact Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩
          · exact absurd (ha.trans hb.symm) hne_ab
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · refine ⟨⟨_, hP, val_tokenPair _⟩, (val_tokenPair _).symm⟩
          · refine ⟨⟨_, hP, ?_⟩, ?_⟩ <;> rw [val_tokenPair, Finset.pair_comm]
      rw [hfil, Finset.sum_pair (by intro h; exact hij (Prod.ext_iff.mp h).1)]
      have hsym_wfn : wfn (j, i) = wfn (i, j) := by dsimp only [wfn]; ring
      have hwfn_ij : wfn (i, j) = g (tokenPair (Subtype.coe_ne_coe.mpr hij)) := h_eq_wfn.symm
      rw [hsym_wfn, hwfn_ij]; ring
  have hsum_compl_val : ∑ P ∈ S_compl, g P = 4 * cCoeff G hvw xU * cCoeff G hvw yU := by
    linarith
  have hg_vw : g (tokenPair hvw) = cCoeff G hvw xU * cCoeff G hvw yU := by
    dsimp only [g]; rw [hux_vw, huy_vw]; ring
  have hg_xy : g (tokenPair hxy) = cCoeff G hvw xU * cCoeff G hvw yU := by
    dsimp only [g]; rw [hux_xy, huy_xy]; ring
  rw [hsplit_op, hproj, hsum_univ, hg_vw, hg_xy, hsum_compl_val]
  rw [add_assoc (_ + _) (∑ P ∈ S_fst, g P) (∑ P ∈ S_snd, g P), hsum_star]
  ring

/-- Sharp lower bound from `\label{lem:corrected-moment}`:
`2 ‖Δ‖² ≤ ⟨d_x, (T^4 - 3 T^2 Π T^2) d_y⟩`. -/
theorem two_mul_sum_diffAdj_sq_le_corrected_moment (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] {v w x y : V}
    [Fintype ↥({v, w} : Set V)ᶜ]
    (hvw : v ≠ w) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hwx : G.Adj w x) (hvy : G.Adj v y) (hwy : G.Adj w y)
    (hnadj : ¬ G.Adj x y) (hcn : G.commonNeighbors x y = {v, w}) :
    2 * ∑ i : ↥({v, w} : Set V)ᶜ, (diffAdj G hvw i) ^ 2 ≤
      diffVec hvw ⟨x, mem_complPair_of_adj hvx hwx⟩ ⬝ᵥ
        correctedMomentOp G hvw hxy (diffVec hvw ⟨y, mem_complPair_of_adj hvy hwy⟩) := by
  classical
  rw [corrected_moment_eq G hvw hxy hvx hwx hvy hwy hnadj hcn]
  have hB4 : 0 ≤ (deletedShiftMat G hvw ^ 4)
      ⟨x, mem_complPair_of_adj hvx hwx⟩ ⟨y, mem_complPair_of_adj hvy hwy⟩ :=
    deletedShiftMat_pow_nonneg G hvw 4 _ _
  linarith

/-- Nonnegativity of the corrected fourth moment. -/
theorem corrected_moment_nonneg (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] {v w x y : V}
    (hvw : v ≠ w) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hwx : G.Adj w x) (hvy : G.Adj v y) (hwy : G.Adj w y)
    (hnadj : ¬ G.Adj x y) (hcn : G.commonNeighbors x y = {v, w}) :
    0 ≤ diffVec hvw ⟨x, mem_complPair_of_adj hvx hwx⟩ ⬝ᵥ
      correctedMomentOp G hvw hxy (diffVec hvw ⟨y, mem_complPair_of_adj hvy hwy⟩) := by
  classical
  let _ : Fintype ↥({v, w} : Set V)ᶜ := Fintype.ofFinite _
  have hle := two_mul_sum_diffAdj_sq_le_corrected_moment G hvw hxy hvx hwx hvy hwy hnadj hcn
  have hsq : 0 ≤ 2 * ∑ i : ↥({v, w} : Set V)ᶜ, (diffAdj G hvw i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  exact hsq.trans hle

/-- Equality case of `\label{lem:corrected-moment}`: vanishing of the corrected fourth moment forces
`v, w` to be twins. -/
theorem isTwins_of_corrected_moment_eq_zero (G : SimpleGraph V) [Finite V]
    [Fintype {s : Finset V // s.card = 2}] {v w x y : V}
    (hvw : v ≠ w) (hxy : x ≠ y)
    (hvx : G.Adj v x) (hwx : G.Adj w x) (hvy : G.Adj v y) (hwy : G.Adj w y)
    (hnadj : ¬ G.Adj x y) (hcn : G.commonNeighbors x y = {v, w})
    (hzero : diffVec hvw ⟨x, mem_complPair_of_adj hvx hwx⟩ ⬝ᵥ
      correctedMomentOp G hvw hxy (diffVec hvw ⟨y, mem_complPair_of_adj hvy hwy⟩) = 0) :
    G.IsTwin v w := by
  classical
  let _ : Fintype ↥({v, w} : Set V)ᶜ := Fintype.ofFinite _
  have hle := two_mul_sum_diffAdj_sq_le_corrected_moment G hvw hxy hvx hwx hvy hwy hnadj hcn
  rw [hzero] at hle
  have hsq_nonneg : 0 ≤ ∑ i : ↥({v, w} : Set V)ᶜ, (diffAdj G hvw i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hsum_zero : ∑ i : ↥({v, w} : Set V)ᶜ, (diffAdj G hvw i) ^ 2 = 0 := by linarith
  rw [isTwins_iff_forall_diffAdj_eq_zero hvw]
  intro i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
    hsum_zero i (Finset.mem_univ i))

end CorrectedMoment

end Papers.arxiv_2610_14135
