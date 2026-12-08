module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othman Q. Malhas, Bacim Alali, "Quantum
   uncertainty in a macroscopic domain", arXiv:2608.09262 (v1),
   https://arxiv.org/abs/2608.09262v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra
public import Papers.arxiv_2608_09262.Prerequisites.Logic.NonClassical.PartialBooleanAlgebra.Subspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_09262.V140Config
public import Papers.arxiv_2608_09262.V140Algebra
public import Papers.arxiv_2608_09262.V140PeresRays
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Projection Matrix Realization and PBA Embedding of `V₁₄₀` in `ℝ⁴`

This module constructs the canonical subspace realization
`peresMap : V140 → Submodule ℝ (EuclideanSpace ℝ (Fin 4))` and proves that it preserves and
reflects equality, order, orthocomplementation, compatibility, and Boolean components (`rem:peres`,
`app:v140-certificate` item 9 of `arXiv:2608.09262v1`):

1. **Exact integer projection matrices `projMat4`**: closed-form formula for
   `4 • (peresSpan w).starProjection` on the standard basis, implying
   `peresSpan u = peresSpan v ↔ Cong u v` for all 253 words (verified across the 18 congruent
   two-letter pairs and remaining pairs).
2. **`peresMap` homomorphism properties**: `peresMap` is injective, preserves `⊥`, `⊤`, `ᶜ`, and
   side-block joins/meets, and satisfies exact compatibility equivalence
   (`peresMap_compatible_iff`), order equivalence (`peresMap_le_iff`), and component
   correspondence (`peresMap_image_mem_components_iff`).
-/

public section

namespace Papers.arxiv_2608_09262

open PartialBooleanAlgebra
open scoped InnerProductSpace _root_.Papers.arxiv_2608_09262

section ProjectionAndPeresMap

private def lettersList : List Letter :=
  [.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L,
   .M, .N, .O, .P, .Q, .R, .U, .V, .W, .X, .Y, .Z]

private def sidesList : List Side :=
  [.L1, .L2, .L3, .R1, .R2, .R3, .m11t, .m11b, .m12t, .m12b, .m13t, .m13b,
   .m21t, .m21b, .m22t, .m22b, .m23t, .m23b, .m31t, .m31b, .m32t, .m32b, .m33t, .m33b]

private theorem mem_lettersList (a : Letter) : a ∈ lettersList := by cases a <;> decide
private theorem mem_sidesList (x : Side) : x ∈ sidesList := by cases x <;> decide

private def letterToNat : Letter → ℕ
  | .A => 0  | .B => 1  | .C => 2  | .D => 3  | .E => 4  | .F => 5  | .G => 6  | .H => 7
  | .I => 8  | .J => 9  | .K => 10 | .L => 11 | .M => 12 | .N => 13 | .O => 14 | .P => 15
  | .Q => 16 | .R => 17 | .U => 18 | .V => 19 | .W => 20 | .X => 21 | .Y => 22 | .Z => 23

private def natToLetter (i : Fin 24) : Letter := lettersList[i.1]'(by revert i; decide)

private def letterEquiv24 : Letter ≃ Fin 24 where
  toFun a := ⟨letterToNat a, by cases a <;> decide⟩
  invFun := natToLetter
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem letterToNat_injective : Function.Injective letterToNat := fun _ _ h ↦
  letterEquiv24.injective (Fin.ext h)

private def sideToNat : Side → ℕ
  | .L1 => 0    | .L2 => 1    | .L3 => 2    | .R1 => 3    | .R2 => 4    | .R3 => 5
  | .m11t => 6  | .m11b => 7  | .m12t => 8  | .m12b => 9  | .m13t => 10 | .m13b => 11
  | .m21t => 12 | .m21b => 13 | .m22t => 14 | .m22b => 15 | .m23t => 16 | .m23b => 17
  | .m31t => 18 | .m31b => 19 | .m32t => 20 | .m32b => 21 | .m33t => 22 | .m33b => 23

private def natToSide (i : Fin 24) : Side := sidesList[i.1]'(by revert i; decide)

private def sideEquiv24 : Side ≃ Fin 24 where
  toFun x := ⟨sideToNat x, by cases x <;> decide⟩
  invFun := natToSide
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem sideToNat_injective : Function.Injective sideToNat := fun _ _ h ↦
  sideEquiv24.injective (Fin.ext h)

private def sideLetters : Side → List Letter
  | .L1   => [.A, .B, .C, .U] | .L2   => [.D, .E, .F, .V] | .L3   => [.G, .H, .I, .W]
  | .R1   => [.J, .K, .L, .X] | .R2   => [.M, .N, .O, .Y] | .R3   => [.P, .Q, .R, .Z]
  | .m11t => [.A, .J, .K, .B] | .m11b => [.C, .L, .X, .U]
  | .m12t => [.A, .M, .N, .C] | .m12b => [.B, .O, .Y, .U]
  | .m13t => [.B, .P, .Q, .C] | .m13b => [.A, .R, .Z, .U]
  | .m21t => [.D, .J, .L, .E] | .m21b => [.F, .K, .X, .V]
  | .m22t => [.D, .M, .O, .F] | .m22b => [.E, .N, .Y, .V]
  | .m23t => [.E, .P, .R, .F] | .m23b => [.D, .Q, .Z, .V]
  | .m31t => [.G, .K, .L, .H] | .m31b => [.I, .J, .X, .W]
  | .m32t => [.G, .N, .O, .I] | .m32b => [.H, .M, .Y, .W]
  | .m33t => [.H, .Q, .R, .I] | .m33b => [.G, .P, .Z, .W]

private theorem mem_sideLetters_iff (x : Side) (a : Letter) :
    a ∈ sideLetters x ↔ a ∈ sideSet x := by
  have h : (sidesList.all fun s ↦ lettersList.all fun l ↦
      decide (l ∈ sideLetters s ↔ l ∈ sideSet s)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h x (mem_sidesList x)) a (mem_lettersList a))

private lemma linearIndependent_of_pairwise_inner_eq_zero {ι : Type*}
    {v : ι → EuclideanSpace ℝ (Fin 4)} (hne : ∀ i, v i ≠ 0)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) : LinearIndependent ℝ v := by
  rw [linearIndependent_iff']
  intro s g hsum i his
  have h0 : ⟪∑ j ∈ s, g j • v j, v i⟫_ℝ = 0 := by rw [hsum, inner_zero_left]
  rw [sum_inner, Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [inner_smul_left, conj_trivial, horth j i hj, mul_zero])
    (fun hni ↦ absurd his hni), inner_smul_left, conj_trivial] at h0
  exact (mul_eq_zero.mp h0).resolve_right (inner_self_ne_zero.mpr (hne i))

/-- Subspace of `ℝ⁴` spanned by the Peres vectors of a word `w : Word`. -/
noncomputable def peresSpan (w : Word) : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Submodule.span ℝ (peresVec '' (w.1 : Set Letter))

/-- Definitional expansion of `peresSpan`. -/
theorem peresSpan_def (w : Word) :
    peresSpan w = Submodule.span ℝ (peresVec '' (w.1 : Set Letter)) := by rfl

/-- Exact integer `4 × 4` matrix of `4 • (peresSpan w).starProjection` in the standard basis. -/
def projMat4 (w : Word) (i j : Fin 4) : ℤ :=
  ∑ a ∈ w.1, peresWeight4 a * peresCoord a i * peresCoord a j

private theorem peresSpan_starProjection_single_apply (w : Word) (j : Fin 4) :
    (peresSpan w).starProjection (EuclideanSpace.single j (1 : ℝ)) =
      ∑ a ∈ w.1, (((peresWeight4 a * peresCoord a j : ℤ) : ℝ) / 4) • peresVec a := by
  let e := EuclideanSpace.single j (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin 4) :=
    ∑ a ∈ w.1, (((peresWeight4 a * peresCoord a j : ℤ) : ℝ) / 4) • peresVec a
  have hv_mem : v ∈ peresSpan w :=
    Submodule.sum_mem _ fun a ha ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem peresVec ha))
  obtain ⟨x, hwx⟩ := w.2
  have horth : e - v ∈ (peresSpan w)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨b, hb, rfl⟩
      rw [inner_sub_right]
      have he_in : ⟪peresVec b, e⟫_ℝ = (peresCoord b j : ℝ) := by
        simp [e, EuclideanSpace.inner_single_right]
      have hv_in : ⟪peresVec b, v⟫_ℝ = (peresCoord b j : ℝ) := by
        rw [inner_sum]
        have hterm : ∀ a ∈ w.1,
            ⟪peresVec b, (((peresWeight4 a * peresCoord a j : ℤ) : ℝ) / 4) • peresVec a⟫_ℝ =
              if a = b then (peresCoord b j : ℝ) else 0 := fun a ha ↦ by
          rw [inner_smul_right, inner_peresVec]
          by_cases hab : a = b
          · subst hab
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            have hw : (peresWeight4 a : ℝ) * (peresDotInt a a : ℝ) = 4 := by
              exact_mod_cast peresWeight4_mul_dotInt a
            push_cast
            calc
              (peresWeight4 a : ℝ) * (peresCoord a j : ℝ) / 4 * (peresDotInt a a : ℝ)
                  = ((peresWeight4 a : ℝ) * (peresDotInt a a : ℝ)) / 4 * (peresCoord a j : ℝ) := by
                      ring
              _ = 4 / 4 * (peresCoord a j : ℝ) := by rw [hw]
              _ = (peresCoord a j : ℝ) := by ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
            have h0 : peresDotInt b a = 0 :=
              (peresDotInt_eq_zero_iff b a).mpr ⟨Ne.symm hab, x, hwx hb, hwx ha⟩
            rw [h0, Int.cast_zero, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_coe.mp hb) h]
      rw [he_in, hv_in, sub_self]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [inner_smul_left, conj_trivial, ih, mul_zero]
  exact Submodule.eq_starProjection_of_mem_orthogonal' hv_mem horth (by abel : e = v + (e - v))

/-- Exact coordinate formula: `4 • (peresSpan w).starProjection` on the standard basis vector
`EuclideanSpace.single j 1` has `i`-th coordinate `(projMat4 w i j : ℝ)`. -/
theorem peresSpan_starProjection_single (w : Word) (i j : Fin 4) :
    4 * ((peresSpan w).starProjection (EuclideanSpace.single j (1 : ℝ)) i) =
      (projMat4 w i j : ℝ) := by
  rw [peresSpan_starProjection_single_apply, projMat4]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, peresVec_apply, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private theorem peresSpan_eq_iff_projMat4 (u v : Word) :
    peresSpan u = peresSpan v ↔ projMat4 u = projMat4 v := by
  constructor
  · intro huv
    funext i j
    have h := congrArg (fun K : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) ↦
      4 * (K.starProjection (EuclideanSpace.single j (1 : ℝ)) i)) huv
    rw [peresSpan_starProjection_single, peresSpan_starProjection_single] at h
    exact_mod_cast h
  · intro hmat
    have hproj : (peresSpan u).starProjection = (peresSpan v).starProjection := by
      ext x i
      have hx : x = ∑ j : Fin 4, x j • EuclideanSpace.single j (1 : ℝ) := by
        ext k
        change x.ofLp k = (∑ j : Fin 4, x j • EuclideanSpace.single j (1 : ℝ)).ofLp k
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      simp only [map_sum, map_smul]
      change (∑ j : Fin 4,
          x j • (peresSpan u).starProjection (EuclideanSpace.single j (1 : ℝ))).ofLp i =
        (∑ j : Fin 4,
          x j • (peresSpan v).starProjection (EuclideanSpace.single j (1 : ℝ))).ofLp i
      rw [WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have hij : (peresSpan u).starProjection (EuclideanSpace.single j (1 : ℝ)) i =
          (peresSpan v).starProjection (EuclideanSpace.single j (1 : ℝ)) i := by
        have h1 := peresSpan_starProjection_single u i j
        have h2 := peresSpan_starProjection_single v i j
        rw [hmat] at h1
        linarith
      rw [hij]
    ext x
    rw [← Submodule.starProjection_eq_self_iff, ← Submodule.starProjection_eq_self_iff, hproj]

/-- Spanning all four Peres vectors of any side `x` yields the whole space `ℝ⁴`. -/
theorem peresSpan_fullWord (x : Side) : peresSpan (fullWord x) = ⊤ := by
  have hli : LinearIndependent ℝ (fun a : sideSet x ↦ peresVec a.1) := by
    refine linearIndependent_of_pairwise_inner_eq_zero
      (fun a ↦ peresVec_ne_zero a.1) fun a b hab ↦ ?_
    rw [inner_peresVec, (peresDotInt_eq_zero_iff a.1 b.1).mpr
      ⟨fun h ↦ hab (Subtype.ext h), x, a.2, b.2⟩, Int.cast_zero]
  have hr : peresVec '' (sideSet x : Set Letter) =
      Set.range (fun a : sideSet x ↦ peresVec a.1) := by
    ext v; simp [Set.mem_image, Set.mem_range]
  have hfin : Module.finrank ℝ (peresSpan (fullWord x)) = 4 := by
    rw [peresSpan_def, fullWord_val, hr, finrank_span_eq_card hli, Fintype.card_coe, side_card x]
  exact Submodule.eq_top_of_finrank_eq (by rw [hfin, finrank_euclideanSpace_fin])

/-- Orthogonal complement of `peresSpan w` agrees with `peresSpan` of the side complement. -/
theorem peresSpan_sideCompl {x : Side} {w : Word} (hw : w.1 ⊆ sideSet x) :
    peresSpan ⟨sideCompl x w.1, x, Finset.sdiff_subset⟩ = (peresSpan w)ᗮ := by
  have hle : peresSpan ⟨sideCompl x w.1, x, Finset.sdiff_subset⟩ ≤ (peresSpan w)ᗮ := by
    rw [peresSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    change peresVec a ∈ (peresSpan w)ᗮ
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨b, hb, rfl⟩
      have hne : b ≠ a := fun h ↦ (Finset.mem_sdiff.mp ha).2 (h ▸ hb)
      rw [inner_peresVec, (peresDotInt_eq_zero_iff b a).mpr
        ⟨hne, x, hw hb, (Finset.mem_sdiff.mp ha).1⟩, Int.cast_zero]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [inner_smul_left, conj_trivial, ih, mul_zero]
  have hsup : peresSpan w ⊔ peresSpan ⟨sideCompl x w.1, x, Finset.sdiff_subset⟩ = ⊤ := by
    have hunion : (w.1 ∪ sideCompl x w.1 : Finset Letter) = sideSet x := by
      rw [sideCompl_def, Finset.union_sdiff_of_subset hw]
    rw [peresSpan_def, peresSpan_def, ← Submodule.span_union, ← Set.image_union,
      ← Finset.coe_union]
    change Submodule.span ℝ
      (peresVec '' ((w.1 ∪ sideCompl x w.1 : Finset Letter) : Set Letter)) = ⊤
    rw [hunion]
    exact peresSpan_fullWord x
  refine le_antisymm hle fun z hz ↦ ?_
  have hz' : z ∈ peresSpan w ⊔ peresSpan ⟨sideCompl x w.1, x, Finset.sdiff_subset⟩ :=
    hsup ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hz' with ⟨u, hu, v, hv, huv⟩
  have hu_orth : u ∈ (peresSpan w)ᗮ := by
    have : u = z - v := eq_sub_of_add_eq huv
    rw [this]; exact (peresSpan w)ᗮ.sub_mem hz (hle hv)
  have hu0 : u = 0 := by
    have hbot : u ∈ peresSpan w ⊓ (peresSpan w)ᗮ := ⟨hu, hu_orth⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
  rw [← huv, hu0, zero_add]; exact hv

private theorem peresSpan_eq_of_cong {u v : Word} (h : Cong u v) : peresSpan u = peresSpan v := by
  rcases h with ⟨x, y, hx, hy, hxy⟩
  have horth : (peresSpan u)ᗮ = (peresSpan v)ᗮ := by
    rw [← peresSpan_sideCompl hx, ← peresSpan_sideCompl hy]
    congr 1; exact Subtype.ext hxy
  rw [← (peresSpan u).orthogonal_orthogonal, ← (peresSpan v).orthogonal_orthogonal, horth]

private theorem peresSpan_finrank (w : Word) : Module.finrank ℝ (peresSpan w) = w.1.card := by
  obtain ⟨x, hwx⟩ := w.2
  have hli : LinearIndependent ℝ (fun a : w.1 ↦ peresVec a.1) := by
    refine linearIndependent_of_pairwise_inner_eq_zero
      (fun a ↦ peresVec_ne_zero a.1) fun a b hab ↦ ?_
    rw [inner_peresVec, (peresDotInt_eq_zero_iff a.1 b.1).mpr
      ⟨fun h ↦ hab (Subtype.ext h), x, hwx a.2, hwx b.2⟩, Int.cast_zero]
  have hr : peresVec '' (w.1 : Set Letter) = Set.range (fun a : w.1 ↦ peresVec a.1) := by
    ext v; simp [Set.mem_image, Set.mem_range]
  rw [peresSpan_def, hr, finrank_span_eq_card hli, Fintype.card_coe]

private structure Mat4 where
  m00 : ℤ
  m01 : ℤ
  m02 : ℤ
  m03 : ℤ
  m10 : ℤ
  m11 : ℤ
  m12 : ℤ
  m13 : ℤ
  m20 : ℤ
  m21 : ℤ
  m22 : ℤ
  m23 : ℤ
  m30 : ℤ
  m31 : ℤ
  m32 : ℤ
  m33 : ℤ
  deriving DecidableEq

private def mat4OfPair (a b : Letter) : Mat4 :=
  let wa := peresWeight4 a; let wb := peresWeight4 b
  let a0 := peresCoord a 0; let a1 := peresCoord a 1
  let a2 := peresCoord a 2; let a3 := peresCoord a 3
  let b0 := peresCoord b 0; let b1 := peresCoord b 1
  let b2 := peresCoord b 2; let b3 := peresCoord b 3
  let e (x1 x2 y1 y2 : ℤ) := wa * x1 * x2 + wb * y1 * y2
  { m00 := e a0 a0 b0 b0, m01 := e a0 a1 b0 b1, m02 := e a0 a2 b0 b2, m03 := e a0 a3 b0 b3
    m10 := e a1 a0 b1 b0, m11 := e a1 a1 b1 b1, m12 := e a1 a2 b1 b2, m13 := e a1 a3 b1 b3
    m20 := e a2 a0 b2 b0, m21 := e a2 a1 b2 b1, m22 := e a2 a2 b2 b2, m23 := e a2 a3 b2 b3
    m30 := e a3 a0 b3 b0, m31 := e a3 a1 b3 b1, m32 := e a3 a2 b3 b2, m33 := e a3 a3 b3 b3 }

private def mat4Get (M : Mat4) : Fin 4 → Fin 4 → ℤ
  | 0, 0 => M.m00 | 0, 1 => M.m01 | 0, 2 => M.m02 | 0, 3 => M.m03
  | 1, 0 => M.m10 | 1, 1 => M.m11 | 1, 2 => M.m12 | 1, 3 => M.m13
  | 2, 0 => M.m20 | 2, 1 => M.m21 | 2, 2 => M.m22 | 2, 3 => M.m23
  | 3, 0 => M.m30 | 3, 1 => M.m31 | 3, 2 => M.m32 | 3, 3 => M.m33

private theorem mat4Get_mat4OfPair {w : Word} {a b : Letter} (hab : a ≠ b) (hw : w.1 = {a, b})
    (i j : Fin 4) : mat4Get (mat4OfPair a b) i j = projMat4 w i j := by
  rw [projMat4, hw, Finset.sum_pair hab]
  fin_cases i <;> fin_cases j <;> simp [mat4Get, mat4OfPair]

private theorem mat4_ext {M N : Mat4} (h : ∀ i j : Fin 4, mat4Get M i j = mat4Get N i j) :
    M = N := by
  cases M; cases N
  congr
  · exact h 0 0
  · exact h 0 1
  · exact h 0 2
  · exact h 0 3
  · exact h 1 0
  · exact h 1 1
  · exact h 1 2
  · exact h 1 3
  · exact h 2 0
  · exact h 2 1
  · exact h 2 2
  · exact h 2 3
  · exact h 3 0
  · exact h 3 1
  · exact h 3 2
  · exact h 3 3

private def pair18Sorted : List ((Letter × Letter) × (Letter × Letter)) :=
  [((.A, .B), (.L, .X)), ((.A, .C), (.O, .Y)), ((.A, .U), (.P, .Q)), ((.B, .C), (.R, .Z)),
   ((.B, .U), (.M, .N)), ((.C, .U), (.J, .K)), ((.D, .E), (.K, .X)), ((.D, .F), (.N, .Y)),
   ((.D, .V), (.P, .R)), ((.E, .F), (.Q, .Z)), ((.E, .V), (.M, .O)), ((.F, .V), (.J, .L)),
   ((.G, .H), (.J, .X)), ((.G, .I), (.M, .Y)), ((.G, .W), (.Q, .R)), ((.H, .I), (.P, .Z)),
   ((.H, .W), (.N, .O)), ((.I, .W), (.K, .L))]

private def pair18Sym : List ((Letter × Letter) × (Letter × Letter)) :=
  pair18Sorted ++ pair18Sorted.map Prod.swap

private theorem check_pair18Sorted_mem :
    (pair18Sorted.all fun pq ↦
      decide (({pq.1.1, pq.1.2}, {pq.2.1, pq.2.2}) ∈ pairs18)) = true := by
  decide

private theorem check_pair18Sorted_ne :
    (pair18Sorted.all fun pq ↦ decide (pq.1.1 ≠ pq.1.2 ∧ pq.2.1 ≠ pq.2.2)) = true := by
  decide

private def orthPairs : List (Letter × Letter) :=
  lettersList.flatMap fun a ↦
    (lettersList.filter fun b ↦
      decide (letterToNat a < letterToNat b ∧ peresDotInt a b = 0)).map (a, ·)

private def canonOrthPairs : List (Letter × Letter) :=
  orthPairs.filter fun p ↦ !(pair18Sorted.any fun pq ↦ pq.2 == p)

private def pairSideMask (p : Letter × Letter) : ℕ :=
  let partner := match pair18Sym.find? (fun pq ↦ pq.1 == p) with
    | some pq => some pq.2
    | none => none
  sidesList.foldl (fun acc x ↦
    let ok1 := decide (p.1 ∈ sideLetters x ∧ p.2 ∈ sideLetters x)
    let ok2 := match partner with
      | some q => decide (q.1 ∈ sideLetters x ∧ q.2 ∈ sideLetters x)
      | none => false
    if ok1 || ok2 then acc ||| (1 <<< sideToNat x) else acc) 0

private def mat4ProdSymCheck (A B : Mat4) : Bool :=
  let c01 := A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21 + A.m03 * B.m31
  let c10 := A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20 + A.m13 * B.m30
  if c01 != c10 then false else
  let c02 := A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22 + A.m03 * B.m32
  let c20 := A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20 + A.m23 * B.m30
  if c02 != c20 then false else
  let c03 := A.m00 * B.m03 + A.m01 * B.m13 + A.m02 * B.m23 + A.m03 * B.m33
  let c30 := A.m30 * B.m00 + A.m31 * B.m10 + A.m32 * B.m20 + A.m33 * B.m30
  if c03 != c30 then false else
  let c12 := A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22 + A.m13 * B.m32
  let c21 := A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21 + A.m23 * B.m31
  if c12 != c21 then false else
  let c13 := A.m10 * B.m03 + A.m11 * B.m13 + A.m12 * B.m23 + A.m13 * B.m33
  let c31 := A.m30 * B.m01 + A.m31 * B.m11 + A.m32 * B.m21 + A.m33 * B.m31
  if c13 != c31 then false else
  let c23 := A.m20 * B.m03 + A.m21 * B.m13 + A.m22 * B.m23 + A.m23 * B.m33
  let c32 := A.m30 * B.m02 + A.m31 * B.m12 + A.m32 * B.m22 + A.m33 * B.m32
  c23 == c32

private def orthPairData : List ((Letter × Letter) × Mat4) :=
  orthPairs.map fun p ↦ (p, mat4OfPair p.1 p.2)

private def canonPairData : List ((Letter × Letter) × ℕ × Mat4) :=
  canonOrthPairs.map fun p ↦ (p, pairSideMask p, mat4OfPair p.1 p.2)

private theorem check_two_inj :
    (orthPairData.all fun e1 ↦ orthPairData.all fun e2 ↦
      !(e1.2 == e2.2) || (e1.1 == e2.1) ||
        decide ((e1.1, e2.1) ∈ pair18Sym)) = true := by decide

private theorem check_two_compat :
    (canonPairData.all fun e1 ↦ canonPairData.all fun e2 ↦
      ((e1.2.1 &&& e2.2.1) != 0) || !(mat4ProdSymCheck e1.2.2 e2.2.2)) = true := by decide

private theorem check_canon_cover :
    (orthPairs.all fun p ↦
      decide (p ∈ canonOrthPairs) ||
        pair18Sorted.any fun pq ↦ pq.2 == p && decide (pq.1 ∈ canonOrthPairs)) = true := by
  decide

private theorem mem_orthPairs_of_word {w : Word} (hcard : w.1.card = 2) :
    ∃ p ∈ orthPairs, w.1 = {p.1, p.2} ∧ p.1 ≠ p.2 := by
  obtain ⟨a, b, hab, hw⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨x, hwx⟩ := w.2
  have hax : a ∈ sideSet x := hwx (hw ▸ Finset.mem_insert_self a {b})
  have hbx : b ∈ sideSet x := hwx (hw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hidx_ne : letterToNat a ≠ letterToNat b := fun h ↦
    hab (letterToNat_injective h)
  rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
  · refine ⟨(a, b), ?_, hw, hab⟩
    exact List.mem_flatMap.mpr ⟨a, mem_lettersList a, List.mem_map.mpr ⟨b,
      List.mem_filter.mpr ⟨mem_lettersList b, decide_eq_true
        ⟨hlt, (peresDotInt_eq_zero_iff a b).mpr ⟨hab, x, hax, hbx⟩⟩⟩, rfl⟩⟩
  · refine ⟨(b, a), ?_, by rw [hw, Finset.pair_comm], hab.symm⟩
    exact List.mem_flatMap.mpr ⟨b, mem_lettersList b, List.mem_map.mpr ⟨a,
      List.mem_filter.mpr ⟨mem_lettersList a, decide_eq_true
        ⟨hgt, (peresDotInt_eq_zero_iff b a).mpr ⟨hab.symm, x, hbx, hax⟩⟩⟩, rfl⟩⟩

/-- Two words span the same subspace of `ℝ⁴` under `peresSpan` iff they are congruent (`Cong`). -/
theorem peresSpan_eq_iff (u v : Word) : peresSpan u = peresSpan v ↔ Cong u v := by
  refine ⟨fun heq ↦ ?_, peresSpan_eq_of_cong⟩
  have hcard : u.1.card = v.1.card := by
    rw [← peresSpan_finrank u, ← peresSpan_finrank v, heq]
  obtain ⟨x, hux⟩ := u.2
  obtain ⟨y, hvy⟩ := v.2
  have hu4 : u.1.card ≤ 4 := (Finset.card_le_card hux).trans_eq (side_card x)
  rcases (by omega : u.1.card = 0 ∨ u.1.card = 1 ∨ u.1.card = 2 ∨ u.1.card = 3 ∨ u.1.card = 4)
    with h0 | h1 | h2 | h3 | h4
  · have hu0 : u.1 = ∅ := Finset.card_eq_zero.mp h0
    have hv0 : v.1 = ∅ := Finset.card_eq_zero.mp (hcard.symm.trans h0)
    have : u = v := Subtype.ext (hu0.trans hv0.symm)
    subst this; exact congEquivalence.refl u
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (hcard.symm.trans h1)
    have hray : peresRay a = peresRay b := by
      simpa [peresSpan_def, peresRay_def, ha, hb, Set.image_singleton] using heq
    exact (cong_singleton_iff u v ha hb).mpr (peresRay_injective hray)
  · obtain ⟨p, hp, hpu, hpne⟩ := mem_orthPairs_of_word h2
    obtain ⟨q, hq, hqv, hqne⟩ := mem_orthPairs_of_word (hcard.symm.trans h2)
    have hmat : mat4OfPair p.1 p.2 = mat4OfPair q.1 q.2 :=
      mat4_ext fun i j ↦ by
        rw [mat4Get_mat4OfPair hpne hpu, mat4Get_mat4OfPair hqne hqv,
          (peresSpan_eq_iff_projMat4 u v).mp heq]
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp check_two_inj
      (p, mat4OfPair p.1 p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩))
      (q, mat4OfPair q.1 q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    simp only [hmat, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hchk
    rw [cong_two_letter_iff u v h2 (hcard.symm.trans h2)]
    rcases hchk with hpq | hsym
    · left; rw [hpu, hqv, hpq]
    · right
      rcases List.mem_append.mp hsym with hmem | hmem
      · left
        have := of_decide_eq_true (List.all_eq_true.mp check_pair18Sorted_mem (p, q) hmem)
        simpa [hpu, hqv] using this
      · right
        rcases List.mem_map.mp hmem with ⟨⟨r1, r2⟩, hrmem, hreq⟩
        have hr2 : r2 = p := congrArg Prod.fst hreq
        have hr1 : r1 = q := congrArg Prod.snd hreq
        have hrmem' : (q, p) ∈ pair18Sorted := by rw [← hr1, ← hr2]; exact hrmem
        have := of_decide_eq_true (List.all_eq_true.mp check_pair18Sorted_mem (q, p) hrmem')
        simpa [hpu, hqv] using this
  · have hdu : (sideSet x \ u.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hux, side_card x, h3]
    have hdv : (sideSet y \ v.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset hvy, side_card y, ← hcard, h3]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdu
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hdv
    have horth : (peresSpan u)ᗮ = (peresSpan v)ᗮ := congrArg Submodule.orthogonal heq
    rw [← peresSpan_sideCompl hux, ← peresSpan_sideCompl hvy] at horth
    have hray : peresRay a = peresRay b := by
      simpa [peresSpan_def, peresRay_def, sideCompl_def, ha, hb, Set.image_singleton] using horth
    obtain rfl : a = b := peresRay_injective hray
    exact ⟨x, y, hux, hvy, by rw [sideCompl_def, sideCompl_def, ha, hb]⟩
  · have hux_eq : u.1 = sideSet x :=
      Finset.eq_of_subset_of_card_le hux (by rw [side_card x, h4])
    have hvy_eq : v.1 = sideSet y :=
      Finset.eq_of_subset_of_card_le hvy (by rw [side_card y, ← hcard, h4])
    exact ⟨x, y, hux, hvy, by simp [hux_eq, hvy_eq]⟩

/-- The canonical Hilbert-space realization
`peresMap : V140 → Submodule ℝ (EuclideanSpace ℝ (Fin 4))` mapping each congruence class `⟦w⟧`
to the span of its Peres vectors. -/
noncomputable def peresMap : V140 → Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Quotient.lift peresSpan fun _ _ h ↦ peresSpan_eq_of_cong h

/-- Evaluation of `peresMap` on a quotient class `⟦w⟧`. -/
@[simp, grind =]
theorem peresMap_mk (w : Word) : peresMap ⟦w⟧ = peresSpan w := by rfl

/-- `peresMap` is injective: the 140 vertices of `V140` map to 140 distinct subspaces of `ℝ⁴`. -/
theorem peresMap_injective : Function.Injective peresMap := by
  intro u v huv
  induction u using Quotient.ind with | _ wu =>
  induction v using Quotient.ind with | _ wv =>
  exact Quotient.sound ((peresSpan_eq_iff wu wv).mp huv)

/-- `peresMap` maps the singleton atom `v140Atom a` to `peresRay a`. -/
@[simp, grind =]
theorem peresMap_v140Atom (a : Letter) : peresMap (v140Atom a) = peresRay a := by
  rw [v140Atom_def, peresMap_mk, peresSpan_def, singletonWord_val, Finset.coe_singleton,
    Set.image_singleton, peresRay_def]

/-- `peresMap` maps `⊥` to `⊥`. -/
@[grind =]
theorem peresMap_bot : peresMap (⊥ : V140) = ⊥ := by
  rw [v140PBA_bot, ← v140Bot_eq .L1, peresMap_mk, peresSpan_def]
  simp

/-- `peresMap` maps `⊤` to `⊤`. -/
@[grind =]
theorem peresMap_top : peresMap (⊤ : V140) = ⊤ := by
  rw [v140PBA_top, ← v140Top_eq .L1, peresMap_mk]
  exact peresSpan_fullWord .L1

/-- `peresMap` commutes with orthocomplementation: `peresMap uᶜ = (peresMap u)ᗮ`. -/
@[grind =]
theorem peresMap_compl (u : V140) : peresMap uᶜ = (peresMap u)ᗮ := by
  induction u using Quotient.ind with | _ w =>
  obtain ⟨x, hwx⟩ := w.2
  rw [v140PBA_compl, v140Compl_mk hwx, peresMap_mk, peresMap_mk]
  exact peresSpan_sideCompl hwx

/-- On any side block `sideBlock x`, `peresMap` preserves joins. -/
theorem peresMap_v140Sup {x : Side} {u v : V140} (hu : u ∈ sideBlock x) (hv : v ∈ sideBlock x) :
    peresMap (v140Sup u v) = peresMap u ⊔ peresMap v := by
  rcases hu with ⟨wu, hux, rfl⟩
  rcases hv with ⟨wv, hvx, rfl⟩
  rw [v140Sup_eq_mk hux hvx, peresMap_mk, peresMap_mk, peresMap_mk, peresSpan_def, peresSpan_def,
    peresSpan_def]
  simp [Set.image_union, Submodule.span_union]

/-- On any side block `sideBlock x`, `peresMap` preserves meets. -/
theorem peresMap_v140Inf {x : Side} {u v : V140} (hu : u ∈ sideBlock x) (hv : v ∈ sideBlock x) :
    peresMap (v140Inf u v) = peresMap u ⊓ peresMap v := by
  have hc : v140Inf u v = (v140Sup uᶜ vᶜ)ᶜ := by
    let _ := sideBlockBooleanAlgebra x
    have h : (⟨u, hu⟩ : sideBlock x) ⊓ ⟨v, hv⟩ =
        ((⟨u, hu⟩ : sideBlock x)ᶜ ⊔ ⟨v, hv⟩ᶜ)ᶜ := by
      rw [_root_.compl_sup, _root_.compl_compl, _root_.compl_compl]
    exact (sideBlock_coe_inf x ⟨u, hu⟩ ⟨v, hv⟩).symm.trans (congrArg Subtype.val h)
  rw [hc, peresMap_compl,
    peresMap_v140Sup (v140Compl_mem_sideBlock hu) (v140Compl_mem_sideBlock hv),
    peresMap_compl, peresMap_compl, ← Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal,
    Submodule.orthogonal_orthogonal]

/-- Orthogonal projections onto spans of subsets of a common side commute. -/
theorem peresSpan_commute_of_subset_side {x : Side} {u v : Word}
    (hu : u.1 ⊆ sideSet x) (hv : v.1 ⊆ sideSet x) :
    (peresSpan u).starProjection ∘L (peresSpan v).starProjection =
      (peresSpan v).starProjection ∘L (peresSpan u).starProjection := by
  have hact : ∀ (w : Word) (hw : w.1 ⊆ sideSet x) (a : Letter), a ∈ sideSet x →
      (peresSpan w).starProjection (peresVec a) = if a ∈ w.1 then peresVec a else 0 := by
    intro w hw a hax
    by_cases haw : a ∈ w.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd haw h, Submodule.starProjection_eq_self_iff]
      exact Submodule.subset_span (Set.mem_image_of_mem peresVec haw)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h haw, Submodule.starProjection_apply_eq_zero_iff]
      rw [← peresSpan_sideCompl hw]
      exact Submodule.subset_span (Set.mem_image_of_mem peresVec
        (Finset.mem_sdiff.mpr ⟨hax, haw⟩))
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  have hz : z ∈ peresSpan (fullWord x) := by rw [peresSpan_fullWord x]; exact Submodule.mem_top
  rw [peresSpan_def, fullWord_val] at hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, hax, rfl⟩
    rw [hact v hv a hax, hact u hu a hax]
    by_cases hau : a ∈ u.1 <;> by_cases hav : a ∈ v.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hav h, ite_eq_left_iff.mpr fun h ↦ absurd hau h,
        hact u hu a hax, hact v hv a hax, ite_eq_left_iff.mpr fun h ↦ absurd hau h,
        ite_eq_left_iff.mpr fun h ↦ absurd hav h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hav, ite_eq_left_iff.mpr fun h ↦ absurd hau h,
        map_zero, hact v hv a hax, ite_eq_right_iff.mpr fun h ↦ absurd h hav]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hav h, ite_eq_right_iff.mpr fun h ↦ absurd h hau,
        map_zero, hact u hu a hax, ite_eq_right_iff.mpr fun h ↦ absurd h hau]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hav, ite_eq_right_iff.mpr fun h ↦ absurd h hau,
        map_zero, map_zero]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ =>
    simp only [map_add]
    rw [ih₁, ih₂]
  | smul c _ _ ih =>
    simp only [map_smul]
    rw [ih]

private theorem mat4ProdSymCheck_of_commute {u v : Word} {p q : Letter × Letter}
    (hpne : p.1 ≠ p.2) (hpu : u.1 = {p.1, p.2}) (hqne : q.1 ≠ q.2) (hqv : v.1 = {q.1, q.2})
    (hcomm : (peresSpan u).starProjection ∘L (peresSpan v).starProjection =
      (peresSpan v).starProjection ∘L (peresSpan u).starProjection) :
    mat4ProdSymCheck (mat4OfPair p.1 p.2) (mat4OfPair q.1 q.2) = true := by
  have hentry : ∀ i k : Fin 4,
      ∑ j : Fin 4, projMat4 u i j * projMat4 v j k =
        ∑ j : Fin 4, projMat4 v i j * projMat4 u j k := by
    intro i k
    have hc := congrArg (fun f : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦
      16 * (f (EuclideanSpace.single k (1 : ℝ)) i)) hcomm
    have hexpand : ∀ (a b : Word),
        16 * ((peresSpan a).starProjection
          ((peresSpan b).starProjection (EuclideanSpace.single k (1 : ℝ))) i) =
          (∑ j : Fin 4, projMat4 a i j * projMat4 b j k : ℤ) := fun a b ↦ by
      have hvec : (peresSpan b).starProjection (EuclideanSpace.single k (1 : ℝ)) =
          ∑ j : Fin 4, (((projMat4 b j k : ℤ) : ℝ) / 4) • EuclideanSpace.single j (1 : ℝ) := by
        ext r
        change ((peresSpan b).starProjection (EuclideanSpace.single k (1 : ℝ))).ofLp r =
          (∑ j : Fin 4,
            (((projMat4 b j k : ℤ) : ℝ) / 4) • EuclideanSpace.single j (1 : ℝ)).ofLp r
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single r
          (fun j _ hj ↦ by
            simp [PiLp.smul_apply, EuclideanSpace.single, hj.symm])
          (fun h ↦ absurd (Finset.mem_univ r) h)]
        simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
          ↓reduceIte, mul_one]
        have h1 := peresSpan_starProjection_single b r k
        change 4 * ((peresSpan b).starProjection (EuclideanSpace.single k (1 : ℝ))).ofLp r =
          (projMat4 b r k : ℝ) at h1
        linarith
      rw [hvec, map_sum]
      simp only [map_smul]
      change 16 * (∑ j : Fin 4, (((projMat4 b j k : ℤ) : ℝ) / 4) •
          (peresSpan a).starProjection (EuclideanSpace.single j (1 : ℝ))).ofLp i = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h2 : ((peresSpan a).starProjection (EuclideanSpace.single j (1 : ℝ))).ofLp i =
          (projMat4 a i j : ℝ) / 4 := by
        have h' := peresSpan_starProjection_single a i j
        change 4 * ((peresSpan a).starProjection (EuclideanSpace.single j (1 : ℝ))).ofLp i =
          (projMat4 a i j : ℝ) at h'
        linarith
      rw [h2]
      ring
    change 16 * ((peresSpan u).starProjection
        ((peresSpan v).starProjection (EuclideanSpace.single k (1 : ℝ))) i) =
      16 * ((peresSpan v).starProjection
        ((peresSpan u).starProjection (EuclideanSpace.single k (1 : ℝ))) i) at hc
    rw [hexpand u v, hexpand v u] at hc
    exact_mod_cast hc
  have hsym_mat : ∀ (w : Word) (i j : Fin 4), projMat4 w i j = projMat4 w j i := fun w i j ↦ by
    simp only [projMat4]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hpair : ∀ i k : Fin 4,
      ∑ j : Fin 4, mat4Get (mat4OfPair p.1 p.2) i j * mat4Get (mat4OfPair q.1 q.2) j k =
        ∑ j : Fin 4, mat4Get (mat4OfPair p.1 p.2) k j * mat4Get (mat4OfPair q.1 q.2) j i := by
    intro i k
    have h1 := hentry i k
    simp only [mat4Get_mat4OfPair hpne hpu, mat4Get_mat4OfPair hqne hqv]
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hsym_mat v i j, hsym_mat u j k, mul_comm]
  have h01 := hpair 0 1; have h02 := hpair 0 2; have h03 := hpair 0 3
  have h12 := hpair 1 2; have h13 := hpair 1 3; have h23 := hpair 2 3
  simp only [Fin.sum_univ_four, mat4Get] at h01 h02 h03 h12 h13 h23
  simp [mat4ProdSymCheck, h01, h02, h03, h12, h13, h23]

private theorem pairSideMask_testBit {p : Letter × Letter} {k : ℕ}
    (hb : (pairSideMask p).testBit k = true) :
    ∃ x : Side, sideToNat x = k ∧
      ((p.1 ∈ sideSet x ∧ p.2 ∈ sideSet x) ∨
        ∃ q, (p, q) ∈ pair18Sym ∧ q.1 ∈ sideSet x ∧ q.2 ∈ sideSet x) := by
  let partner := match pair18Sym.find? (fun pq ↦ pq.1 == p) with
    | some pq => some pq.2 | none => none
  have hfold : ∀ (l : List Side) (acc : ℕ),
      (l.foldl (fun acc x ↦
        let ok1 := decide (p.1 ∈ sideLetters x ∧ p.2 ∈ sideLetters x)
        let ok2 := match partner with
          | some q => decide (q.1 ∈ sideLetters x ∧ q.2 ∈ sideLetters x) | none => false
        if ok1 || ok2 then acc ||| (1 <<< sideToNat x) else acc) acc).testBit k = true →
      acc.testBit k = true ∨ ∃ x ∈ l, sideToNat x = k ∧
        ((p.1 ∈ sideLetters x ∧ p.2 ∈ sideLetters x) ∨
          match partner with | some q => q.1 ∈ sideLetters x ∧ q.2 ∈ sideLetters x | none => False)
    := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons x xs ih =>
      intro acc h
      rcases ih _ h with hacc | ⟨y, hy, hky, hok⟩
      · simp only at hacc
        split_ifs at hacc with hcond
        · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
          rcases hacc with h1 | h2
          · exact Or.inl h1
          · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h2
            right; refine ⟨x, List.mem_cons_self, h2, ?_⟩
            rcases Bool.or_eq_true _ _ |>.mp hcond with hc1 | hc2
            · exact Or.inl (of_decide_eq_true hc1)
            · right; cases hpart : partner with
              | none => simp [hpart] at hc2
              | some q => simp only [hpart] at hc2 ⊢; exact of_decide_eq_true hc2
        · exact Or.inl hacc
      · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hky, hok⟩
  rcases hfold sidesList 0 hb with h0 | ⟨x, _, hkx, hok⟩
  · simp at h0
  · refine ⟨x, hkx, ?_⟩
    rcases hok with ⟨h1, h2⟩ | h2
    · exact Or.inl ⟨(mem_sideLetters_iff x p.1).mp h1, (mem_sideLetters_iff x p.2).mp h2⟩
    · cases hfind : pair18Sym.find? (fun pq ↦ pq.1 == p) with
      | none => simp [partner, hfind] at h2
      | some pq =>
        simp only [partner, hfind] at h2
        have hmem := List.mem_of_find?_eq_some hfind
        have heq : pq.1 = p := beq_iff_eq.mp
          (List.find?_some (p := fun x : (Letter × Letter) × (Letter × Letter) ↦ x.1 == p) hfind)
        exact Or.inr ⟨pq.2, heq ▸ hmem, (mem_sideLetters_iff x pq.2.1).mp h2.1,
          (mem_sideLetters_iff x pq.2.2).mp h2.2⟩

private theorem mem_sideBlock_of_pairSideMask {u : Word} {p : Letter × Letter}
    (hu : u.1 = {p.1, p.2}) {k : ℕ} (hb : (pairSideMask p).testBit k = true) :
    ∃ x : Side, sideToNat x = k ∧ (⟦u⟧ : V140) ∈ sideBlock x := by
  obtain ⟨x, hkx, hok⟩ := pairSideMask_testBit hb
  refine ⟨x, hkx, ?_⟩
  rcases hok with ⟨h1, h2⟩ | ⟨q, hqsym, h1, h2⟩
  · exact ⟨u, (by
      rw [hu]; intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption), rfl⟩
  · have hqsub : ({q.1, q.2} : Finset Letter) ⊆ sideSet x := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    let wq : Word := ⟨{q.1, q.2}, x, hqsub⟩
    have hcong : Cong u wq := by
      have hpairs : (p, q) ∈ pair18Sorted ∨ (q, p) ∈ pair18Sorted := by
        rcases List.mem_append.mp hqsym with hm | hm
        · exact Or.inl hm
        · rcases List.mem_map.mp hm with ⟨⟨r1, r2⟩, hrm, hre⟩
          have hr2 : r2 = p := congrArg Prod.fst hre
          have hr1 : r1 = q := congrArg Prod.snd hre
          subst hr2; subst hr1
          exact Or.inr hrm
      have hne_pair : p.1 ≠ p.2 ∧ q.1 ≠ q.2 := by
        rcases hpairs with hm | hm
        · exact of_decide_eq_true (List.all_eq_true.mp check_pair18Sorted_ne (p, q) hm)
        · exact (of_decide_eq_true (List.all_eq_true.mp check_pair18Sorted_ne (q, p) hm)).symm
      have hcard_u : u.1.card = 2 := by rw [hu, Finset.card_pair hne_pair.1]
      have hcard_q : wq.1.card = 2 := Finset.card_pair hne_pair.2
      rw [cong_two_letter_iff u wq hcard_u hcard_q]
      right
      rcases hpairs with hm | hm
      · left
        have hmem := of_decide_eq_true (List.all_eq_true.mp check_pair18Sorted_mem (p, q) hm)
        simpa [hu, wq] using hmem
      · right
        have hmem := of_decide_eq_true (List.all_eq_true.mp check_pair18Sorted_mem (q, p) hm)
        simpa [hu, wq] using hmem
    exact ⟨wq, hqsub, Quotient.sound (congEquivalence.symm hcong)⟩

private theorem canon_rep_of_two {u : V140} (hu : v140Size u = 2) :
    ∃ (p : Letter × Letter) (wu : Word), p ∈ canonOrthPairs ∧ p.1 ≠ p.2 ∧
      wu.1 = {p.1, p.2} ∧ (⟦wu⟧ : V140) = u := by
  induction u using Quotient.ind with | _ w =>
  have h2 : w.1.card = 2 := by simpa [v140Size_mk] using hu
  obtain ⟨p, hp, hpw, hpne⟩ := mem_orthPairs_of_word h2
  have hcov := List.all_eq_true.mp check_canon_cover p hp
  rcases Bool.or_eq_true _ _ |>.mp hcov with hpc | hany
  · exact ⟨p, w, of_decide_eq_true hpc, hpne, hpw, rfl⟩
  · rcases List.any_eq_true.mp hany with ⟨⟨q, p'⟩, hqp, hcond⟩
    rcases Bool.and_eq_true _ _ |>.mp hcond with ⟨hp'eq, hqc⟩
    have hp' : p' = p := beq_iff_eq.mp hp'eq
    have hqcan : q ∈ canonOrthPairs := of_decide_eq_true hqc
    have hq_orth : q ∈ orthPairs := (List.mem_filter.mp hqcan).1
    have hq_lt_orth : letterToNat q.1 < letterToNat q.2 ∧ peresDotInt q.1 q.2 = 0 := by
      rcases List.mem_flatMap.mp hq_orth with ⟨a, _, hm⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
      have hba : q = (a, b) := hab.symm
      rw [hba]
      exact of_decide_eq_true (List.mem_filter.mp hb).2
    have hqne : q.1 ≠ q.2 := fun h ↦ by
      have := hq_lt_orth.1; rw [h] at this; exact lt_irrefl _ this
    obtain ⟨_, x, hq1x, hq2x⟩ := (peresDotInt_eq_zero_iff q.1 q.2).mp hq_lt_orth.2
    have hqsub : ({q.1, q.2} : Finset Letter) ⊆ sideSet x := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    let wq : Word := ⟨{q.1, q.2}, x, hqsub⟩
    have hcong : Cong wq w := by
      rw [cong_two_letter_iff wq w (Finset.card_pair hqne) h2]
      right; left
      have hpair_mem := of_decide_eq_true
        (List.all_eq_true.mp check_pair18Sorted_mem (q, p') hqp)
      rw [hp'] at hpair_mem
      simpa [wq, hpw] using hpair_mem
    exact ⟨q, wq, hqcan, hqne, rfl, Quotient.sound hcong⟩

private theorem v140Compat_of_commute_one_two (a : Letter) {v : V140} (hv : v140Size v = 2)
    (hcomm : (peresRay a).starProjection ∘L (peresMap v).starProjection =
      (peresMap v).starProjection ∘L (peresRay a).starProjection) :
    v140Compat (v140Atom a) v := by
  induction v using Quotient.ind with | _ w =>
  have hw2 : w.1.card = 2 := by simpa [v140Size_mk] using hv
  have hmem_ray : (peresSpan w).starProjection (peresVec a) ∈ peresRay a := by
    have hc : (peresRay a).starProjection ((peresSpan w).starProjection (peresVec a)) =
        (peresSpan w).starProjection ((peresRay a).starProjection (peresVec a)) :=
      congrArg (· (peresVec a)) hcomm
    have hself : (peresRay a).starProjection (peresVec a) = peresVec a :=
      Submodule.starProjection_eq_self_iff.mpr
        (by rw [peresRay_def]; exact Submodule.mem_span_singleton_self (peresVec a))
    rw [hself] at hc
    rw [← hc]
    exact Submodule.starProjection_apply_mem _ _
  rw [peresRay_def] at hmem_ray
  rcases Submodule.mem_span_singleton.mp hmem_ray with ⟨c, hc⟩
  have hidem : (peresSpan w).starProjection ((peresSpan w).starProjection (peresVec a)) =
      (peresSpan w).starProjection (peresVec a) := by
    rw [Submodule.starProjection_eq_self_iff]
    exact Submodule.starProjection_apply_mem _ _
  have hc2 : (c * c - c) • peresVec a = 0 := by
    have h1 : c • (c • peresVec a) = c • peresVec a := by
      calc c • (c • peresVec a) = c • (peresSpan w).starProjection (peresVec a) := by rw [hc]
        _ = (peresSpan w).starProjection (c • peresVec a) := (map_smul _ c _).symm
        _ = (peresSpan w).starProjection ((peresSpan w).starProjection (peresVec a)) := by rw [hc]
        _ = (peresSpan w).starProjection (peresVec a) := hidem
        _ = c • peresVec a := hc.symm
    rw [smul_smul] at h1
    rw [sub_smul, h1, sub_self]
  have hc01 : c = 0 ∨ c = 1 := by
    rcases smul_eq_zero.mp hc2 with hcc | h0
    · have : c * (c - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    · exact absurd h0 (peresVec_ne_zero a)
  have hstep : ∀ (u : Word), u.1.card = 2 → peresVec a ∈ (peresSpan u)ᗮ →
      ∃ z : Side, a ∈ sideSet z ∧ u.1 ⊆ sideSet z := by
    intro u hu2 haorth
    obtain ⟨y, huy⟩ := u.2
    have hanot : a ∉ u.1 := fun hau ↦ by
      have h0 : ⟪peresVec a, peresVec a⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ _).mp haorth (peresVec a)
          (Submodule.subset_span (Set.mem_image_of_mem peresVec hau))
      exact peresVec_ne_zero a (inner_self_eq_zero.mp h0)
    have hcard3 : (insert a u.1).card = 3 := by rw [Finset.card_insert_of_notMem hanot, hu2]
    have horth3 : ∀ p ∈ insert a u.1, ∀ q ∈ insert a u.1, p ≠ q → peresDotInt p q = 0 := by
      intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with hpa | hpu <;>
        rcases Finset.mem_insert.mp hq with hqb | hqu
      · exact absurd (hpa.trans hqb.symm) hpq
      · have h0 : ⟪peresVec q, peresVec a⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).mp haorth (peresVec q)
            (Submodule.subset_span (Set.mem_image_of_mem peresVec hqu))
        rw [real_inner_comm, inner_peresVec] at h0
        rw [hpa]
        exact_mod_cast h0
      · have h0 : ⟪peresVec p, peresVec a⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).mp haorth (peresVec p)
            (Submodule.subset_span (Set.mem_image_of_mem peresVec hpu))
        rw [inner_peresVec] at h0
        rw [hqb]
        exact_mod_cast h0
      · exact (peresDotInt_eq_zero_iff p q).mpr ⟨hpq, y, huy hpu, huy hqu⟩
    obtain ⟨z, hz⟩ := exists_side_of_finset_card_three_ortho hcard3 horth3
    exact ⟨z, hz (Finset.mem_insert_self a u.1), (Finset.subset_insert a u.1).trans hz⟩
  rcases hc01 with rfl | rfl
  · have haorth : peresVec a ∈ (peresSpan w)ᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff _).mp (by simpa using hc.symm)
    obtain ⟨z, haz, hwz⟩ := hstep w hw2 haorth
    exact (v140Compat_iff _ _).mpr ⟨z, (v140Atom_mem_sideBlock_iff a z).mpr haz, ⟨w, hwz, rfl⟩⟩
  · have hamem : peresVec a ∈ peresSpan w :=
      Submodule.starProjection_eq_self_iff.mp (by simpa using hc.symm)
    obtain ⟨y, hwy⟩ := w.2
    let w' : Word := ⟨sideCompl y w.1, y, Finset.sdiff_subset⟩
    have hw'2 : w'.1.card = 2 := by
      change (sideCompl y w.1).card = 2
      rw [sideCompl_def, Finset.card_sdiff_of_subset hwy, side_card y, hw2]
    have haorth : peresVec a ∈ (peresSpan w')ᗮ := by
      rw [peresSpan_sideCompl hwy, Submodule.orthogonal_orthogonal]
      exact hamem
    obtain ⟨z, haz, hw'z⟩ := hstep w' hw'2 haorth
    have hw'_in : (⟦w'⟧ : V140) ∈ sideBlock z := ⟨w', hw'z, rfl⟩
    have hw_eq : (⟦w⟧ : V140) = (⟦w'⟧ : V140)ᶜ := by
      have h1 : (⟦w⟧ : V140)ᶜ = ⟦w'⟧ := by rw [v140PBA_compl, v140Compl_mk hwy]
      rw [← h1, PartialBooleanAlgebra.compl_compl]
    exact (v140Compat_iff _ _).mpr ⟨z, (v140Atom_mem_sideBlock_iff a z).mpr haz,
      hw_eq ▸ v140Compl_mem_sideBlock hw'_in⟩

private theorem v140Compat_of_commute_one_one (a b : Letter)
    (hcomm : (peresRay a).starProjection ∘L (peresRay b).starProjection =
      (peresRay b).starProjection ∘L (peresRay a).starProjection) :
    v140Compat (v140Atom a) (v140Atom b) := by
  by_cases hab : a = b
  · subst hab; exact (v140PBA_compatible_iff _ _).mp (Compatible.refl _)
  · have horth : peresRay a ⟂ peresRay b := by
      by_contra hno
      have hin : ⟪peresVec a, peresVec b⟫_ℝ ≠ 0 := fun h0 ↦
        hno ((peresRay_isOrtho_iff_dotInt a b).mpr
          (by rw [inner_peresVec] at h0; exact_mod_cast h0))
      have hnmem : peresVec b ∉ ℝ ∙ peresVec a := fun hm ↦ hab <| by
        have hle : peresRay b ≤ peresRay a := by
          rw [peresRay_def, peresRay_def]
          exact (Submodule.span_singleton_le_iff_mem _ _).mpr hm
        exact (peresRay_injective (Submodule.eq_of_le_of_finrank_eq hle
          (by rw [peresRay_finrank, peresRay_finrank]))).symm
      rw [peresRay_def, peresRay_def] at hcomm
      exact not_compatible_span_singleton (𝕜 := ℝ) (peresVec_ne_zero a) hin hnmem
        ((ofFiniteDimSubmodule_compatible_iff_commute_starProjection
          (ℝ ∙ peresVec a) (ℝ ∙ peresVec b)).mpr hcomm)
    obtain ⟨_, x, hax, hbx⟩ := (peresRay_orthogonal_iff a b).mp horth
    exact (v140Compat_iff _ _).mpr ⟨x, (v140Atom_mem_sideBlock_iff a x).mpr hax,
      (v140Atom_mem_sideBlock_iff b x).mpr hbx⟩

/-- Compatibility in `V140` coincides with compatibility in
`ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))` under `peresMap`. -/
theorem peresMap_compatible_iff (u v : V140) :
    Compatible u v ↔
      @Compatible (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
        (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))) (peresMap u) (peresMap v) := by
  rw [v140PBA_compatible_iff, ofFiniteDimSubmodule_compatible_iff_commute_starProjection]
  constructor
  · intro h
    obtain ⟨x, ⟨wu, hux, rfl⟩, ⟨wv, hvx, rfl⟩⟩ := (v140Compat_iff u v).mp h
    exact peresSpan_commute_of_subset_side hux hvx
  · intro hcomm
    have hcore : ∀ p q : V140, (v140Size p = 1 ∨ v140Size p = 2) →
        (v140Size q = 1 ∨ v140Size q = 2) →
        (peresMap p).starProjection ∘L (peresMap q).starProjection =
          (peresMap q).starProjection ∘L (peresMap p).starProjection →
        v140Compat p q := by
      intro p q hp hq hpq
      rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
      · induction p using Quotient.ind with | _ wp =>
        induction q using Quotient.ind with | _ wq =>
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by simpa [v140Size_mk] using hp1)
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by simpa [v140Size_mk] using hq1)
        have hpa : (⟦wp⟧ : V140) = v140Atom a := by
          rw [v140Atom_def]
          exact Quotient.sound ((cong_singleton_iff wp (singletonWord a) ha rfl).mpr rfl)
        have hqb : (⟦wq⟧ : V140) = v140Atom b := by
          rw [v140Atom_def]
          exact Quotient.sound ((cong_singleton_iff wq (singletonWord b) hb rfl).mpr rfl)
        rw [hpa, hqb, peresMap_v140Atom, peresMap_v140Atom] at hpq
        rw [hpa, hqb]
        exact v140Compat_of_commute_one_one a b hpq
      · induction p using Quotient.ind with | _ wp =>
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by simpa [v140Size_mk] using hp1)
        have hpa : (⟦wp⟧ : V140) = v140Atom a := by
          rw [v140Atom_def]
          exact Quotient.sound ((cong_singleton_iff wp (singletonWord a) ha rfl).mpr rfl)
        rw [hpa, peresMap_v140Atom] at hpq
        rw [hpa]
        exact v140Compat_of_commute_one_two a hq2 hpq
      · induction q using Quotient.ind with | _ wq =>
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by simpa [v140Size_mk] using hq1)
        have hqb : (⟦wq⟧ : V140) = v140Atom b := by
          rw [v140Atom_def]
          exact Quotient.sound ((cong_singleton_iff wq (singletonWord b) hb rfl).mpr rfl)
        rw [hqb, peresMap_v140Atom] at hpq
        rw [hqb]
        exact (v140PBA_compatible_iff _ _).mp
          ((v140PBA_compatible_iff _ _).mpr (v140Compat_of_commute_one_two b hp2 hpq.symm)).symm
      · obtain ⟨p1, wp, hp1, hp1ne, hwp, rfl⟩ := canon_rep_of_two hp2
        obtain ⟨q1, wq, hq1, hq1ne, hwq, rfl⟩ := canon_rep_of_two hq2
        have hsym := mat4ProdSymCheck_of_commute hp1ne hwp hq1ne hwq hpq
        have hchk := List.all_eq_true.mp (List.all_eq_true.mp check_two_compat
          (p1, pairSideMask p1, mat4OfPair p1.1 p1.2) (List.mem_map.mpr ⟨p1, hp1, rfl⟩))
          (q1, pairSideMask q1, mat4OfPair q1.1 q1.2) (List.mem_map.mpr ⟨q1, hq1, rfl⟩)
        simp only [hsym, Bool.not_true, Bool.or_false, bne_iff_ne] at hchk
        have hexbit : ∃ k, (pairSideMask p1 &&& pairSideMask q1).testBit k = true := by
          by_contra hno
          push Not at hno
          exact hchk (Nat.eq_of_testBit_eq fun k ↦ by
            simpa [Nat.zero_testBit] using Bool.eq_false_iff.mpr (hno k))
        obtain ⟨k, hk⟩ := hexbit
        rw [Nat.testBit_and, Bool.and_eq_true] at hk
        obtain ⟨x1, hx1k, hpx1⟩ := mem_sideBlock_of_pairSideMask hwp hk.1
        obtain ⟨x2, hx2k, hqx2⟩ := mem_sideBlock_of_pairSideMask hwq hk.2
        have hx12 : x1 = x2 := sideToNat_injective (hx1k.trans hx2k.symm)
        exact (v140Compat_iff _ _).mpr ⟨x1, hpx1, hx12 ▸ hqx2⟩
    have hreduce : ∀ p : V140, (p = ⊥ ∨ p = ⊤) ∨ (v140Size p = 1 ∨ v140Size p = 2) ∨
        v140Size pᶜ = 1 := fun p ↦ by
      have h4 := v140Size_le_four p
      rcases (by omega : v140Size p = 0 ∨ v140Size p = 1 ∨ v140Size p = 2 ∨
          v140Size p = 3 ∨ v140Size p = 4) with h0 | h1 | h2 | h3 | h4'
      · left; left
        induction p using Quotient.ind with | _ w =>
        have hwe : w.1 = ∅ := Finset.card_eq_zero.mp (by simpa [v140Size_mk] using h0)
        rw [v140PBA_bot, ← v140Bot_eq w.2.choose]
        exact congrArg Quotient.mk' (Subtype.ext hwe)
      · exact Or.inr (Or.inl (Or.inl h1))
      · exact Or.inr (Or.inl (Or.inr h2))
      · exact Or.inr (Or.inr (by rw [v140Size_compl, h3]))
      · left; right
        induction p using Quotient.ind with | _ w =>
        obtain ⟨x, hwx⟩ := w.2
        have hwe : w.1 = sideSet x :=
          Finset.eq_of_subset_of_card_le hwx (by
            rw [side_card x]
            have hsz : w.1.card = 4 := by simpa [v140Size_mk] using h4'
            omega)
        rw [v140PBA_top, ← v140Top_eq x]
        exact congrArg Quotient.mk' (Subtype.ext hwe)
    have hcompl_comm : ∀ p q : V140,
        ((peresMap p).starProjection ∘L (peresMap q).starProjection =
          (peresMap q).starProjection ∘L (peresMap p).starProjection) →
        ((peresMap pᶜ).starProjection ∘L (peresMap q).starProjection =
          (peresMap q).starProjection ∘L (peresMap pᶜ).starProjection) := by
      intro p q h
      rw [← ofFiniteDimSubmodule_compatible_iff_commute_starProjection] at h ⊢
      rw [peresMap_compl, ← ofFiniteDimSubmodule_compl (peresMap p)]
      exact (@PartialBooleanAlgebra.compatible_compl_left_iff _
        (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))) _ _).mpr h
    rcases hreduce u with (rfl | rfl) | hu | hu3
    · exact (v140PBA_compatible_iff _ _).mp (compatible_bot_left v)
    · exact (v140PBA_compatible_iff _ _).mp (compatible_top_left v)
    · rcases hreduce v with (rfl | rfl) | hv | hv3
      · exact (v140PBA_compatible_iff _ _).mp (compatible_bot_right u)
      · exact (v140PBA_compatible_iff _ _).mp (compatible_top_right u)
      · exact hcore u v hu hv hcomm
      · have hvc : v140Compat u vᶜ := hcore u vᶜ hu (Or.inl hv3) (hcompl_comm v u hcomm.symm).symm
        exact (v140PBA_compatible_iff _ _).mp
          ((compatible_compl_right_iff u v).mp ((v140PBA_compatible_iff _ _).mpr hvc))
    · rcases hreduce v with (rfl | rfl) | hv | hv3
      · exact (v140PBA_compatible_iff _ _).mp (compatible_bot_right u)
      · exact (v140PBA_compatible_iff _ _).mp (compatible_top_right u)
      · have huc : v140Compat uᶜ v := hcore uᶜ v (Or.inl hu3) hv (hcompl_comm u v hcomm)
        exact (v140PBA_compatible_iff _ _).mp
          ((compatible_compl_left_iff u v).mp ((v140PBA_compatible_iff _ _).mpr huc))
      · have huvc : v140Compat uᶜ vᶜ :=
          hcore uᶜ vᶜ (Or.inl hu3) (Or.inl hv3)
            (hcompl_comm v uᶜ (hcompl_comm u v hcomm).symm).symm
        exact (v140PBA_compatible_iff _ _).mp
          ((compatible_compl_left_iff u v).mp ((compatible_compl_right_iff uᶜ v).mp
            ((v140PBA_compatible_iff _ _).mpr huvc)))

/-- `peresMap` preserves and reflects the partial order: `u ≤ v ↔ peresMap u ≤ peresMap v`. -/
theorem peresMap_le_iff (u v : V140) : u ≤ v ↔ peresMap u ≤ peresMap v := by
  constructor
  · rintro ⟨x, wu, wv, _, _, rfl, rfl, hsub⟩
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub))
  · intro hle
    have hcompP : @Compatible (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
        (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))) (peresMap u) (peresMap v) :=
      @Compatible.of_le _ (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))) _ _
        ((ofFiniteDimSubmodule_le_iff _ _).mpr hle)
    obtain ⟨x, ⟨wu, hux, rfl⟩, ⟨wv, hvx, rfl⟩⟩ :=
      (v140Compat_iff _ _).mp ((v140PBA_compatible_iff _ _).mp
        ((peresMap_compatible_iff u v).mpr hcompP))
    refine ⟨x, wu, wv, hux, hvx, rfl, rfl, fun a hau ↦ ?_⟩
    by_contra hav
    have hmem1 : peresVec a ∈ peresSpan wv :=
      hle (Submodule.subset_span (Set.mem_image_of_mem peresVec hau))
    have hmem2 : peresVec a ∈ (peresSpan wv)ᗮ := by
      rw [← peresSpan_sideCompl hvx]
      exact Submodule.subset_span (Set.mem_image_of_mem peresVec
        (Finset.mem_sdiff.mpr ⟨hux hau, hav⟩))
    have h0 : peresVec a = 0 := by
      have hbot : peresVec a ∈ peresSpan wv ⊓ (peresSpan wv)ᗮ := ⟨hmem1, hmem2⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
    exact peresVec_ne_zero a h0

/-- Component correspondence: `peresMap '' B` is a Boolean component of
`ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))` iff `B ∈ v140Components`. -/
theorem peresMap_image_mem_components_iff (B : Set V140) :
    (peresMap '' B) ∈ (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))).components ↔
      B ∈ v140Components := by
  rw [mem_ofFiniteDimSubmodule_components_iff, mem_v140Components_iff]
  constructor
  · rintro ⟨hbot, hcompl, hsup, hcomm⟩
    have hpw : ∀ u ∈ B, ∀ v ∈ B, v140Compat u v := fun u hu v hv ↦
      (v140PBA_compatible_iff u v).mp ((peresMap_compatible_iff u v).mpr
        ((ofFiniteDimSubmodule_compatible_iff_commute_starProjection _ _).mpr
          (hcomm _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩)))
    obtain ⟨x, hBx⟩ := exists_side_of_pairwise_compat B hpw
    refine ⟨x, hBx, ?_, ?_, ?_⟩
    · rcases hbot with ⟨u, huB, hu0⟩
      have : u = ⊥ := peresMap_injective (hu0.trans peresMap_bot.symm)
      exact this ▸ huB
    · intro u huB
      rcases hcompl _ ⟨u, huB, rfl⟩ with ⟨v, hvB, hv⟩
      have : v = uᶜ := peresMap_injective (hv.trans (peresMap_compl u).symm)
      exact this ▸ hvB
    · intro u huB v hvB
      rcases hsup _ ⟨u, huB, rfl⟩ _ ⟨v, hvB, rfl⟩ with ⟨w, hwB, hw⟩
      have : w = v140Sup u v :=
        peresMap_injective (hw.trans (peresMap_v140Sup (hBx huB) (hBx hvB)).symm)
      exact this ▸ hwB
  · rintro ⟨x, hBx, hbot, hcompl, hsup⟩
    refine ⟨⟨⊥, hbot, peresMap_bot⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨u, huB, rfl⟩
      exact ⟨uᶜ, hcompl u huB, peresMap_compl u⟩
    · rintro _ ⟨u, huB, rfl⟩ _ ⟨v, hvB, rfl⟩
      exact ⟨v140Sup u v, hsup u huB v hvB, peresMap_v140Sup (hBx huB) (hBx hvB)⟩
    · rintro _ ⟨u, huB, rfl⟩ _ ⟨v, hvB, rfl⟩
      exact (ofFiniteDimSubmodule_compatible_iff_commute_starProjection _ _).mp
        ((peresMap_compatible_iff u v).mp
          ((v140PBA_compatible_iff u v).mpr ((v140Compat_iff u v).mpr ⟨x, hBx huB, hBx hvB⟩)))

end ProjectionAndPeresMap

end Papers.arxiv_2608_09262
