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
public import Papers.arxiv_2608_09262.FiniteDimKS
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Peres 24-Ray Configuration and Orthogonal Four-Ray Frames in `ℝ⁴`

This module formalizes the Peres 24-ray configuration (`rem:peres` and `app:v140-certificate`
item 9 of `arXiv:2608.09262v1`, *Quantum uncertainty in a macroscopic domain* by Othman Q. Malhas
and Bacim Alali), using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Peres rays `peresSpecRays` in `ℝ⁴`**: explicit integer coordinates `peresCoord`, generating
   vectors `peresVec`, one-dimensional rays `peresRay`, exact identification with `peresSpecRays`
   (permutations of `(1,0,0,0)`, permutations of `(1,±1,0,0)`, and `(1,±1,±1,±1)`), and exact
   orthogonality equivalence `peresRay a ⟂ peresRay b ↔ a ≠ b ∧ ∃ x, a ∈ sideSet x ∧ b ∈ sideSet x`.
2. **Orthogonal four-ray frames `peresBases`**: characterization of the 24 orthogonal four-ray
   frames in `peresSpecRays`, basis counts (4 bases per ray, pairwise intersection in `{0, 1, 2}`),
   and the canonical bipartite incidence isomorphism `peres_incidence_iso` between `(Letter, Side)`
   and `(peresSpecRays, peresBases)`.
-/

public section

namespace Papers.arxiv_2608_09262

open PartialBooleanAlgebra
open scoped InnerProductSpace _root_.Papers.arxiv_2608_09262

section PeresRaysAndBases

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

private def sideToNat : Side → ℕ
  | .L1 => 0    | .L2 => 1    | .L3 => 2    | .R1 => 3    | .R2 => 4    | .R3 => 5
  | .m11t => 6  | .m11b => 7  | .m12t => 8  | .m12b => 9  | .m13t => 10 | .m13b => 11
  | .m21t => 12 | .m21b => 13 | .m22t => 14 | .m22b => 15 | .m23t => 16 | .m23b => 17
  | .m31t => 18 | .m31b => 19 | .m32t => 20 | .m32b => 21 | .m33t => 22 | .m33b => 23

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

/-- Integer coordinates of the 24 Peres rays in `ℝ⁴` indexed by `Letter`. -/
@[expose] def peresCoord (a : Letter) (i : Fin 4) : ℤ :=
  let t : ℤ × ℤ × ℤ × ℤ := match a with
    | .A => (1, 0, 0, 0)    | .B => (0, 1, 0, 0)    | .C => (0, 0, 1, 0)
    | .D => (1, -1, -1, 1)  | .E => (1, -1, 1, -1)  | .F => (1, 1, -1, -1)
    | .G => (1, -1, -1, -1) | .H => (1, -1, 1, 1)   | .I => (1, 1, -1, 1)
    | .J => (0, 0, 1, 1)    | .K => (0, 0, 1, -1)   | .L => (1, 1, 0, 0)
    | .M => (0, 1, 0, 1)    | .N => (0, 1, 0, -1)   | .O => (1, 0, 1, 0)
    | .P => (1, 0, 0, 1)    | .Q => (1, 0, 0, -1)   | .R => (0, 1, 1, 0)
    | .U => (0, 0, 0, 1)    | .V => (1, 1, 1, 1)    | .W => (1, 1, 1, -1)
    | .X => (1, -1, 0, 0)   | .Y => (1, 0, -1, 0)   | .Z => (0, 1, -1, 0)
  match i with
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2

/-- Real vector in `EuclideanSpace ℝ (Fin 4)` associated with a letter `a : Letter`. -/
noncomputable def peresVec (a : Letter) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i ↦ (peresCoord a i : ℝ))

/-- Coordinate evaluation of `peresVec`. -/
@[simp, grind =]
theorem peresVec_apply (a : Letter) (i : Fin 4) : peresVec a i = (peresCoord a i : ℝ) := by
  rfl

/-- The one-dimensional ray `ℝ ∙ peresVec a` in `ℝ⁴` associated with a letter `a : Letter`. -/
noncomputable def peresRay (a : Letter) : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  ℝ ∙ peresVec a

/-- Definitional expansion of `peresRay`. -/
theorem peresRay_def (a : Letter) : peresRay a = ℝ ∙ peresVec a := by rfl

/-- The generating vectors of the Peres 24-ray configuration in `ℝ⁴`: permutations of `(1,0,0,0)`,
permutations of `(1,±1,0,0)`, and `(1,±1,±1,±1)`. -/
def peresSpecVecs : Set (EuclideanSpace ℝ (Fin 4)) :=
  {v | (∃ σ : Equiv.Perm (Fin 4), ∀ i, v i = (![1, 0, 0, 0] : Fin 4 → ℝ) (σ i)) ∨
       (∃ (σ : Equiv.Perm (Fin 4)) (s : ℝ), (s = 1 ∨ s = -1) ∧
          ∀ i, v i = (![1, s, 0, 0] : Fin 4 → ℝ) (σ i)) ∨
       (∃ s₁ s₂ s₃ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧ (s₃ = 1 ∨ s₃ = -1) ∧
          ∀ i, v i = (![1, s₁, s₂, s₃] : Fin 4 → ℝ) i)}

/-- The canonical Peres set `ℛ` of 24 rays in `ℝ⁴` spanned by `peresSpecVecs`. -/
def peresSpecRays : Set (Submodule ℝ (EuclideanSpace ℝ (Fin 4))) :=
  (fun v ↦ ℝ ∙ v) '' peresSpecVecs

/-- Definitional expansion of `peresSpecRays`. -/
theorem peresSpecRays_def : peresSpecRays = (fun v ↦ ℝ ∙ v) '' peresSpecVecs := by rfl

/-- Integer inner product of the Peres coordinate vectors `peresCoord a` and `peresCoord b`. -/
@[expose] def peresDotInt (a b : Letter) : ℤ :=
  peresCoord a 0 * peresCoord b 0 + peresCoord a 1 * peresCoord b 1 +
  peresCoord a 2 * peresCoord b 2 + peresCoord a 3 * peresCoord b 3

/-- Integer scaling factor `weight4 a = 4 / ‖peresVec a‖²` for projection onto `peresRay a`. -/
@[expose] def peresWeight4 (a : Letter) : ℤ :=
  match peresDotInt a a with
  | 1 => 4 | 2 => 2 | _ => 1

/-- Normalized squared-norm identity `peresWeight4 a * peresDotInt a a = 4`. -/
theorem peresWeight4_mul_dotInt (a : Letter) : peresWeight4 a * peresDotInt a a = 4 := by
  cases a <;> decide

private theorem dotInt_self_pos (a : Letter) : 0 < peresDotInt a a := by
  cases a <;> decide

/-- Euclidean inner product of `peresVec a` and `peresVec b` equals `(peresDotInt a b : ℝ)`. -/
theorem inner_peresVec (a b : Letter) :
    ⟪peresVec a, peresVec b⟫_ℝ = (peresDotInt a b : ℝ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [peresVec_apply, peresDotInt, RCLike.inner_apply, conj_trivial]
  push_cast
  ring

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

private lemma submodule_isAtom_iff_pba (K : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) :
    @IsAtom (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))).toPartialOrder.toPreorder
      (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))).toOrderBot K ↔
    IsAtom K := by
  let P4 := ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))
  have hlt : ∀ U V : Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
      @LT.lt _ P4.toPartialOrder.toLT U V ↔ U < V := fun U V ↦ by
    rw [@lt_iff_le_not_ge _ P4.toPartialOrder.toPreorder, lt_iff_le_not_ge,
      ofFiniteDimSubmodule_le_iff, ofFiniteDimSubmodule_le_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨by rwa [← ofFiniteDimSubmodule_bot],
      fun L hL ↦ by rw [← ofFiniteDimSubmodule_bot]; exact h L ((hlt L K).mpr hL)⟩,
    fun ⟨hne, h⟩ ↦ ⟨by rwa [ofFiniteDimSubmodule_bot],
      fun L hL ↦ by rw [ofFiniteDimSubmodule_bot]; exact h L ((hlt L K).mp hL)⟩⟩

/-- Every Peres generating vector `peresVec a` is nonzero. -/
theorem peresVec_ne_zero (a : Letter) : peresVec a ≠ 0 := by
  intro h0
  have h1 : ⟪peresVec a, peresVec a⟫_ℝ = 0 := by rw [h0, inner_zero_left]
  rw [inner_peresVec] at h1
  have hpos : (0 : ℝ) < (peresDotInt a a : ℝ) := Int.cast_pos.mpr (dotInt_self_pos a)
  linarith

/-- Every Peres ray `peresRay a` is one-dimensional. -/
theorem peresRay_finrank (a : Letter) : Module.finrank ℝ (peresRay a) = 1 :=
  finrank_span_singleton (peresVec_ne_zero a)

/-- Every Peres ray `peresRay a` is an atom of `Submodule ℝ (EuclideanSpace ℝ (Fin 4))`. -/
theorem peresRay_isAtom (a : Letter) : IsAtom (peresRay a) :=
  (ofFiniteDimSubmodule_isAtom_iff (peresRay a)).mpr (peresRay_finrank a)

/-- Every Peres ray `peresRay a` is an atom of
`ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))`. -/
theorem peresRay_isAtom_pba (a : Letter) :
    @IsAtom (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))).toPartialOrder.toPreorder
      (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))).toOrderBot (peresRay a) :=
  (submodule_isAtom_iff_pba (peresRay a)).mpr (peresRay_isAtom a)

private theorem check_cauchy_eq :
    (lettersList.all fun a ↦ lettersList.all fun b ↦
      !(peresDotInt a b * peresDotInt a b == peresDotInt a a * peresDotInt b b) ||
        (a == b)) = true := by decide

/-- Distinct letters yield distinct Peres rays. -/
theorem peresRay_injective : Function.Injective peresRay := by
  intro a b hab
  have hmem : peresVec a ∈ ℝ ∙ peresVec b := by
    change peresVec a ∈ peresRay b
    rw [← hab]
    exact Submodule.mem_span_singleton_self (peresVec a)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h1 : (peresDotInt a b : ℝ) = c * (peresDotInt b b : ℝ) := by
    rw [← inner_peresVec, ← hc, inner_smul_left, conj_trivial, inner_peresVec]
  have h2 : (peresDotInt a a : ℝ) = c * c * (peresDotInt b b : ℝ) := by
    rw [← inner_peresVec, ← hc, inner_smul_left, inner_smul_right, conj_trivial, inner_peresVec]
    ring
  have hcs : (peresDotInt a b : ℝ) * (peresDotInt a b : ℝ) =
      (peresDotInt a a : ℝ) * (peresDotInt b b : ℝ) := by
    rw [h1, h2]; ring
  have hcsZ : peresDotInt a b * peresDotInt a b = peresDotInt a a * peresDotInt b b := by
    exact_mod_cast hcs
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp check_cauchy_eq a (mem_lettersList a))
    b (mem_lettersList b)
  simp only [hcsZ, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
  exact hchk

private theorem peresVec_mem_peresSpecVecs (a : Letter) : peresVec a ∈ peresSpecVecs := by
  have h1 : ∀ (k : Fin 4) (v : EuclideanSpace ℝ (Fin 4)),
      (∀ i, v i = if i = k then 1 else 0) → v ∈ peresSpecVecs := by
    intro k v hv
    refine Or.inl ⟨Equiv.swap 0 k, fun i ↦ ?_⟩
    rw [hv i]
    fin_cases k <;> fin_cases i <;> simp [Equiv.swap_apply_def]
  have h2 : ∀ (k l : Fin 4) (hkl : k ≠ l) (s : ℝ) (hs : s = 1 ∨ s = -1)
      (v : EuclideanSpace ℝ (Fin 4)),
      (∀ i, v i = if i = k then 1 else if i = l then s else 0) → v ∈ peresSpecVecs := by
    intro k l hkl s hs v hv
    let σ₁ := Equiv.swap (0 : Fin 4) k
    let σ := σ₁.trans (Equiv.swap (1 : Fin 4) (σ₁ l))
    refine Or.inr (Or.inl ⟨σ, s, hs, fun i ↦ ?_⟩)
    rw [hv i]
    fin_cases k <;> fin_cases l <;> try exact absurd rfl hkl
    all_goals fin_cases i <;> simp [σ, σ₁, Equiv.swap_apply_def]
  cases a
  · exact h1 0 _ (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h1 1 _ (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h1 2 _ (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact Or.inr (Or.inr ⟨-1, -1, 1, Or.inr rfl, Or.inr rfl, Or.inl rfl,
      fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord]⟩)
  · exact Or.inr (Or.inr ⟨-1, 1, -1, Or.inr rfl, Or.inl rfl, Or.inr rfl,
      fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord]⟩)
  · exact Or.inr (Or.inr ⟨1, -1, -1, Or.inl rfl, Or.inr rfl, Or.inr rfl,
      fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord]⟩)
  · exact Or.inr (Or.inr ⟨-1, -1, -1, Or.inr rfl, Or.inr rfl, Or.inr rfl,
      fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord]⟩)
  · exact Or.inr (Or.inr ⟨-1, 1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl,
      fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord]⟩)
  · exact Or.inr (Or.inr ⟨1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl,
      fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord]⟩)
  · exact h2 2 3 (by decide) 1 (Or.inl rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 2 3 (by decide) (-1) (Or.inr rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 0 1 (by decide) 1 (Or.inl rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 1 3 (by decide) 1 (Or.inl rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 1 3 (by decide) (-1) (Or.inr rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 0 2 (by decide) 1 (Or.inl rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 0 3 (by decide) 1 (Or.inl rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 0 3 (by decide) (-1) (Or.inr rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 1 2 (by decide) 1 (Or.inl rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h1 3 _ (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact Or.inr (Or.inr ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl,
      fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord]⟩)
  · exact Or.inr (Or.inr ⟨1, 1, -1, Or.inl rfl, Or.inl rfl, Or.inr rfl,
      fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord]⟩)
  · exact h2 0 1 (by decide) (-1) (Or.inr rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 0 2 (by decide) (-1) (Or.inr rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact h2 1 2 (by decide) (-1) (Or.inr rfl) _
      (fun i ↦ by fin_cases i <;> simp [peresVec_apply, peresCoord])

private lemma span_singleton_neg_eq (v : EuclideanSpace ℝ (Fin 4)) : ℝ ∙ (-v) = ℝ ∙ v :=
  le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (Submodule.neg_mem _ (Submodule.mem_span_singleton_self v))))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
      simpa using Submodule.neg_mem (ℝ ∙ (-v)) (Submodule.mem_span_singleton_self (-v)))))

private theorem span_two_mem_range_peresRay {k l : Fin 4} (hkl : k ≠ l) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : ∀ i, v i = if i = k then 1 else if i = l then s else 0) :
    ℝ ∙ v ∈ Set.range peresRay := by
  have eq_pos (a : Letter) (h : ∀ i, v i = peresVec a i) : ℝ ∙ v ∈ Set.range peresRay :=
    ⟨a, by
      have hv_eq : peresVec a = v := by ext i; exact (h i).symm
      rw [peresRay_def, hv_eq]⟩
  have eq_neg (a : Letter) (h : ∀ i, v i = -(peresVec a i)) : ℝ ∙ v ∈ Set.range peresRay :=
    ⟨a, by
      have hv_eq : -peresVec a = v := by ext i; exact (h i).symm
      rw [peresRay_def, ← span_singleton_neg_eq, hv_eq]⟩
  rcases hs with rfl | rfl <;> fin_cases k <;> fin_cases l <;> try exact absurd rfl hkl
  · exact eq_pos .L (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .O (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .P (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .L (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .R (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .M (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .O (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .R (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .J (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .P (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .M (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .J (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .X (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .Y (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .Q (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_neg .X (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .Z (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .N (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_neg .Y (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_neg .Z (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_pos .K (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_neg .Q (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_neg .N (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
  · exact eq_neg .K (fun i ↦ by rw [hv i]; fin_cases i <;> simp [peresVec_apply, peresCoord])

/-- The range of `peresRay` equals the exact Peres set `peresSpecRays` of 24 rays. -/
theorem range_peresRay_eq_peresSpecRays : Set.range peresRay = peresSpecRays := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨peresVec a, peresVec_mem_peresSpecVecs a, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    have eq_pos (a : Letter) (h : ∀ i, v i = peresVec a i) : ℝ ∙ v ∈ Set.range peresRay :=
      ⟨a, by
        have hv_eq : peresVec a = v := by ext i; exact (h i).symm
        rw [peresRay_def, hv_eq]⟩
    rcases hv with ⟨σ, hσ⟩ | ⟨σ, s, hs, hσ⟩ | ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hs⟩
    · have hzero : ∀ j : Fin 4, j ≠ 0 → (![1, 0, 0, 0] : Fin 4 → ℝ) j = 0 := by
        intro j hj; fin_cases j <;> simp_all
      have hk : ∀ i, v i = if i = σ.symm 0 then 1 else 0 := fun i ↦ by
        rw [hσ i]
        by_cases hi : i = σ.symm 0
        · subst hi; simp
        · have hne : σ i ≠ 0 := fun h ↦ hi (by simpa using congrArg σ.symm h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hzero (σ i) hne]
      match h0 : σ.symm 0 with
      | 0 => exact eq_pos .A (fun i ↦ by
          rw [hk i, h0]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      | 1 => exact eq_pos .B (fun i ↦ by
          rw [hk i, h0]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      | 2 => exact eq_pos .C (fun i ↦ by
          rw [hk i, h0]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      | 3 => exact eq_pos .U (fun i ↦ by
          rw [hk i, h0]; fin_cases i <;> simp [peresVec_apply, peresCoord])
    · refine span_two_mem_range_peresRay (k := σ.symm 0) (l := σ.symm 1)
        (fun h ↦ by have := congrArg σ h; simp at this) hs (fun i ↦ ?_)
      have hzero : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → (![1, s, 0, 0] : Fin 4 → ℝ) j = 0 := by
        intro j hj0 hj1; fin_cases j <;> simp_all
      rw [hσ i]
      by_cases hi0 : i = σ.symm 0
      · subst hi0; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
        by_cases hi1 : i = σ.symm 1
        · subst hi1; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1]
          have h0 : σ i ≠ 0 := fun h ↦ hi0 (by simpa using congrArg σ.symm h)
          have h1 : σ i ≠ 1 := fun h ↦ hi1 (by simpa using congrArg σ.symm h)
          exact hzero (σ i) h0 h1
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl
      · exact eq_pos .V (fun i ↦ by rw [hs i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      · exact eq_pos .W (fun i ↦ by rw [hs i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      · exact eq_pos .I (fun i ↦ by rw [hs i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      · exact eq_pos .F (fun i ↦ by rw [hs i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      · exact eq_pos .H (fun i ↦ by rw [hs i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      · exact eq_pos .E (fun i ↦ by rw [hs i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      · exact eq_pos .D (fun i ↦ by rw [hs i]; fin_cases i <;> simp [peresVec_apply, peresCoord])
      · exact eq_pos .G (fun i ↦ by rw [hs i]; fin_cases i <;> simp [peresVec_apply, peresCoord])

/-- The Peres configuration `peresSpecRays` contains exactly 24 rays. -/
theorem peresSpecRays_ncard : peresSpecRays.ncard = 24 := by
  rw [← range_peresRay_eq_peresSpecRays, Set.ncard_range_of_injective peresRay_injective,
    Nat.card_eq_fintype_card, letter_card]

private theorem check_orth_iff :
    (lettersList.all fun a ↦ lettersList.all fun b ↦
      decide ((peresDotInt a b = 0) ↔
        (a ≠ b ∧ sidesList.any fun x ↦ decide (a ∈ sideLetters x ∧ b ∈ sideLetters x)))) =
      true := by decide

/-- Combinatorial characterization of `peresDotInt a b = 0`: distinct letters `a ≠ b` lying on a
common side of `Σ`. -/
theorem peresDotInt_eq_zero_iff (a b : Letter) :
    peresDotInt a b = 0 ↔ a ≠ b ∧ ∃ x : Side, a ∈ sideSet x ∧ b ∈ sideSet x := by
  have h := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp check_orth_iff a (mem_lettersList a)) b (mem_lettersList b))
  rw [h]
  simp only [List.any_eq_true, decide_eq_true_eq, mem_sideLetters_iff]
  exact ⟨fun ⟨hne, x, _, hax, hbx⟩ ↦ ⟨hne, x, hax, hbx⟩,
    fun ⟨hne, x, hax, hbx⟩ ↦ ⟨hne, x, mem_sidesList x, hax, hbx⟩⟩

/-- Orthogonality of Peres rays `peresRay a ⟂ peresRay b` coincides with `peresDotInt a b = 0`. -/
theorem peresRay_isOrtho_iff_dotInt (a b : Letter) :
    peresRay a ⟂ peresRay b ↔ peresDotInt a b = 0 := by
  rw [peresRay_def, peresRay_def, Submodule.isOrtho_iff_inner_eq]
  constructor
  · intro h
    have h0 := h (peresVec a) (Submodule.mem_span_singleton_self _)
      (peresVec b) (Submodule.mem_span_singleton_self _)
    rw [inner_peresVec] at h0
    exact_mod_cast h0
  · intro h x hx y hy
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨d, rfl⟩
    rw [inner_smul_left, inner_smul_right, conj_trivial, inner_peresVec, h]
    simp

/-- Two Peres rays `peresRay a` and `peresRay b` are orthogonal iff `a ≠ b` and `a, b` lie on a
common side of `Σ`. -/
theorem peresRay_orthogonal_iff (a b : Letter) :
    peresRay a ⟂ peresRay b ↔ a ≠ b ∧ ∃ x : Side, a ∈ sideSet x ∧ b ∈ sideSet x :=
  (peresRay_isOrtho_iff_dotInt a b).trans (peresDotInt_eq_zero_iff a b)

/-- `ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))` is 4-dimensional. -/
theorem isNDimPBA_euclideanSpace_real_four :
    @IsNDimPBA (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))) 4 := by
  simpa [finrank_euclideanSpace_fin] using
    isNDimPBA_ofFiniteDimSubmodule (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4))

/-- The four-ray orthogonal basis `peresBasis x = peresRay '' sideSet x` associated with a side
`x : Side`. -/
noncomputable def peresBasis (x : Side) : Set (Submodule ℝ (EuclideanSpace ℝ (Fin 4))) :=
  peresRay '' (sideSet x : Set Letter)

/-- Definitional expansion of `peresBasis`. -/
theorem peresBasis_def (x : Side) : peresBasis x = peresRay '' (sideSet x : Set Letter) := by rfl

/-- Membership characterization of `peresBasis`. -/
@[simp, grind =]
theorem mem_peresBasis_iff {x : Side} {K : Submodule ℝ (EuclideanSpace ℝ (Fin 4))} :
    K ∈ peresBasis x ↔ ∃ a ∈ sideSet x, peresRay a = K := by exact Iff.rfl

/-- `peresRay a ∈ peresBasis x` iff `a ∈ sideSet x`. -/
theorem peresRay_mem_peresBasis_iff (x : Side) (a : Letter) :
    peresRay a ∈ peresBasis x ↔ a ∈ sideSet x := by
  simp [peresBasis_def, peresRay_injective.eq_iff]

/-- Every `peresBasis x` has cardinality `4`. -/
theorem peresBasis_ncard (x : Side) : (peresBasis x).ncard = 4 := by
  rw [peresBasis_def, Set.ncard_image_of_injective _ peresRay_injective, Set.ncard_coe_finset,
    side_card x]

/-- Every `peresBasis x` is a frame in `ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))`. -/
theorem peresBasis_isFrame (x : Side) :
    @IsFrame (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))) (peresBasis x) := by
  let P4 := ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))
  have hAt : ∀ K ∈ peresBasis x,
      @IsAtom (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
        P4.toPartialOrder.toPreorder P4.toOrderBot K := by
    rintro _ ⟨a, _, rfl⟩; exact peresRay_isAtom_pba a
  have hOrth : (peresBasis x).Pairwise (@Orthogonal _ P4) := by
    rintro _ ⟨a, hax, rfl⟩ _ ⟨b, hbx, rfl⟩ hab
    rw [ofFiniteDimSubmodule_orthogonal_iff, peresRay_orthogonal_iff]
    exact ⟨fun h ↦ hab (h ▸ rfl), x, hax, hbx⟩
  obtain ⟨E', hE', hsub⟩ := isNDimPBA_euclideanSpace_real_four.subset_frame (peresBasis x) hAt hOrth
  have hle : E'.ncard ≤ (peresBasis x).ncard := by
    rw [frame_ncard_eq isNDimPBA_euclideanSpace_real_four hE', peresBasis_ncard x]
  exact (Set.eq_of_subset_of_ncard_le hsub hle
    (frame_finite isNDimPBA_euclideanSpace_real_four hE')) ▸ hE'

private theorem sideSet_inj : Function.Injective sideSet := fun x y hxy ↦ by
  by_contra hne
  have hmem := card_inter_sides_mem hne
  rw [hxy, Finset.inter_self, side_card y] at hmem
  revert hmem; decide

/-- Distinct sides yield distinct orthogonal bases `peresBasis x`. -/
theorem peresBasis_injective : Function.Injective peresBasis := fun x y hxy ↦ by
  apply sideSet_inj
  ext a
  rw [← peresRay_mem_peresBasis_iff x a, ← peresRay_mem_peresBasis_iff y a, hxy]

/-- The collection `peresBases` of all orthogonal four-ray frames contained in `peresSpecRays`. -/
def peresBases : Set (Set (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))) :=
  {E | E ⊆ peresSpecRays ∧
    @IsFrame (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
      (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))) E}

/-- Definitional expansion of `peresBases`. -/
theorem peresBases_def :
    peresBases = {E | E ⊆ peresSpecRays ∧
      @IsFrame (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
        (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))) E} := by rfl

/-- Membership characterization of `peresBases`. -/
@[simp, grind =]
theorem mem_peresBases_iff {E : Set (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))} :
    E ∈ peresBases ↔ E ⊆ peresSpecRays ∧
      @IsFrame (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
        (ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))) E := by exact Iff.rfl

/-- `peresBases` coincides with the set of 4-element pairwise orthogonal subsets of
`peresSpecRays`. -/
theorem peresBases_eq_pairwise_ortho_ncard_four :
    peresBases =
      {E | E ⊆ peresSpecRays ∧ E.Pairwise (· ⟂ ·) ∧ E.ncard = 4} := by
  let P4 := ofFiniteDimSubmodule ℝ (EuclideanSpace ℝ (Fin 4))
  ext E
  simp only [mem_peresBases_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsub, hE⟩
    refine ⟨hsub, fun K hK L hL hKL ↦
      (ofFiniteDimSubmodule_orthogonal_iff K L).mp (hE.orthogonal hK hL hKL),
      frame_ncard_eq isNDimPBA_euclideanSpace_real_four hE⟩
  · rintro ⟨hsub, horth, hcard⟩
    refine ⟨hsub, ?_⟩
    have hAt : ∀ K ∈ E,
        @IsAtom (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
          P4.toPartialOrder.toPreorder P4.toOrderBot K := fun K hK ↦ by
      obtain ⟨a, rfl⟩ := range_peresRay_eq_peresSpecRays.symm ▸ hsub hK
      exact peresRay_isAtom_pba a
    have hOrthP : E.Pairwise (@Orthogonal _ P4) := fun K hK L hL hKL ↦
      (ofFiniteDimSubmodule_orthogonal_iff K L).mpr (horth hK hL hKL)
    obtain ⟨E', hE', hEE'⟩ := isNDimPBA_euclideanSpace_real_four.subset_frame E hAt hOrthP
    have hle : E'.ncard ≤ E.ncard := by
      rw [frame_ncard_eq isNDimPBA_euclideanSpace_real_four hE', hcard]
    exact (Set.eq_of_subset_of_ncard_le hEE' hle
      (frame_finite isNDimPBA_euclideanSpace_real_four hE')) ▸ hE'

private theorem check_three_cliques :
    (lettersList.all fun a ↦
      let n1 := lettersList.filter fun b ↦
        decide (letterToNat a < letterToNat b ∧ peresDotInt a b = 0)
      n1.all fun b ↦
        let n2 := n1.filter fun c ↦
          decide (letterToNat b < letterToNat c ∧ peresDotInt b c = 0)
        n2.all fun c ↦ sidesList.any fun x ↦
          decide (a ∈ sideLetters x ∧ b ∈ sideLetters x ∧ c ∈ sideLetters x)) = true := by decide

private theorem exists_side_of_three_ortho {a b c : Letter}
    (hab : letterToNat a < letterToNat b) (hbc : letterToNat b < letterToNat c)
    (h1 : peresDotInt a b = 0) (h2 : peresDotInt a c = 0) (h3 : peresDotInt b c = 0) :
    ∃ x : Side, a ∈ sideSet x ∧ b ∈ sideSet x ∧ c ∈ sideSet x := by
  have ha := List.all_eq_true.mp check_three_cliques a (mem_lettersList a)
  have hb_mem : b ∈ lettersList.filter fun d ↦
      decide (letterToNat a < letterToNat d ∧ peresDotInt a d = 0) :=
    List.mem_filter.mpr ⟨mem_lettersList b, decide_eq_true ⟨hab, h1⟩⟩
  have hc_mem : c ∈ (lettersList.filter fun d ↦
      decide (letterToNat a < letterToNat d ∧ peresDotInt a d = 0)).filter fun d ↦
      decide (letterToNat b < letterToNat d ∧ peresDotInt b d = 0) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_lettersList c,
      decide_eq_true ⟨hab.trans hbc, h2⟩⟩, decide_eq_true ⟨hbc, h3⟩⟩
  have hx := List.all_eq_true.mp (List.all_eq_true.mp ha b hb_mem) c hc_mem
  rcases List.any_eq_true.mp hx with ⟨x, _, hxs⟩
  rcases of_decide_eq_true hxs with ⟨hax, hbx, hcx⟩
  exact ⟨x, (mem_sideLetters_iff x a).mp hax, (mem_sideLetters_iff x b).mp hbx,
    (mem_sideLetters_iff x c).mp hcx⟩

/-- Any pairwise orthogonal triple of Peres letters lies on a common side of `Σ`. -/
theorem exists_side_of_finset_card_three_ortho {s : Finset Letter} (hs : s.card = 3)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → peresDotInt a b = 0) :
    ∃ x : Side, s ⊆ sideSet x := by
  let t : Finset (Fin 24) := s.image letterEquiv24
  have ht : t.card = 3 := by
    rw [Finset.card_image_of_injective s letterEquiv24.injective, hs]
  let f : Fin 3 ↪o Fin 24 := t.orderEmbOfFin ht
  let a := letterEquiv24.symm (f 0)
  let b := letterEquiv24.symm (f 1)
  let c := letterEquiv24.symm (f 2)
  have hmem (k : Fin 3) : letterEquiv24.symm (f k) ∈ s := by
    have hfk : f k ∈ t := Finset.orderEmbOfFin_mem t ht k
    rcases Finset.mem_image.mp hfk with ⟨l, hls, hle⟩
    simpa [← hle] using hls
  have ha : a ∈ s := hmem 0
  have hb : b ∈ s := hmem 1
  have hc : c ∈ s := hmem 2
  have hab : letterToNat a < letterToNat b := by
    change (letterEquiv24 a).1 < (letterEquiv24 b).1
    simp only [a, b, Equiv.apply_symm_apply]
    exact f.strictMono (by decide : (0 : Fin 3) < 1)
  have hbc : letterToNat b < letterToNat c := by
    change (letterEquiv24 b).1 < (letterEquiv24 c).1
    simp only [b, c, Equiv.apply_symm_apply]
    exact f.strictMono (by decide : (1 : Fin 3) < 2)
  have hab_ne : a ≠ b := fun h ↦ by rw [h] at hab; exact lt_irrefl _ hab
  have hac_ne : a ≠ c := fun h ↦ by rw [h] at hab; exact not_lt_of_gt hbc hab
  have hbc_ne : b ≠ c := fun h ↦ by rw [h] at hbc; exact lt_irrefl _ hbc
  obtain ⟨x, hax, hbx, hcx⟩ := exists_side_of_three_ortho hab hbc
    (horth a ha b hb hab_ne) (horth a ha c hc hac_ne) (horth b hb c hc hbc_ne)
  refine ⟨x, ?_⟩
  have hsub : ({a, b, c} : Finset Letter) ⊆ s := by
    intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset Letter).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]),
      Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton]
  have heq : ({a, b, c} : Finset Letter) = s :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq]
  intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> assumption

private theorem exists_side_of_finset_card_four_ortho {s : Finset Letter} (hs : s.card = 4)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → peresDotInt a b = 0) :
    ∃ x : Side, s = sideSet x := by
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let t := s.erase d
  have ht3 : t.card = 3 := by rw [Finset.card_erase_of_mem hd, hs]
  obtain ⟨x, htx⟩ := exists_side_of_finset_card_three_ortho ht3
    (fun a ha b hb hab ↦ horth a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
  have hdiff1 : (sideSet x \ t).card = 1 := by
    rw [Finset.card_sdiff_of_subset htx, side_card x, ht3]
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hdiff1
  have hex : e ∈ sideSet x := (Finset.mem_sdiff.mp (he ▸ Finset.mem_singleton_self e)).1
  have henot : e ∉ t := (Finset.mem_sdiff.mp (he ▸ Finset.mem_singleton_self e)).2
  have hde : d = e := by
    have horth_e : ∀ a ∈ t, peresDotInt a e = 0 := fun a ha ↦
      (peresDotInt_eq_zero_iff a e).mpr ⟨fun h ↦ henot (h ▸ ha), x, htx ha, hex⟩
    have horth_d : ∀ a ∈ t, peresDotInt a d = 0 := fun a ha ↦
      horth a (Finset.mem_of_mem_erase ha) d hd (Finset.ne_of_mem_erase ha)
    have hspan_top : Submodule.span ℝ (peresVec '' (sideSet x : Set Letter)) = ⊤ := by
      have hli : LinearIndependent ℝ (fun a : sideSet x ↦ peresVec a.1) := by
        refine linearIndependent_of_pairwise_inner_eq_zero
          (fun a ↦ peresVec_ne_zero a.1) fun a b hab ↦ ?_
        rw [inner_peresVec, (peresDotInt_eq_zero_iff a.1 b.1).mpr
          ⟨fun h ↦ hab (Subtype.ext h), x, a.2, b.2⟩, Int.cast_zero]
      have hfin : Module.finrank ℝ (Submodule.span ℝ (peresVec '' (sideSet x : Set Letter))) = 4 :=
        by
          have hr : peresVec '' (sideSet x : Set Letter) =
              Set.range (fun a : sideSet x ↦ peresVec a.1) := by
            ext v; simp [Set.mem_image, Set.mem_range]
          rw [hr, finrank_span_eq_card hli, Fintype.card_coe, side_card x]
      exact Submodule.eq_top_of_finrank_eq (by rw [hfin, finrank_euclideanSpace_fin])
    have hd_mem : peresVec d ∈ peresRay e := by
      have hdec : peresVec d ∈
          Submodule.span ℝ (peresVec '' (t : Set Letter)) ⊔ peresRay e := by
        have hunion : (t : Set Letter) ∪ {e} = (sideSet x : Set Letter) := by
          ext l
          simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff]
          constructor
          · rintro (hl | rfl)
            · exact htx hl
            · exact hex
          · intro hlx
            by_cases hlt : l ∈ t
            · exact Or.inl hlt
            · exact Or.inr (Finset.mem_singleton.mp (he ▸ Finset.mem_sdiff.mpr ⟨hlx, hlt⟩))
        rw [peresRay_def, ← Set.image_singleton, ← Submodule.span_union, ← Set.image_union,
          hunion, hspan_top]
        exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hdec with ⟨u, hu, v, hv, huv⟩
      have hu0 : u = 0 := by
        have hdu : ⟪u, peresVec d⟫_ℝ = 0 := by
          clear huv hv
          induction hu using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨a, ha, rfl⟩
            rw [inner_peresVec, horth_d a ha, Int.cast_zero]
          | zero => simp
          | add _ _ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
          | smul c _ _ ih => rw [inner_smul_left, conj_trivial, ih, mul_zero]
        have hvu : ⟪u, v⟫_ℝ = 0 := by
          rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
          rw [inner_smul_right]
          have : ⟪u, peresVec e⟫_ℝ = 0 := by
            clear huv hdu hv
            induction hu using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨a, ha, rfl⟩
              rw [inner_peresVec, horth_e a ha, Int.cast_zero]
            | zero => simp
            | add _ _ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
            | smul r _ _ ih => rw [inner_smul_left, conj_trivial, ih, mul_zero]
          rw [this, mul_zero]
        have huu : ⟪u, u⟫_ℝ = 0 := by
          have : ⟪u, u + v⟫_ℝ = 0 := by rw [huv]; exact hdu
          rw [inner_add_right, hvu, add_zero] at this
          exact this
        exact inner_self_eq_zero.mp huu
      rw [← huv, hu0, zero_add]; exact hv
    have hle : peresRay d ≤ peresRay e :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hd_mem
    have heq : peresRay d = peresRay e :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [peresRay_finrank, peresRay_finrank])
    exact peresRay_injective heq
  refine ⟨x, Finset.eq_of_subset_of_card_le ?_ (by rw [side_card x, hs])⟩
  intro a ha
  by_cases had : a = d
  · subst had; exact hde ▸ hex
  · exact htx (Finset.mem_erase.mpr ⟨had, ha⟩)

/-- The 24 frames in `peresBases` are precisely `Set.range peresBasis`. -/
theorem peresBases_eq_range_peresBasis : peresBases = Set.range peresBasis := by
  rw [peresBases_eq_pairwise_ortho_ncard_four]
  ext E
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨hsub, horth, hcard⟩
    classical
    let s : Finset Letter := Finset.univ.filter fun a : Letter ↦ peresRay a ∈ E
    have hE_eq : E = peresRay '' (s : Set Letter) := by
      ext K
      simp only [Set.mem_image, Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hK ↦ ?_, fun ⟨a, ha, h⟩ ↦ h ▸ ha⟩
      obtain ⟨a, rfl⟩ := range_peresRay_eq_peresSpecRays.symm ▸ hsub hK
      exact ⟨a, hK, rfl⟩
    have hs4 : s.card = 4 := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ peresRay_injective, ← hE_eq,
        hcard]
    have hs_orth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → peresDotInt a b = 0 := fun a ha b hb hab ↦ by
      have haE : peresRay a ∈ E := (Finset.mem_filter.mp ha).2
      have hbE : peresRay b ∈ E := (Finset.mem_filter.mp hb).2
      exact (peresRay_isOrtho_iff_dotInt a b).mp
        (horth haE hbE fun h ↦ hab (peresRay_injective h))
    obtain ⟨x, hx⟩ := exists_side_of_finset_card_four_ortho hs4 hs_orth
    exact ⟨x, by rw [peresBasis_def, ← hx, ← hE_eq]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_, peresBasis_ncard x⟩
    · rintro _ ⟨a, _, rfl⟩
      rw [← range_peresRay_eq_peresSpecRays]; exact ⟨a, rfl⟩
    · rintro _ ⟨a, hax, rfl⟩ _ ⟨b, hbx, rfl⟩ hab
      exact (peresRay_orthogonal_iff a b).mpr ⟨fun h ↦ hab (h ▸ rfl), x, hax, hbx⟩

/-- There are exactly 24 orthogonal four-ray bases in `peresSpecRays`. -/
theorem peresBases_ncard : peresBases.ncard = 24 := by
  rw [peresBases_eq_range_peresBasis, Set.ncard_range_of_injective peresBasis_injective,
    Nat.card_eq_fintype_card, side_fintype_card]

/-- Each ray in `peresSpecRays` belongs to exactly 4 orthogonal bases in `peresBases`. -/
theorem peresSpecRays_ncard_bases_containing {K : Submodule ℝ (EuclideanSpace ℝ (Fin 4))}
    (hK : K ∈ peresSpecRays) : ({E ∈ peresBases | K ∈ E}).ncard = 4 := by
  obtain ⟨a, rfl⟩ := range_peresRay_eq_peresSpecRays.symm ▸ hK
  have heq : {E ∈ peresBases | peresRay a ∈ E} =
      peresBasis '' ((Finset.univ.filter fun x : Side ↦ a ∈ sideSet x : Finset Side) : Set Side) :=
    by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, peresBases_eq_range_peresBasis, Set.mem_range]
      constructor
      · rintro ⟨⟨x, rfl⟩, haE⟩
        exact ⟨x, (peresRay_mem_peresBasis_iff x a).mp haE, rfl⟩
      · rintro ⟨x, hax, rfl⟩
        exact ⟨⟨x, rfl⟩, (peresRay_mem_peresBasis_iff x a).mpr hax⟩
  rw [heq, Set.ncard_image_of_injective _ peresBasis_injective, Set.ncard_coe_finset,
    card_sides_containing a]

/-- Any two distinct orthogonal bases in `peresBases` share 0, 1, or 2 rays. -/
theorem peresBases_inter_ncard_mem {E₁ E₂ : Set (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))}
    (h₁ : E₁ ∈ peresBases) (h₂ : E₂ ∈ peresBases) (hne : E₁ ≠ E₂) :
    (E₁ ∩ E₂).ncard ∈ ({0, 1, 2} : Set ℕ) := by
  obtain ⟨x, rfl⟩ := peresBases_eq_range_peresBasis ▸ h₁
  obtain ⟨y, rfl⟩ := peresBases_eq_range_peresBasis ▸ h₂
  have hxy : x ≠ y := fun h ↦ hne (h ▸ rfl)
  rw [peresBasis_def, peresBasis_def, ← Set.image_inter peresRay_injective,
    ← Finset.coe_inter, Set.ncard_image_of_injective _ peresRay_injective, Set.ncard_coe_finset]
  simpa using card_inter_sides_mem hxy

/-- Canonical bijection between `Letter` and the 24 Peres rays `peresSpecRays`. -/
noncomputable def peresRayEquiv : Letter ≃ peresSpecRays :=
  Equiv.ofBijective (fun a ↦ ⟨peresRay a, range_peresRay_eq_peresSpecRays ▸ ⟨a, rfl⟩⟩)
    ⟨fun _ _ h ↦ peresRay_injective (congrArg Subtype.val h),
     fun ⟨_, hK⟩ ↦ let ⟨a, ha⟩ := range_peresRay_eq_peresSpecRays.symm ▸ hK
       ⟨a, Subtype.ext ha⟩⟩

/-- Canonical bijection between `Side` and the 24 orthogonal Peres bases `peresBases`. -/
noncomputable def peresBasisEquiv : Side ≃ peresBases :=
  Equiv.ofBijective (fun x ↦ ⟨peresBasis x, peresBases_eq_range_peresBasis.symm ▸ ⟨x, rfl⟩⟩)
    ⟨fun _ _ h ↦ peresBasis_injective (congrArg Subtype.val h),
     fun ⟨_, hE⟩ ↦ let ⟨x, hx⟩ := peresBases_eq_range_peresBasis ▸ hE
       ⟨x, Subtype.ext hx⟩⟩

/-- Value of `peresRayEquiv`. -/
@[simp, grind =]
theorem peresRayEquiv_apply (a : Letter) :
    (peresRayEquiv a : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) = peresRay a := by rfl

/-- Value of `peresBasisEquiv`. -/
@[simp, grind =]
theorem peresBasisEquiv_apply (x : Side) :
    (peresBasisEquiv x : Set (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))) = peresBasis x := by rfl

/-- Exact bipartite incidence isomorphism `(Letter, Side) ↔ (peresSpecRays, peresBases)`
(`rem:peres`, `app:v140-certificate` item 9). -/
theorem peres_incidence_iso (a : Letter) (x : Side) :
    a ∈ sideSet x ↔
      (peresRayEquiv a : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) ∈
        (peresBasisEquiv x : Set (Submodule ℝ (EuclideanSpace ℝ (Fin 4)))) :=
  (peresRay_mem_peresBasis_iff x a).symm

end PeresRaysAndBases

end Papers.arxiv_2608_09262
