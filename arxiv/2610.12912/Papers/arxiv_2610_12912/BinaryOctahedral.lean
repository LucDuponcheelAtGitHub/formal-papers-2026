module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import Papers.arxiv_2610_12912.Examples

import Mathlib.NumberTheory.Real.Irrational

/-!
# First Moment of the Binary Octahedral Group (`2O`, GAP ID `(48, 28)`)

Formalization of the binary octahedral group first-moment evaluation and group statistics in
Section 8 of Amit et al., *Product and Quotient Set Dominance in Finite Groups*
(`arXiv:2610.12912v1`), directly on the canonical unit-quaternion carrier
`Quaternion.binaryOctahedralSubgroup`, under standard Lean axioms:

1. **Group statistics of `Quaternion.binaryOctahedralSubgroup`**:
   exact center size `centerCard Quaternion.binaryOctahedralSubgroup = 2` (`{1, -1}`) and unique
   involution `involutionCount Quaternion.binaryOctahedralSubgroup = 1` (`-1`).
2. **Exact first-moment evaluation (`GAP ID (48, 28)`)**:
   explicit decomposition of `Quaternion.binaryOctahedralSubgroup` into its `8` conjugacy classes
   (sizes `1, 1, 8, 6, 12, 8, 6, 6` of element orders `1, 2, 3, 4, 4, 6, 8, 8`) via
   `momentSum_one_eq_sum_conjClasses_rep`, proving
   `momentSum Quaternion.binaryOctahedralSubgroup 1 = 70093671264 > 0`.

## Main declarations

- `centerCard_binaryOctahedralSubgroup`
- `involutionCount_binaryOctahedralSubgroup`
- `momentSum_one_binaryOctahedralSubgroup`
- `momentSum_one_binaryOctahedralSubgroup_pos`

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`):
- Section 8 (`lines 1248–1250`): `centerCard_binaryOctahedralSubgroup`,
  `involutionCount_binaryOctahedralSubgroup`, `momentSum_one_binaryOctahedralSubgroup`,
  `momentSum_one_binaryOctahedralSubgroup_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_12912

open scoped Finset Quaternion

section BinaryOctahedralArithmetic

private abbrev QuatTup := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

private noncomputable def zVal (z : ℤ × ℤ) : ℝ :=
  ((z.1 : ℝ) + (z.2 : ℝ) * Real.sqrt 2) / 2

private noncomputable def quatOfTup (t : QuatTup) : ℍ[ℝ] :=
  ⟨zVal t.1, zVal t.2.1, zVal t.2.2.1, zVal t.2.2.2⟩

private def zAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
private def zSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
private def zNeg (x : ℤ × ℤ) : ℤ × ℤ := (-x.1, -x.2)
private def zScale2 (x : ℤ × ℤ) : ℤ × ℤ := (2 * x.1, 2 * x.2)
private def zDiv2 (x : ℤ × ℤ) : ℤ × ℤ := (x.1 / 2, x.2 / 2)
private def zRawMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def qScale2 (t : QuatTup) : QuatTup :=
  (zScale2 t.1, zScale2 t.2.1, zScale2 t.2.2.1, zScale2 t.2.2.2)

private def qInv (t : QuatTup) : QuatTup :=
  (t.1, zNeg t.2.1, zNeg t.2.2.1, zNeg t.2.2.2)

private def qMulRaw (a b : QuatTup) : QuatTup :=
  (zSub (zSub (zSub (zRawMul a.1 b.1) (zRawMul a.2.1 b.2.1)) (zRawMul a.2.2.1 b.2.2.1))
      (zRawMul a.2.2.2 b.2.2.2),
   zAdd (zAdd (zRawMul a.1 b.2.1) (zRawMul a.2.1 b.1))
      (zSub (zRawMul a.2.2.1 b.2.2.2) (zRawMul a.2.2.2 b.2.2.1)),
   zAdd (zSub (zRawMul a.1 b.2.2.1) (zRawMul a.2.1 b.2.2.2))
      (zAdd (zRawMul a.2.2.1 b.1) (zRawMul a.2.2.2 b.2.1)),
   zAdd (zSub (zAdd (zRawMul a.1 b.2.2.2) (zRawMul a.2.1 b.2.2.1)) (zRawMul a.2.2.1 b.2.1))
      (zRawMul a.2.2.2 b.1))

private def qMul (a b : QuatTup) : QuatTup :=
  let r := qMulRaw a b
  (zDiv2 r.1, zDiv2 r.2.1, zDiv2 r.2.2.1, zDiv2 r.2.2.2)

private def tOne : QuatTup := ((2, 0), (0, 0), (0, 0), (0, 0))
private def tGen1 : QuatTup := ((0, 1), (0, 1), (0, 0), (0, 0))
private def tGen2 : QuatTup := ((1, 0), (1, 0), (1, 0), (1, 0))

private def qPow (t : QuatTup) : ℕ → QuatTup
  | 0 => tOne
  | m + 1 => qMul (qPow t m) t

private lemma zVal_zAdd (x y : ℤ × ℤ) : zVal (zAdd x y) = zVal x + zVal y := by
  simp only [zVal, zAdd, Int.cast_add]; ring

private lemma zVal_zSub (x y : ℤ × ℤ) : zVal (zSub x y) = zVal x - zVal y := by
  simp only [zVal, zSub, Int.cast_sub]; ring

private lemma zVal_zNeg (x : ℤ × ℤ) : zVal (zNeg x) = -zVal x := by
  simp only [zVal, zNeg, Int.cast_neg]; ring

private lemma zVal_zScale2 (x : ℤ × ℤ) : zVal (zScale2 x) = 2 * zVal x := by
  simp only [zVal, zScale2, Int.cast_mul, Int.cast_ofNat]; ring

private lemma zVal_zRawMul (x y : ℤ × ℤ) : zVal (zRawMul x y) = 2 * (zVal x * zVal y) := by
  simp only [zVal, zRawMul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

private lemma quatOfTup_tOne : quatOfTup tOne = 1 := by
  ext <;> simp [quatOfTup, zVal, tOne]

private lemma quatOfTup_qInv (t : QuatTup) : quatOfTup (qInv t) = star (quatOfTup t) := by
  ext <;> simp [quatOfTup, qInv, zVal_zNeg]

private lemma quatOfTup_mul_of_scale2 {a b c : QuatTup} (h : qScale2 c = qMulRaw a b) :
    quatOfTup c = quatOfTup a * quatOfTup b := by
  have h1 := congrArg (fun u : QuatTup ↦ zVal u.1) h
  have h2 := congrArg (fun u : QuatTup ↦ zVal u.2.1) h
  have h3 := congrArg (fun u : QuatTup ↦ zVal u.2.2.1) h
  have h4 := congrArg (fun u : QuatTup ↦ zVal u.2.2.2) h
  simp only [qScale2, qMulRaw, zVal_zScale2, zVal_zAdd, zVal_zSub, zVal_zRawMul] at h1 h2 h3 h4
  ext
  · simp only [quatOfTup, Quaternion.re_mul]; linarith
  · simp only [quatOfTup, Quaternion.imI_mul]; linarith
  · simp only [quatOfTup, Quaternion.imJ_mul]; linarith
  · simp only [quatOfTup, Quaternion.imK_mul]; linarith

private lemma zVal_inj : Function.Injective zVal := fun x y h ↦ by
  simp only [zVal] at h
  have hlin : (x.1 - y.1 : ℝ) + (x.2 - y.2 : ℝ) * Real.sqrt 2 = 0 := by linarith
  have hq : x.2 = y.2 := by
    by_contra hne
    have hnz : (x.2 - y.2 : ℝ) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hne)
    refine irrational_sqrt_two ⟨(y.1 - x.1 : ℚ) / (x.2 - y.2 : ℚ), ?_⟩
    push_cast
    exact (eq_div_of_mul_eq hnz (by linarith)).symm
  refine Prod.ext ?_ hq
  rw [hq, sub_self, zero_mul, add_zero, sub_eq_zero] at hlin
  exact Int.cast_injective hlin

private lemma quatOfTup_inj : Function.Injective quatOfTup := by
  rintro ⟨a₁, a₂, a₃, a₄⟩ ⟨b₁, b₂, b₃, b₄⟩ h
  exact Prod.ext (zVal_inj (congrArg QuaternionAlgebra.re h))
    (Prod.ext (zVal_inj (congrArg QuaternionAlgebra.imI h))
      (Prod.ext (zVal_inj (congrArg QuaternionAlgebra.imJ h))
        (zVal_inj (congrArg QuaternionAlgebra.imK h))))

end BinaryOctahedralArithmetic

section GeneratorsAndSpanningTree

private lemma unitI_mem_binaryTetrahedral :
    Quaternion.unitI ∈ Quaternion.binaryTetrahedralSubgroup := by
  have heq : Quaternion.binaryDihedralUnitaryRotation 2 = Quaternion.unitI := by
    apply Subtype.ext; ext <;> simp
  exact Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
    (heq ▸ Quaternion.binaryDihedralUnitaryRotation_mem 2)

private lemma unitJ_mem_binaryTetrahedral :
    Quaternion.unitJ ∈ Quaternion.binaryTetrahedralSubgroup :=
  Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
    (Quaternion.unitJ_mem_binaryDihedralUnitarySubgroup 2)

private lemma unitK_mem_binaryTetrahedral :
    Quaternion.unitK ∈ Quaternion.binaryTetrahedralSubgroup := by
  have heq : Quaternion.unitI * Quaternion.unitJ = Quaternion.unitK := by
    apply Subtype.ext; ext <;> simp
  exact heq ▸ mul_mem unitI_mem_binaryTetrahedral unitJ_mem_binaryTetrahedral

private lemma re_mem_of_binaryTetrahedral (h : Quaternion.binaryTetrahedralSubgroup) :
    (h.1 : ℍ[ℝ]).re ∈ ({1, -1, 0, 1 / 2, -1 / 2} : Set ℝ) := by
  classical
  by_contra hnot
  let f : ℝ → ℕ := fun r ↦ if r = (h.1 : ℍ[ℝ]).re then 1 else 0
  have hsum := Quaternion.sum_binaryTetrahedralSubgroup_re f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  obtain ⟨h1, hm1, h0, hh, hmh⟩ := hnot
  have hne_ite : ∀ r : ℝ, (h.1 : ℍ[ℝ]).re ≠ r → f r = 0 :=
    fun r hr ↦ ite_eq_right_iff.mpr fun heq ↦ (hr heq.symm).elim
  have hrhs : f 1 + f (-1) + 6 • f 0 + 8 • f (1 / 2) + 8 • f (-1 / 2) = 0 := by
    rw [hne_ite 1 h1, hne_ite (-1) hm1, hne_ite 0 h0, hne_ite (1 / 2) hh, hne_ite (-1 / 2) hmh]
    rfl
  have hlhs : 1 ≤ ∑ g : Quaternion.binaryTetrahedralSubgroup, f ((g.1 : ℍ[ℝ]).re) := by
    have hle := Finset.single_le_sum (f := fun g : Quaternion.binaryTetrahedralSubgroup ↦
      f ((g.1 : ℍ[ℝ]).re)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h)
    simpa [f] using hle
  omega

private noncomputable def hurwitzGenUnitary : unitary ℍ[ℝ] :=
  ⟨⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩, (Quaternion.mem_unitary_iff_normSq_eq_one _).mpr
    (by rw [Quaternion.normSq_def']; norm_num)⟩

private lemma hurwitzGenUnitary_mem_binaryOctahedralSubgroup :
    hurwitzGenUnitary ∈ Quaternion.binaryOctahedralSubgroup := by
  classical
  have hex : ∃ g : Quaternion.binaryTetrahedralSubgroup, (g.1 : ℍ[ℝ]).re = 1 / 2 := by
    let f : ℝ → ℕ := fun r ↦ if r = 1 / 2 then 1 else 0
    have hsum := Quaternion.sum_binaryTetrahedralSubgroup_re f
    have hpos : ∑ g : Quaternion.binaryTetrahedralSubgroup, f ((g.1 : ℍ[ℝ]).re) ≠ 0 := by
      rw [hsum]; simp [f]
    obtain ⟨g, _, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
    refine ⟨g, ?_⟩
    by_contra hne
    exact hg (ite_eq_right_iff.mpr fun heq ↦ (hne heq).elim)
  obtain ⟨g, hgre⟩ := hex
  let b := (g.1 : ℍ[ℝ]).imI
  let c := (g.1 : ℍ[ℝ]).imJ
  let d := (g.1 : ℍ[ℝ]).imK
  have hb_mem : b ∈ ({1, -1, 0, 1 / 2, -1 / 2} : Set ℝ) := by
    have hmem := re_mem_of_binaryTetrahedral
      ⟨Quaternion.unitI⁻¹ * g.1, mul_mem (inv_mem unitI_mem_binaryTetrahedral) g.2⟩
    have hre : ((Quaternion.unitI⁻¹ * g.1 : unitary ℍ[ℝ]) : ℍ[ℝ]).re = b := by
      rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]; simp [b]
    rwa [hre] at hmem
  have hc_mem : c ∈ ({1, -1, 0, 1 / 2, -1 / 2} : Set ℝ) := by
    have hmem := re_mem_of_binaryTetrahedral
      ⟨Quaternion.unitJ⁻¹ * g.1, mul_mem (inv_mem unitJ_mem_binaryTetrahedral) g.2⟩
    have hre : ((Quaternion.unitJ⁻¹ * g.1 : unitary ℍ[ℝ]) : ℍ[ℝ]).re = c := by
      rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]; simp [c]
    rwa [hre] at hmem
  have hd_mem : d ∈ ({1, -1, 0, 1 / 2, -1 / 2} : Set ℝ) := by
    have hmem := re_mem_of_binaryTetrahedral
      ⟨Quaternion.unitK⁻¹ * g.1, mul_mem (inv_mem unitK_mem_binaryTetrahedral) g.2⟩
    have hre : ((Quaternion.unitK⁻¹ * g.1 : unitary ℍ[ℝ]) : ℍ[ℝ]).re = d := by
      rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]; simp [d]
    rwa [hre] at hmem
  have hnorm : (1 / 2 : ℝ) * (1 / 2) + b * b + c * c + d * d = 1 := by
    have hn := (Quaternion.mem_unitary_iff_normSq_eq_one (g.1 : ℍ[ℝ])).mp g.1.2
    rw [Quaternion.normSq_def', hgre] at hn
    linarith
  have hsq : ∀ r ∈ ({1, -1, 0, 1 / 2, -1 / 2} : Set ℝ),
      r * r = 1 ∨ r * r = 0 ∨ r * r = 1 / 4 := by
    rintro r (rfl | rfl | rfl | rfl | rfl) <;> norm_num
  have hb2 : b * b = 1 / 4 := by
    rcases hsq b hb_mem with hb' | hb' | hb' <;> rcases hsq c hc_mem with hc' | hc' | hc' <;>
      rcases hsq d hd_mem with hd' | hd' | hd' <;> linarith
  have hc2 : c * c = 1 / 4 := by
    rcases hsq c hc_mem with hc' | hc' | hc' <;> rcases hsq d hd_mem with hd' | hd' | hd' <;>
      linarith
  have hd2 : d * d = 1 / 4 := by linarith
  have hpm : ∀ r : ℝ, r * r = 1 / 4 → r = 1 / 2 ∨ r = -1 / 2 := fun r hr ↦
    (mul_eq_zero.mp (show (r - 1 / 2) * (r + 1 / 2) = 0 by linarith)).imp
      (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hg_coe : (g.1 : ℍ[ℝ]) = ⟨1 / 2, b, c, d⟩ := by ext <;> first | exact hgre | rfl
  have hgO : g.1 ∈ Quaternion.binaryOctahedralSubgroup :=
    Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup g.2
  have hiO : Quaternion.unitI ∈ Quaternion.binaryOctahedralSubgroup :=
    Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup unitI_mem_binaryTetrahedral
  have hjO : Quaternion.unitJ ∈ Quaternion.binaryOctahedralSubgroup :=
    Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup unitJ_mem_binaryTetrahedral
  have hkO : Quaternion.unitK ∈ Quaternion.binaryOctahedralSubgroup :=
    Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup unitK_mem_binaryTetrahedral
  have hsO : Quaternion.octahedralGen ∈ Quaternion.binaryOctahedralSubgroup :=
    Quaternion.octahedralGen_mem_binaryOctahedralSubgroup
  have hconj_s : ∀ u : unitary ℍ[ℝ], u ∈ Quaternion.binaryOctahedralSubgroup →
      ((Quaternion.octahedralGen * u * Quaternion.octahedralGen⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ⟨(u : ℍ[ℝ]).re, (u : ℍ[ℝ]).imI, -(u : ℍ[ℝ]).imK, (u : ℍ[ℝ]).imJ⟩ := fun u _ ↦ by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    ext <;> simp only [Quaternion.coe_octahedralGen, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star] <;> ring_nf <;>
      rw [Real.sq_sqrt (by norm_num)] <;> ring
  have hconj_i : ∀ u : unitary ℍ[ℝ],
      ((Quaternion.unitI * u * Quaternion.unitI⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ⟨(u : ℍ[ℝ]).re, (u : ℍ[ℝ]).imI, -(u : ℍ[ℝ]).imJ, -(u : ℍ[ℝ]).imK⟩ := fun u ↦ by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    ext <;> simp
  have hconj_j : ∀ u : unitary ℍ[ℝ],
      ((Quaternion.unitJ * u * Quaternion.unitJ⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ⟨(u : ℍ[ℝ]).re, -(u : ℍ[ℝ]).imI, (u : ℍ[ℝ]).imJ, -(u : ℍ[ℝ]).imK⟩ := fun u ↦ by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    ext <;> simp
  have hconj_k : ∀ u : unitary ℍ[ℝ],
      ((Quaternion.unitK * u * Quaternion.unitK⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ⟨(u : ℍ[ℝ]).re, -(u : ℍ[ℝ]).imI, -(u : ℍ[ℝ]).imJ, (u : ℍ[ℝ]).imK⟩ := fun u ↦ by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    ext <;> simp
  rcases hpm b hb2 with hb | hb <;> rcases hpm c hc2 with hc | hc <;>
    rcases hpm d hd2 with hd | hd
  · convert hgO using 1; apply Subtype.ext; rw [hg_coe, hb, hc, hd]; rfl
  · convert mul_mem (mul_mem hsO hgO) (inv_mem hsO) using 1
    apply Subtype.ext; rw [hconj_s g.1 hgO, hg_coe, hb, hc, hd]
    dsimp only [hurwitzGenUnitary]; ext <;> norm_num
  · convert mul_mem (mul_mem hiO (mul_mem (mul_mem hsO hgO) (inv_mem hsO))) (inv_mem hiO) using 1
    apply Subtype.ext; rw [hconj_i, hconj_s g.1 hgO, hg_coe, hb, hc, hd]
    dsimp only [hurwitzGenUnitary]; ext <;> norm_num
  · convert mul_mem (mul_mem hiO hgO) (inv_mem hiO) using 1
    apply Subtype.ext; rw [hconj_i, hg_coe, hb, hc, hd]
    dsimp only [hurwitzGenUnitary]; ext <;> norm_num
  · convert mul_mem (mul_mem hkO (mul_mem (mul_mem hsO hgO) (inv_mem hsO))) (inv_mem hkO) using 1
    apply Subtype.ext; rw [hconj_k, hconj_s g.1 hgO, hg_coe, hb, hc, hd]
    dsimp only [hurwitzGenUnitary]; ext <;> norm_num
  · convert mul_mem (mul_mem hjO hgO) (inv_mem hjO) using 1
    apply Subtype.ext; rw [hconj_j, hg_coe, hb, hc, hd]
    dsimp only [hurwitzGenUnitary]; ext <;> norm_num
  · convert mul_mem (mul_mem hkO hgO) (inv_mem hkO) using 1
    apply Subtype.ext; rw [hconj_k, hg_coe, hb, hc, hd]
    dsimp only [hurwitzGenUnitary]; ext <;> norm_num
  · convert mul_mem (mul_mem hjO (mul_mem (mul_mem hsO hgO) (inv_mem hsO))) (inv_mem hjO) using 1
    apply Subtype.ext; rw [hconj_j, hconj_s g.1 hgO, hg_coe, hb, hc, hd]
    dsimp only [hurwitzGenUnitary]; ext <;> norm_num

private noncomputable def boGen1 : Quaternion.binaryOctahedralSubgroup :=
  ⟨Quaternion.octahedralGen, Quaternion.octahedralGen_mem_binaryOctahedralSubgroup⟩

private noncomputable def boGen2 : Quaternion.binaryOctahedralSubgroup :=
  ⟨hurwitzGenUnitary, hurwitzGenUnitary_mem_binaryOctahedralSubgroup⟩

private lemma boGen1_quat : ((boGen1.1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = quatOfTup tGen1 := by
  ext <;> simp [boGen1, quatOfTup, zVal, tGen1]

private lemma boGen2_quat : ((boGen2.1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = quatOfTup tGen2 := by
  ext <;> simp [boGen2, hurwitzGenUnitary, quatOfTup, zVal, tGen2]

private def boData : Vector QuatTup 48 := #v[
  ((2, 0), (0, 0), (0, 0), (0, 0)), ((0, 1), (0, 1), (0, 0), (0, 0)),
  ((1, 0), (1, 0), (1, 0), (1, 0)), ((0, 0), (2, 0), (0, 0), (0, 0)),
  ((0, 0), (0, 1), (0, 0), (0, 1)), ((0, 0), (0, 1), (0, 1), (0, 0)),
  ((-1, 0), (1, 0), (1, 0), (1, 0)), ((0, -1), (0, 1), (0, 0), (0, 0)),
  ((-1, 0), (1, 0), (-1, 0), (1, 0)), ((0, -1), (0, 0), (0, 0), (0, 1)),
  ((-1, 0), (1, 0), (1, 0), (-1, 0)), ((0, -1), (0, 0), (0, 1), (0, 0)),
  ((-2, 0), (0, 0), (0, 0), (0, 0)), ((0, -1), (0, 0), (0, -1), (0, 0)),
  ((-1, 0), (-1, 0), (-1, 0), (1, 0)), ((-1, 0), (-1, 0), (1, 0), (1, 0)),
  ((0, -1), (0, -1), (0, 0), (0, 0)), ((0, -1), (0, 0), (0, 0), (0, -1)),
  ((-1, 0), (1, 0), (-1, 0), (-1, 0)), ((-1, 0), (-1, 0), (1, 0), (-1, 0)),
  ((-1, 0), (-1, 0), (-1, 0), (-1, 0)), ((0, 0), (0, -1), (0, -1), (0, 0)),
  ((0, 0), (0, -1), (0, 0), (0, 1)), ((0, 0), (-2, 0), (0, 0), (0, 0)),
  ((0, 0), (0, -1), (0, 1), (0, 0)), ((0, 0), (0, -1), (0, 0), (0, -1)),
  ((0, 0), (0, 0), (0, -1), (0, -1)), ((0, 0), (0, 0), (-2, 0), (0, 0)),
  ((0, 0), (0, 0), (0, 0), (-2, 0)), ((1, 0), (-1, 0), (-1, 0), (-1, 0)),
  ((1, 0), (-1, 0), (-1, 0), (1, 0)), ((0, 1), (0, -1), (0, 0), (0, 0)),
  ((1, 0), (-1, 0), (1, 0), (1, 0)), ((1, 0), (-1, 0), (1, 0), (-1, 0)),
  ((0, 0), (0, 0), (0, 1), (0, -1)), ((0, 1), (0, 0), (0, 0), (0, -1)),
  ((0, 1), (0, 0), (0, -1), (0, 0)), ((0, 0), (0, 0), (0, -1), (0, 1)),
  ((1, 0), (1, 0), (-1, 0), (-1, 0)), ((0, 1), (0, 0), (0, 0), (0, 1)),
  ((0, 1), (0, 0), (0, 1), (0, 0)), ((0, 0), (0, 0), (2, 0), (0, 0)),
  ((1, 0), (1, 0), (1, 0), (-1, 0)), ((0, 0), (0, 1), (0, 0), (0, -1)),
  ((1, 0), (1, 0), (-1, 0), (1, 0)), ((0, 0), (0, 0), (0, 0), (2, 0)),
  ((0, 0), (0, 1), (0, -1), (0, 0)), ((0, 0), (0, 0), (0, 1), (0, 1))]

private def boParent : Vector (ℕ × Bool) 48 := #v[
  (0, true), (0, true), (0, false), (1, true), (1, false), (2, true), (2, false), (3, true),
  (3, false), (4, false), (5, true), (6, true), (6, false), (7, false), (8, false), (9, true),
  (9, false), (10, true), (10, false), (11, true), (12, false), (13, false), (14, true),
  (14, false), (15, true), (16, false), (17, false), (18, false), (19, false), (20, false),
  (21, true), (21, false), (22, true), (23, false), (24, false), (25, false), (26, false),
  (27, true), (28, false), (30, true), (31, false), (32, false), (33, false), (34, false),
  (36, true), (37, true), (38, true), (39, false)]

private def boHashArr : Array (Fin 48) := #[
  0, 25, 0, 43, 19, 0, 0, 0, 6, 40, 18, 9, 16, 0, 7, 17, 14, 0, 0, 0, 47, 24, 33, 5, 34, 0, 2,
  0, 38, 0, 41, 0, 28, 0, 30, 11, 3, 0, 23, 36, 10, 0, 45, 0, 27, 0, 15, 0, 20, 0, 37, 21, 8,
  46, 26, 0, 12, 0, 42, 39, 31, 0, 1, 35, 32, 13, 29, 0, 0, 0, 44, 22, 0, 4]

private def boClassOf : Vector (Fin 8) 48 := #v[
  0, 6, 5, 3, 4, 4, 2, 7, 2, 7, 2, 7, 1, 7, 2, 2, 7, 7, 2, 2, 2, 4, 4, 3,
  4, 4, 4, 3, 3, 5, 5, 6, 5, 5, 4, 6, 6, 4, 5, 6, 6, 3, 5, 4, 5, 3, 4, 4]

private def boRepIdx : Vector (Fin 48) 8 := #v[0, 12, 6, 3, 4, 2, 1, 7]

private def boConjWit : Vector (Fin 48) 48 := #v[
  0, 0, 0, 0, 0, 2, 0, 0, 1, 4, 5, 2, 0, 8, 15, 11, 26, 13, 3, 10, 22, 15, 11, 26,
  10, 22, 14, 8, 13, 22, 15, 26, 11, 10, 5, 13, 8, 9, 3, 4, 2, 2, 5, 3, 1, 4, 1, 6]

private def boIdxT (t : QuatTup) : Fin 48 :=
  let h : ℤ := 9 * t.1.1 + 24 * t.1.2 + 18 * t.2.1.1 + 38 * t.2.1.2 +
    15 * t.2.2.1.1 + 59 * t.2.2.1.2 + 58 * t.2.2.2.1 + 35 * t.2.2.2.2
  boHashArr.getD (h % 74).toNat 0

private noncomputable def boEltAux (n : ℕ) (hn : n < 48) :
    Quaternion.binaryOctahedralSubgroup :=
  match n with
  | 0 => 1
  | n + 1 =>
    let step := boParent.get ⟨n + 1, hn⟩
    if hp : step.1 < n + 1 then
      boEltAux step.1 (Nat.lt_trans hp hn) * (if step.2 then boGen1 else boGen2)
    else 1
termination_by n
decreasing_by exact hp

private noncomputable def boElt (i : Fin 48) : Quaternion.binaryOctahedralSubgroup :=
  boEltAux i.val i.isLt

private lemma boElt_zero : boElt 0 = 1 := by
  change boEltAux 0 _ = 1; rw [boEltAux]

private lemma boParent_spec (i : Fin 48) :
    i.val = 0 ∨ ∃ hp : (boParent.get i).1 < i.val,
      qScale2 (boData.get i) =
        qMulRaw (boData.get ⟨(boParent.get i).1, Nat.lt_trans hp i.isLt⟩)
          (if (boParent.get i).2 then tGen1 else tGen2) := by
  revert i; decide

private lemma boEltAux_quat : ∀ (n : ℕ) (hn : n < 48),
    (((boEltAux n hn).1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = quatOfTup (boData.get ⟨n, hn⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | n
    · have h0 : boEltAux 0 hn = 1 := by rw [boEltAux]
      rw [h0]; exact quatOfTup_tOne.symm
    · rcases boParent_spec ⟨n + 1, hn⟩ with h0 | ⟨hp, hraw⟩
      · simp at h0
      · have hstep : ((((if (boParent.get ⟨n + 1, hn⟩).2 then boGen1 else boGen2).1 :
            unitary ℍ[ℝ]) : ℍ[ℝ])) =
            quatOfTup (if (boParent.get ⟨n + 1, hn⟩).2 then tGen1 else tGen2) := by
          cases (boParent.get ⟨n + 1, hn⟩).2
          · exact boGen2_quat
          · exact boGen1_quat
        have heq_aux : boEltAux (n + 1) hn =
            boEltAux (boParent.get ⟨n + 1, hn⟩).1 (Nat.lt_trans hp hn) *
              (if (boParent.get ⟨n + 1, hn⟩).2 then boGen1 else boGen2) := by
          rw [boEltAux]; simp only [hp, ↓reduceDIte]
        rw [heq_aux, Subgroup.coe_mul, Submonoid.coe_mul, ih _ hp (Nat.lt_trans hp hn), hstep,
          ← quatOfTup_mul_of_scale2 hraw]

private lemma boElt_quat (i : Fin 48) :
    (((boElt i).1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = quatOfTup (boData.get i) :=
  boEltAux_quat i.val i.isLt

private lemma boIdxT_boData (i : Fin 48) : boIdxT (boData.get i) = i := by
  revert i; decide

private lemma boElt_inj : Function.Injective boElt := fun i j h ↦ by
  have hq := congrArg (fun x : Quaternion.binaryOctahedralSubgroup ↦ ((x.1 : unitary ℍ[ℝ]) : ℍ[ℝ]))
    h
  rw [boElt_quat, boElt_quat] at hq
  have hi := congrArg boIdxT (quatOfTup_inj hq)
  rwa [boIdxT_boData, boIdxT_boData] at hi

private noncomputable def boEquiv : Fin 48 ≃ Quaternion.binaryOctahedralSubgroup :=
  Equiv.ofBijective boElt ((Nat.bijective_iff_injective_and_card boElt).mpr
    ⟨boElt_inj, by rw [Nat.card_eq_fintype_card, Fintype.card_fin,
      Quaternion.natCard_binaryOctahedralSubgroup]⟩)

private lemma boEquiv_quat (i : Fin 48) :
    (((boEquiv i).1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = quatOfTup (boData.get i) :=
  boElt_quat i

private lemma boEquiv_ext {x y : Quaternion.binaryOctahedralSubgroup}
    (h : ((x.1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = ((y.1 : unitary ℍ[ℝ]) : ℍ[ℝ])) : x = y :=
  Subtype.ext (Subtype.ext h)

private lemma boEquiv_inv_quat (i : Fin 48) :
    ((((boEquiv i)⁻¹).1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = quatOfTup (qInv (boData.get i)) := by
  rw [Subgroup.coe_inv, ← Unitary.star_eq_inv, Unitary.coe_star, boEquiv_quat, quatOfTup_qInv]

private lemma boEltAux_mem_closure : ∀ (n : ℕ) (hn : n < 48),
    boEltAux n hn ∈ Subgroup.closure ({boGen1, boGen2} : Set Quaternion.binaryOctahedralSubgroup) :=
  fun n ↦ by
  let S := Subgroup.closure ({boGen1, boGen2} : Set Quaternion.binaryOctahedralSubgroup)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | n
    · rw [boEltAux]; exact S.one_mem
    · by_cases hp : (boParent.get ⟨n + 1, hn⟩).1 < n + 1
      · have heq : boEltAux (n + 1) hn =
            boEltAux (boParent.get ⟨n + 1, hn⟩).1 (Nat.lt_trans hp hn) *
              (if (boParent.get ⟨n + 1, hn⟩).2 then boGen1 else boGen2) := by
          rw [boEltAux]; simp only [hp, ↓reduceDIte]
        rw [heq]
        refine S.mul_mem (ih _ hp _) (Subgroup.subset_closure ?_)
        cases (boParent.get ⟨n + 1, hn⟩).2 <;> simp
      · have heq : boEltAux (n + 1) hn = 1 := by
          rw [boEltAux]; simp only [hp, ↓reduceDIte]
        rw [heq]; exact S.one_mem

private lemma bo_closure_eq_top :
    Subgroup.closure ({boGen1, boGen2} : Set Quaternion.binaryOctahedralSubgroup) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨i, rfl⟩ := boEquiv.surjective x
    exact boEltAux_mem_closure i.val i.isLt

end GeneratorsAndSpanningTree

section StatisticsAndMoment

private lemma boEquiv_twelve_eq_neg_one :
    boEquiv 12 = ⟨-1, Quaternion.neg_one_mem_binaryOctahedralSubgroup⟩ := by
  have hd12 : boData.get 12 = ((-2, 0), (0, 0), (0, 0), (0, 0)) := by decide
  exact boEquiv_ext (by rw [boEquiv_quat, hd12]; ext <;> simp [quatOfTup, zVal, Unitary.coe_neg])

private lemma boEquiv_twelve_mem_center :
    boEquiv 12 ∈ Subgroup.center Quaternion.binaryOctahedralSubgroup := by
  rw [boEquiv_twelve_eq_neg_one, Subgroup.mem_center_iff]
  exact fun y ↦ boEquiv_ext (by simp [Unitary.coe_neg])

/-- The center of `Quaternion.binaryOctahedralSubgroup` has cardinality `2` (`{1, -1}`). -/
theorem centerCard_binaryOctahedralSubgroup :
    centerCard Quaternion.binaryOctahedralSubgroup = 2 := by
  have hcomm_g1 : ∀ i : Fin 48,
      qScale2 (qMul tGen1 (boData.get i)) = qMulRaw tGen1 (boData.get i) ∧
      qScale2 (qMul (boData.get i) tGen1) = qMulRaw (boData.get i) tGen1 := by decide
  have hcomm_g2 : ∀ i : Fin 48,
      qScale2 (qMul tGen2 (boData.get i)) = qMulRaw tGen2 (boData.get i) ∧
      qScale2 (qMul (boData.get i) tGen2) = qMulRaw (boData.get i) tGen2 := by decide
  have hcomm_only : ∀ i : Fin 48,
      (qMul tGen1 (boData.get i) = qMul (boData.get i) tGen1 ∧
        qMul tGen2 (boData.get i) = qMul (boData.get i) tGen2) → (i = 0 ∨ i = 12) := by decide
  have h0_ne_12 : (0 : Fin 48) ≠ 12 := by decide
  have hmem : ∀ x : Quaternion.binaryOctahedralSubgroup,
      x ∈ Subgroup.center Quaternion.binaryOctahedralSubgroup ↔
        x = boEquiv 0 ∨ x = boEquiv 12 := by
    intro x; refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := boEquiv.surjective x
      obtain ⟨hs1, hs2⟩ := hcomm_g1 i
      obtain ⟨hs3, hs4⟩ := hcomm_g2 i
      have hc1 := congrArg (fun u : Quaternion.binaryOctahedralSubgroup ↦
        ((u.1 : unitary ℍ[ℝ]) : ℍ[ℝ])) (Subgroup.mem_center_iff.mp hx boGen1)
      have hc2 := congrArg (fun u : Quaternion.binaryOctahedralSubgroup ↦
        ((u.1 : unitary ℍ[ℝ]) : ℍ[ℝ])) (Subgroup.mem_center_iff.mp hx boGen2)
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, boGen1_quat, boGen2_quat, boEquiv_quat,
        ← quatOfTup_mul_of_scale2 hs1, ← quatOfTup_mul_of_scale2 hs2,
        ← quatOfTup_mul_of_scale2 hs3, ← quatOfTup_mul_of_scale2 hs4] at hc1 hc2
      exact (hcomm_only i ⟨quatOfTup_inj hc1, quatOfTup_inj hc2⟩).imp
        (congrArg boEquiv) (congrArg boEquiv)
    · rintro (rfl | rfl)
      · change boElt 0 ∈ _; rw [boElt_zero]; exact Subgroup.one_mem _
      · exact boEquiv_twelve_mem_center
  classical
  rw [centerCard_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun x : Quaternion.binaryOctahedralSubgroup ↦
      x ∈ Subgroup.center Quaternion.binaryOctahedralSubgroup) = {boEquiv 0, boEquiv 12} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hfilt, Finset.card_pair (fun h ↦ h0_ne_12 (boEquiv.injective h))]

/-- `Quaternion.binaryOctahedralSubgroup` has a unique involution `-1` (`involutionCount = 1`). -/
theorem involutionCount_binaryOctahedralSubgroup :
    involutionCount Quaternion.binaryOctahedralSubgroup = 1 := by
  have hsq_scale : ∀ i : Fin 48,
      qScale2 (qMul (boData.get i) (boData.get i)) = qMulRaw (boData.get i) (boData.get i) := by
    decide
  have hinv_fin : ∀ i : Fin 48,
      (qMul (boData.get i) (boData.get i) = tOne ∧ boData.get i ≠ tOne) ↔ i = 12 := by decide
  classical
  rw [involutionCount_def]
  have hfilt : (Finset.univ.filter fun x : Quaternion.binaryOctahedralSubgroup ↦
      orderOf x = 2) = {boEquiv 12} := by
    ext x; obtain ⟨i, rfl⟩ := boEquiv.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      boEquiv.injective.eq_iff, ← hinv_fin i]
    have hsq : (boEquiv i) ^ 2 = 1 ↔ qMul (boData.get i) (boData.get i) = tOne := by
      rw [sq]; refine ⟨fun h ↦ ?_, fun h ↦ boEquiv_ext ?_⟩
      · have hq := congrArg (fun u : Quaternion.binaryOctahedralSubgroup ↦
          ((u.1 : unitary ℍ[ℝ]) : ℍ[ℝ])) h
        simp only [Subgroup.coe_mul, Submonoid.coe_mul, Subgroup.coe_one, OneMemClass.coe_one,
          boEquiv_quat, ← quatOfTup_mul_of_scale2 (hsq_scale i), ← quatOfTup_tOne] at hq
        exact quatOfTup_inj hq
      · simp only [Subgroup.coe_mul, Submonoid.coe_mul, Subgroup.coe_one, OneMemClass.coe_one,
          boEquiv_quat, ← quatOfTup_mul_of_scale2 (hsq_scale i), h, quatOfTup_tOne]
    have hne : boEquiv i ≠ 1 ↔ boData.get i ≠ tOne := by
      refine not_congr ⟨fun h ↦ ?_, fun h ↦ boEquiv_ext ?_⟩
      · have hq := congrArg (fun u : Quaternion.binaryOctahedralSubgroup ↦
          ((u.1 : unitary ℍ[ℝ]) : ℍ[ℝ])) h
        simp only [Subgroup.coe_one, OneMemClass.coe_one, boEquiv_quat, ← quatOfTup_tOne] at hq
        exact quatOfTup_inj hq
      · simp only [Subgroup.coe_one, OneMemClass.coe_one, boEquiv_quat, h, quatOfTup_tOne]
    rw [← hsq, ← hne]
    exact ⟨fun h ↦ ⟨h ▸ pow_orderOf_eq_one _, fun h1 ↦ by rw [h1, orderOf_one] at h; omega⟩,
      fun ⟨h2, h1⟩ ↦ orderOf_eq_prime h2 h1⟩
  rw [hfilt, Finset.card_singleton]

private lemma boConj_gen1_props (i : Fin 48) :
    let a := qMul tGen1 (boData.get i)
    let b := qMul a (qInv tGen1)
    qScale2 a = qMulRaw tGen1 (boData.get i) ∧ qScale2 b = qMulRaw a (qInv tGen1) ∧
      boData.get (boIdxT b) = b ∧ boClassOf.get (boIdxT b) = boClassOf.get i := by
  revert i; decide

private lemma boConj_gen2_props (i : Fin 48) :
    let a := qMul tGen2 (boData.get i)
    let b := qMul a (qInv tGen2)
    qScale2 a = qMulRaw tGen2 (boData.get i) ∧ qScale2 b = qMulRaw a (qInv tGen2) ∧
      boData.get (boIdxT b) = b ∧ boClassOf.get (boIdxT b) = boClassOf.get i := by
  revert i; decide

private lemma boConj_wit_props (i : Fin 48) :
    let w := boData.get (boConjWit.get i)
    let r := boData.get (boRepIdx.get (boClassOf.get i))
    let a := qMul w r
    qScale2 a = qMulRaw w r ∧ qScale2 (boData.get i) = qMulRaw a (qInv w) := by
  revert i; decide

private noncomputable def boClassIdxFn (x : Quaternion.binaryOctahedralSubgroup) : Fin 8 :=
  boClassOf.get (boEquiv.symm x)

private lemma boClassIdxFn_conj {x y : Quaternion.binaryOctahedralSubgroup} (h : IsConj x y) :
    boClassIdxFn x = boClassIdxFn y := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  have hc_mem : c ∈ Subgroup.closure
      ({boGen1, boGen2} : Set Quaternion.binaryOctahedralSubgroup) := by
    rw [bo_closure_eq_top]; trivial
  suffices hall : ∀ z ∈ Subgroup.closure
      ({boGen1, boGen2} : Set Quaternion.binaryOctahedralSubgroup),
      ∀ w : Quaternion.binaryOctahedralSubgroup,
        boClassIdxFn (z * w * z⁻¹) = boClassIdxFn w from (hall c hc_mem x).symm
  intro z hz
  induction hz using Subgroup.closure_induction with
  | mem u hu =>
    intro w; obtain ⟨i, rfl⟩ := boEquiv.surjective w
    rcases hu with rfl | rfl
    · obtain ⟨hs1, hs2, hdat, hcls⟩ := boConj_gen1_props i
      have heq : boGen1 * boEquiv i * boGen1⁻¹ =
          boEquiv (boIdxT (qMul (qMul tGen1 (boData.get i)) (qInv tGen1))) := by
        refine boEquiv_ext ?_
        simp only [Subgroup.coe_mul, Submonoid.coe_mul, Subgroup.coe_inv, ← Unitary.star_eq_inv,
          Unitary.coe_star, boGen1_quat, boEquiv_quat, ← quatOfTup_qInv,
          ← quatOfTup_mul_of_scale2 hs1, ← quatOfTup_mul_of_scale2 hs2, hdat]
      rw [heq, boClassIdxFn, boClassIdxFn, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hcls]
    · obtain ⟨hs1, hs2, hdat, hcls⟩ := boConj_gen2_props i
      have heq : boGen2 * boEquiv i * boGen2⁻¹ =
          boEquiv (boIdxT (qMul (qMul tGen2 (boData.get i)) (qInv tGen2))) := by
        refine boEquiv_ext ?_
        simp only [Subgroup.coe_mul, Submonoid.coe_mul, Subgroup.coe_inv, ← Unitary.star_eq_inv,
          Unitary.coe_star, boGen2_quat, boEquiv_quat, ← quatOfTup_qInv,
          ← quatOfTup_mul_of_scale2 hs1, ← quatOfTup_mul_of_scale2 hs2, hdat]
      rw [heq, boClassIdxFn, boClassIdxFn, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hcls]
  | one => intro w; simp
  | mul a b _ _ ha hb =>
    intro w
    rw [show (a * b) * w * (a * b)⁻¹ = a * (b * w * b⁻¹) * a⁻¹ by group, ha, hb]
  | inv a _ ih =>
    intro w
    have h := ih (a⁻¹ * w * a)
    rw [show a * (a⁻¹ * w * a) * a⁻¹ = w by group] at h
    simpa [inv_inv] using h.symm

private lemma isConj_rep_of_classIdx (i : Fin 48) :
    IsConj (boEquiv (boRepIdx.get (boClassOf.get i))) (boEquiv i) := by
  rw [isConj_iff]
  obtain ⟨hs1, hs2⟩ := boConj_wit_props i
  refine ⟨boEquiv (boConjWit.get i), boEquiv_ext ?_⟩
  simp only [Subgroup.coe_mul, Submonoid.coe_mul, boEquiv_inv_quat, boEquiv_quat,
    ← quatOfTup_mul_of_scale2 hs1, ← quatOfTup_mul_of_scale2 hs2]

private noncomputable def boConjClassesEquiv :
    ConjClasses Quaternion.binaryOctahedralSubgroup ≃ Fin 8 where
  toFun := Quotient.lift boClassIdxFn fun _ _ h ↦ boClassIdxFn_conj h
  invFun k := ConjClasses.mk (boEquiv (boRepIdx.get k))
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    obtain ⟨i, rfl⟩ := boEquiv.surjective x
    change ConjClasses.mk (boEquiv (boRepIdx.get (boClassOf.get (boEquiv.symm (boEquiv i))))) =
      ConjClasses.mk (boEquiv i)
    rw [Equiv.symm_apply_apply]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_rep_of_classIdx i)
  right_inv k := by
    change boClassOf.get (boEquiv.symm (boEquiv (boRepIdx.get k))) = k
    rw [Equiv.symm_apply_apply]; revert k; decide

private def boForbStep (r i : Fin 48) : Fin 48 :=
  boIdxT (qMul (qInv (boData.get i)) (boData.get r))

private lemma boForbStep_rep_props (k : Fin 8) (i : Fin 48) :
    let step := qMul (qInv (boData.get i)) (boData.get (boRepIdx.get k))
    qScale2 step = qMulRaw (qInv (boData.get i)) (boData.get (boRepIdx.get k)) ∧
      boData.get (boIdxT step) = step := by
  fin_cases k <;> (revert i; decide)

private lemma boForbStep_iterate_rep (k : Fin 8) (d : ℕ) (i : Fin 48) :
    boEquiv.symm
      ((forbProdPerm Quaternion.binaryOctahedralSubgroup (boEquiv (boRepIdx.get k)))^[d]
        (boEquiv i)) = (boForbStep (boRepIdx.get k))^[d] i := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    obtain ⟨hs, hdat⟩ := boForbStep_rep_props k i
    have hstep : forbProdPerm Quaternion.binaryOctahedralSubgroup (boEquiv (boRepIdx.get k))
        (boEquiv i) = boEquiv (boForbStep (boRepIdx.get k) i) := by
      rw [forbProdPerm_apply]
      refine boEquiv_ext ?_
      simp only [Subgroup.coe_mul, Submonoid.coe_mul, boEquiv_inv_quat, boEquiv_quat,
        ← quatOfTup_mul_of_scale2 hs, boForbStep, hdat]
    rw [hstep, ih]

private lemma bo_forbProdFixedCount_rep (k : Fin 8) (d : ℕ) :
    forbProdFixedCount Quaternion.binaryOctahedralSubgroup d (boEquiv (boRepIdx.get k)) =
      #{i : Fin 48 | (boForbStep (boRepIdx.get k))^[d] i = i} := by
  classical
  rw [forbProdFixedCount_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ boEquiv.symm x)
    (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ boEquiv.symm.injective h) (fun i hi ↦ ?_)
  · obtain ⟨i, rfl⟩ := boEquiv.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [Equiv.symm_apply_apply]
    have hx' := congrArg boEquiv.symm hx
    rwa [boForbStep_iterate_rep, Equiv.symm_apply_apply] at hx'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨boEquiv i, ?_, Equiv.symm_apply_apply _ i⟩
    apply boEquiv.symm.injective
    rwa [boForbStep_iterate_rep, Equiv.symm_apply_apply]

private lemma bo_qPow_rep_scale (k : Fin 8) (m : Fin 8) :
    let r := boData.get (boRepIdx.get k)
    qScale2 (qMul (qPow r m.val) r) = qMulRaw (qPow r m.val) r := by
  fin_cases k <;> (revert m; decide)

private lemma bo_pow_rep_quat (k : Fin 8) : ∀ {m : ℕ}, m ≤ 8 →
    ((((boEquiv (boRepIdx.get k)) ^ m).1 : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      quatOfTup (qPow (boData.get (boRepIdx.get k)) m)
  | 0, _ => by simp [qPow, quatOfTup_tOne]
  | m + 1, hm => by
    have hs := bo_qPow_rep_scale k ⟨m, by omega⟩
    rw [pow_succ, Subgroup.coe_mul, Submonoid.coe_mul, bo_pow_rep_quat k (by omega), boEquiv_quat,
      ← quatOfTup_mul_of_scale2 hs, qPow]

private lemma bo_orderOf_rep (k : Fin 8) :
    orderOf (boEquiv (boRepIdx.get k)) =
      match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 4 | 5 => 6 | 6 => 8 | 7 => 8 := by
  have hpow_eq : ∀ {m : ℕ}, m ≤ 8 →
      ((boEquiv (boRepIdx.get k)) ^ m = 1 ↔ qPow (boData.get (boRepIdx.get k)) m = tOne) :=
    fun {m} hm ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ boEquiv_ext ?_⟩
      · have hq := congrArg (fun u : Quaternion.binaryOctahedralSubgroup ↦
          ((u.1 : unitary ℍ[ℝ]) : ℍ[ℝ])) h
        rw [bo_pow_rep_quat k hm, Subgroup.coe_one, OneMemClass.coe_one, ← quatOfTup_tOne] at hq
        exact quatOfTup_inj hq
      · rw [bo_pow_rep_quat k hm, h, quatOfTup_tOne, Subgroup.coe_one, OneMemClass.coe_one]
  have check : ∀ (o : ℕ), 0 < o → o ≤ 8 → qPow (boData.get (boRepIdx.get k)) o = tOne →
      (∀ m : Fin o, 0 < m.1 → qPow (boData.get (boRepIdx.get k)) m.1 ≠ tOne) →
      orderOf (boEquiv (boRepIdx.get k)) = o := fun o ho hle8 h1 hlt ↦
    orderOf_eq_iff ho |>.mpr ⟨(hpow_eq hle8).mpr h1,
      fun m hm hpos ↦ by rw [ne_eq, hpow_eq (by omega)]; exact hlt ⟨m, hm⟩ hpos⟩
  fin_cases k <;> exact check _ (by decide) (by decide) (by decide) (by decide)

private lemma bo_card_carrier_rep (k : Fin 8) :
    Nat.card (ConjClasses.mk (boEquiv (boRepIdx.get k))).carrier =
      match k with | 0 => 1 | 1 => 1 | 2 => 8 | 3 => 6 | 4 => 12 | 5 => 8 | 6 => 6 | 7 => 6 := by
  have hrep_cls : ∀ r : Fin 8, boClassOf.get (boRepIdx.get r) = r := by decide
  have hcnt : ∀ r : Fin 8, #{i : Fin 48 | boClassOf.get i = r} =
      match r with | 0 => 1 | 1 => 1 | 2 => 8 | 3 => 6 | 4 => 12 | 5 => 8 | 6 => 6 | 7 => 6 := by
    intro r; fin_cases r <;> decide
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hbij : #{x : Quaternion.binaryOctahedralSubgroup |
      x ∈ (ConjClasses.mk (boEquiv (boRepIdx.get k))).carrier} =
      #{i : Fin 48 | boClassOf.get i = k} := by
    refine Finset.card_bij (fun x _ ↦ boEquiv.symm x)
      (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ boEquiv.symm.injective h) (fun i hi ↦ ?_)
    · obtain ⟨i, rfl⟩ := boEquiv.surjective x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ConjClasses.mem_carrier_iff_mk_eq] at hx ⊢
      have heq := congrArg boConjClassesEquiv hx
      change boClassIdxFn (boEquiv i) = boClassIdxFn (boEquiv (boRepIdx.get k)) at heq
      rw [boClassIdxFn, boClassIdxFn, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        hrep_cls k] at heq
      rwa [Equiv.symm_apply_apply]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨boEquiv i, ?_, Equiv.symm_apply_apply _ i⟩
      rw [ConjClasses.mem_carrier_iff_mk_eq, ← hi]
      exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_rep_of_classIdx i)).symm
  rw [hbij, hcnt]

private lemma bo_fixedCount_two_mul_of_pow_twelve (k : Fin 8) {n : ℕ} (hn : n ≤ 8)
    (hpow : qPow (boData.get (boRepIdx.get k)) n = boData.get 12) :
    forbProdFixedCount Quaternion.binaryOctahedralSubgroup (2 * n) (boEquiv (boRepIdx.get k)) =
      48 := by
  have hp12 : (boEquiv (boRepIdx.get k)) ^ n = boEquiv 12 :=
    boEquiv_ext (by rw [bo_pow_rep_quat k hn, hpow, boEquiv_quat])
  have hc : (boEquiv (boRepIdx.get k)) ^ n ∈
      Subgroup.center Quaternion.binaryOctahedralSubgroup := hp12 ▸ boEquiv_twelve_mem_center
  classical
  rw [forbProdFixedCount_eq_card_filter]
  have hfilt : (Finset.univ.filter fun x : Quaternion.binaryOctahedralSubgroup ↦
      (forbProdPerm Quaternion.binaryOctahedralSubgroup (boEquiv (boRepIdx.get k)))^[2 * n] x =
        x) = Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [forbProdPerm_iterate_two_mul, inv_pow, mul_assoc, Subgroup.mem_center_iff.mp hc x,
      inv_mul_cancel_left]
  rw [hfilt, Finset.card_univ, Quaternion.fintypeCard_binaryOctahedralSubgroup]

private noncomputable def boTerm (k : Fin 8) : ℤ :=
  let g := boEquiv (boRepIdx.get k)
  (Nat.card (ConjClasses.mk g).carrier : ℤ) *
    ((Nat.lucas (orderOf g) ^
        (Fintype.card Quaternion.binaryOctahedralSubgroup / orderOf g) : ℤ) -
      (∏ m ∈ (2 * orderOf g).divisors,
        (Nat.lucas m ^
          Digraph.permCycleLengthCount
            (forbProdPerm Quaternion.binaryOctahedralSubgroup g) m : ℕ) : ℤ))

private lemma bo_term_eval (k : Fin 8) :
    boTerm k = match k.val with
      | 0 => -94143178826 | 1 => 282415187574 | 2 => -9720103936 | 3 => 37286732868
      | 4 => -47455841832 | 5 => -4716361728 | 6 => -46786381428 | _ => -46786381428 := by
  dsimp only [boTerm]
  rw [← Nat.cast_prod, Quaternion.fintypeCard_binaryOctahedralSubgroup, bo_card_carrier_rep]
  have hf : ∀ k : Fin 8, ∀ d n : ℕ,
      #{i : Fin 48 | (boForbStep (boRepIdx.get k))^[d] i = i} = n →
      forbProdFixedCount Quaternion.binaryOctahedralSubgroup d (boEquiv (boRepIdx.get k)) = n :=
    fun k d n h ↦ by rwa [bo_forbProdFixedCount_rep]
  have h2ord : ∀ k : Fin 8, ∀ o : ℕ,
      orderOf (boEquiv (boRepIdx.get k)) = o →
      forbProdFixedCount Quaternion.binaryOctahedralSubgroup (2 * o)
        (boEquiv (boRepIdx.get k)) = 48 := fun k o ho ↦ by
    rw [← ho, forbProdFixedCount_two_mul_orderOf, Quaternion.fintypeCard_binaryOctahedralSubgroup]
  have hL3 : Nat.lucas 3 = 4 := by
    rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  have hL4 : Nat.lucas 4 = 7 := by
    rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, hL3]
  have hL5 : Nat.lucas 5 = 11 := by
    rw [show 5 = 3 + 2 from rfl, Nat.lucas_add_two, hL3, hL4]
  have hL6 : Nat.lucas 6 = 18 := by
    rw [show 6 = 4 + 2 from rfl, Nat.lucas_add_two, hL4, hL5]
  have hL7 : Nat.lucas 7 = 29 := by
    rw [show 7 = 5 + 2 from rfl, Nat.lucas_add_two, hL5, hL6]
  have hL8 : Nat.lucas 8 = 47 := by
    rw [show 8 = 6 + 2 from rfl, Nat.lucas_add_two, hL6, hL7]
  have hk : ∀ z : Fin 8, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by
    decide
  rcases hk k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := bo_orderOf_rep 0; dsimp only at h
    rw [prod_divisors_two _ h (hf 0 1 2 (by decide)) (h2ord 0 1 h), h, Nat.lucas_one]; norm_num
  · have h := bo_orderOf_rep 1; dsimp only at h
    rw [prod_divisors_four _ h (hf 1 1 18 (by decide))
      (bo_fixedCount_two_mul_of_pow_twelve 1 (n := 1) (by decide) (by decide))
      (h2ord 1 2 h), h, Nat.lucas_two]; norm_num
  · have h := bo_orderOf_rep 2; dsimp only at h
    rw [prod_divisors_six _ h (hf 2 1 2 (by decide)) (hf 2 2 6 (by decide)) (hf 2 3 2 (by decide))
      (h2ord 2 3 h), h, hL3]; norm_num
  · have h := bo_orderOf_rep 3; dsimp only at h
    rw [prod_divisors_eight _ h (hf 3 1 2 (by decide)) (hf 3 2 8 (by decide))
      (bo_fixedCount_two_mul_of_pow_twelve 3 (n := 2) (by decide) (by decide))
      (h2ord 3 4 h), h, hL4]; norm_num
  · have h := bo_orderOf_rep 4; dsimp only at h
    rw [prod_divisors_eight _ h (hf 4 1 0 (by decide)) (hf 4 2 4 (by decide))
      (bo_fixedCount_two_mul_of_pow_twelve 4 (n := 2) (by decide) (by decide))
      (h2ord 4 4 h), h, hL4]; norm_num
  · have h := bo_orderOf_rep 5; dsimp only at h
    rw [prod_divisors_twelve _ h (hf 5 1 0 (by decide)) (hf 5 2 6 (by decide))
      (hf 5 3 18 (by decide)) (hf 5 4 6 (by decide))
      (bo_fixedCount_two_mul_of_pow_twelve 5 (n := 3) (by decide) (by decide)) (h2ord 5 6 h)
      (by decide), h, hL6]; norm_num
  · have h := bo_orderOf_rep 6; dsimp only at h
    rw [prod_divisors_sixteen _ h (hf 6 1 0 (by decide)) (hf 6 2 8 (by decide))
      (hf 6 4 8 (by decide))
      (bo_fixedCount_two_mul_of_pow_twelve 6 (n := 4) (by decide) (by decide))
      (h2ord 6 8 h) (by decide), h, hL8]
    norm_num
  · have h := bo_orderOf_rep 7; dsimp only at h
    rw [prod_divisors_sixteen _ h (hf 7 1 0 (by decide)) (hf 7 2 8 (by decide))
      (hf 7 4 8 (by decide))
      (bo_fixedCount_two_mul_of_pow_twelve 7 (n := 4) (by decide) (by decide))
      (h2ord 7 8 h) (by decide), h, hL8]
    norm_num

/-- Exact evaluation of the first moment for the binary octahedral group
`Quaternion.binaryOctahedralSubgroup`:
`momentSum Quaternion.binaryOctahedralSubgroup 1 = 70093671264`. -/
theorem momentSum_one_binaryOctahedralSubgroup :
    momentSum Quaternion.binaryOctahedralSubgroup 1 = 70093671264 := by
  classical
  have hrep : ∀ c : ConjClasses Quaternion.binaryOctahedralSubgroup,
      ConjClasses.mk (boEquiv (boRepIdx.get (boConjClassesEquiv c))) = c := by
    intro c; obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
    obtain ⟨i, rfl⟩ := boEquiv.surjective x
    have hidx : boConjClassesEquiv (ConjClasses.mk (boEquiv i)) = boClassOf.get i := by
      change boClassIdxFn (boEquiv i) = boClassOf.get i
      rw [boClassIdxFn, Equiv.symm_apply_apply]
    rw [hidx]; exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_rep_of_classIdx i)
  rw [momentSum_one_eq_sum_conjClasses_rep _ _ hrep,
    ← Equiv.sum_comp boConjClassesEquiv.symm]
  have hsymm : ∀ k : Fin 8, boConjClassesEquiv.symm k =
      ConjClasses.mk (boEquiv (boRepIdx.get k)) := fun _ ↦ rfl
  simp only [Equiv.apply_symm_apply]
  simp only [hsymm]
  change ∑ k : Fin 8, boTerm k = 70093671264
  rw [Fin.sum_univ_eight]
  simp only [bo_term_eval]; norm_num

/-- The binary octahedral group `Quaternion.binaryOctahedralSubgroup` has strictly positive first
moment `0 < momentSum Quaternion.binaryOctahedralSubgroup 1`. -/
theorem momentSum_one_binaryOctahedralSubgroup_pos :
    0 < momentSum Quaternion.binaryOctahedralSubgroup 1 := by
  rw [momentSum_one_binaryOctahedralSubgroup]; norm_num

end StatisticsAndMoment

end Papers.arxiv_2610_12912
