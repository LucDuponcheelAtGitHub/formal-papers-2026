module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Gripaios, "Millicharged particles and
   the degree-3 Prouhet-Tarry-Escott problem", arXiv:2610.26092 (v2),
   https://arxiv.org/abs/2610.26092. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26092.IntegralVariety
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2–3: Affine Chart Dehomogenization and Parameterization Equivalence ($m \ge 4$)

This module establishes the explicit $K$-algebra isomorphism `chartLocAlgEquiv` between a
distinguished open affine neighborhood on the standard chart $D_+(v_m)$ of
`affineOrbitSchemeOver K hm` and a nonempty principal open subset `Localization.Away (chartParamH K
hm4)` of $\mathbb{A}^{2m-5}_K$ over any characteristic-zero field $K$ and $m \ge 4$.

## Main declarations

* `Papers.«arxiv-2610.26092».chartParamVar`, `Papers.«arxiv-2610.26092».chartVarEquiv`:
  parameterization coordinates `(v_0, ..., v_{m-3}, r_0, ..., r_{m-4})` and equivalence with
  `Fin (2 * m - 5)`.
* `Papers.«arxiv-2610.26092».chartLastIdx`, `Papers.«arxiv-2610.26092».chartAwayElem`:
  dehomogenization index $v_m$ and smooth-locus localization element on $D_+(v_m)$.
* `Papers.«arxiv-2610.26092».chartParamH`, `Papers.«arxiv-2610.26092».chartParamH_ne_zero`:
  nonzero denominator polynomial $H = D \cdot L_1 \cdot Q_2$ on $\mathbb{A}^{2m-5}_K$.
* `Papers.«arxiv-2610.26092».chartLocAlgEquiv`: explicit localization isomorphism
  `Localization.Away (chartAwayElem K hm4) ≃ₐ[K] Localization.Away (chartParamH K hm4)`.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), lines 265–323.
-/

public section

universe u

namespace Papers.arxiv_2610_26092

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Affine chart coordinate ring $D_+(v_m)$ and linear elimination -/

section ChartDehomogenization

/-- Last projective coordinate index `vCoord ⟨m - 1, _⟩` corresponding to $v_m$. -/
def chartLastIdx {m : ℕ} (hm1 : 1 ≤ m) : Fin (2 * m - 1 + 1) :=
  projCoordEquiv hm1 (vCoord ⟨m - 1, by omega⟩)

private theorem chartLastIdx_eq_last {m : ℕ} (hm1 : 1 ≤ m) :
    chartLastIdx hm1 = Fin.last (2 * m - 1) := by
  ext; simp [chartLastIdx]; omega

private theorem succAbove_chartLastIdx {m : ℕ} (hm1 : 1 ≤ m) (k : Fin (2 * m - 1)) :
    (chartLastIdx hm1).succAbove k = k.castSucc := by
  rw [chartLastIdx_eq_last hm1, Fin.succAbove_last]

private abbrev chartConeVar (m : ℕ) : Type := Fin (m - 1) ⊕ Fin (m - 2)

private noncomputable def chartU (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    MvPolynomial (chartConeVar m) K :=
  if h : i.1 < m - 1 then X (Sum.inl ⟨i.1, h⟩) else -∑ j : Fin (m - 1), X (Sum.inl j)

private noncomputable def chartV (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    MvPolynomial (chartConeVar m) K :=
  if h : i.1 < m - 2 then X (Sum.inr ⟨i.1, h⟩)
  else if i.1 = m - 2 then -1 - ∑ j : Fin (m - 2), X (Sum.inr j) else 1

private theorem chartU_lt (K : Type u) [CommRing K] {m : ℕ} {i : Fin m} (hi : i.1 < m - 1) :
    chartU K m i = X (Sum.inl ⟨i.1, hi⟩) := by simp [chartU, hi]

private theorem chartV_lt (K : Type u) [CommRing K] {m : ℕ} {i : Fin m} (hi : i.1 < m - 2) :
    chartV K m i = X (Sum.inr ⟨i.1, hi⟩) := by simp [chartV, hi]

private theorem chartV_penult (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    chartV K m ⟨m - 2, by omega⟩ = -1 - ∑ j : Fin (m - 2), X (Sum.inr j) := by
  rw [chartV, dite_eq_right (lt_irrefl _), ite_eq_left rfl]

private theorem chartV_last (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    chartV K m ⟨m - 1, by omega⟩ = 1 := by
  simp [chartV, show ¬ (m - 1 < m - 2) by omega, show m - 1 ≠ m - 2 by omega]

private theorem sum_fin_split2 {M : Type*} [AddCommMonoid M] {m : ℕ} (hm2 : 2 ≤ m) (f : Fin m → M) :
    ∑ i : Fin m, f i = (∑ j : Fin (m - 2), f ⟨j.1, by omega⟩) +
      f ⟨m - 2, by omega⟩ + f ⟨m - 1, by omega⟩ := by
  let e : Fin ((m - 2) + 1 + 1) ≃ Fin m := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∑ j : Fin (m - 2), f (e j.castSucc.castSucc) =
      ∑ j : Fin (m - 2), f ⟨j.1, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [e]))
  have h2 : f (e (Fin.last (m - 2)).castSucc) = f ⟨m - 2, by omega⟩ :=
    congrArg f (Fin.ext (by simp [e]))
  have h3 : f (e (Fin.last (m - 2 + 1))) = f ⟨m - 1, by omega⟩ :=
    congrArg f (Fin.ext (by simp [e]; omega))
  rw [h1, h2, h3]

private theorem sum_chartU (K : Type u) [CommRing K] {m : ℕ} (hm1 : 1 ≤ m) :
    ∑ i : Fin m, chartU K m i = 0 := by
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_castSucc,
    Finset.sum_congr rfl fun j _ ↦ chartU_lt K (show (e j.castSucc).1 < m - 1 from j.isLt)]
  have h1 : ∑ j : Fin (m - 1), (X (Sum.inl ⟨(e j.castSucc).1, j.isLt⟩) :
      MvPolynomial (chartConeVar m) K) = ∑ j : Fin (m - 1), X (Sum.inl j) :=
    Finset.sum_congr rfl fun j _ ↦
      congrArg (fun x ↦ (X (Sum.inl x) : MvPolynomial (chartConeVar m) K)) (Fin.ext (by simp [e]))
  have h2 : chartU K m (e (Fin.last (m - 1))) = -∑ j : Fin (m - 1), X (Sum.inl j) := by
    rw [chartU, dite_eq_right (show ¬ (e (Fin.last (m - 1))).1 < m - 1 by simp [e])]
  rw [h1, h2, add_neg_cancel]

private theorem sum_chartV (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    ∑ i : Fin m, chartV K m i = 0 := by
  rw [sum_fin_split2 hm2,
    Finset.sum_congr rfl fun j _ ↦ @chartV_lt K _ m ⟨j.1, by omega⟩ j.isLt,
    chartV_penult K hm2, chartV_last K hm2]
  ring

private noncomputable def chartQ (K : Type u) [CommRing K] (m : ℕ) :
    MvPolynomial (chartConeVar m) K := ∑ i : Fin m, chartU K m i * chartV K m i

private noncomputable def chartC (K : Type u) [CommRing K] (m : ℕ) :
    MvPolynomial (chartConeVar m) K :=
  ∑ i : Fin m, (C 3 * chartU K m i ^ 2 * chartV K m i + chartV K m i ^ 3)

private noncomputable def chartIdeal (K : Type u) [CommRing K] (m : ℕ) :
    Ideal (MvPolynomial (chartConeVar m) K) := Ideal.ofList [chartQ K m, chartC K m]

private theorem chartIdeal_le_ker_iff {K R : Type*} [CommRing K] [CommRing R] {m : ℕ}
    (f : MvPolynomial (chartConeVar m) K →+* R) :
    chartIdeal K m ≤ RingHom.ker f ↔ f (chartQ K m) = 0 ∧ f (chartC K m) = 0 := by
  simp only [chartIdeal, Ideal.ofList, Ideal.span_le, Set.subset_def, SetLike.mem_coe,
    Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩, fun h _ hp ↦ hp.elim (· ▸ h.1) (· ▸ h.2)⟩

private theorem chartQ_mem_chartIdeal (K : Type u) [CommRing K] (m : ℕ) :
    chartQ K m ∈ chartIdeal K m := by rw [chartIdeal]; exact Ideal.subset_span (by simp)

private theorem chartC_mem_chartIdeal (K : Type u) [CommRing K] (m : ℕ) :
    chartC K m ∈ chartIdeal K m := by rw [chartIdeal]; exact Ideal.subset_span (by simp)

private noncomputable def dehomToConeAlgHom (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    MvPolynomial (Fin (2 * m - 1)) K →ₐ[K] MvPolynomial (chartConeVar m) K :=
  aeval fun k ↦ if hk : k.1 < m then chartU K m ⟨k.1, hk⟩ else chartV K m ⟨k.1 - m, by omega⟩

private theorem insertNth_dehomToCone (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    (chartLastIdx (Nat.one_le_of_lt hm2)).insertNth (1 : MvPolynomial (chartConeVar m) K)
      (fun k ↦ if hk : k.1 < m then chartU K m ⟨k.1, hk⟩ else chartV K m ⟨k.1 - m, by omega⟩) =
      joinUV (chartU K m) (chartV K m) ∘ (projCoordEquiv (Nat.one_le_of_lt hm2)).symm := by
  let hm1 := Nat.one_le_of_lt hm2; let iL := chartLastIdx hm1
  funext r; rcases eq_or_ne r iL with rfl | hr
  · rw [Fin.insertNth_apply_same]
    change (1 : MvPolynomial (chartConeVar m) K) =
      joinUV (chartU K m) (chartV K m) ((projCoordEquiv hm1).symm (chartLastIdx hm1))
    simp [chartLastIdx, chartV_last K hm2]
  · have hr_lt : r.1 < 2 * m - 1 := by
      have hne := Fin.val_ne_of_ne hr
      rw [show iL = chartLastIdx hm1 from rfl, chartLastIdx_eq_last hm1, Fin.val_last] at hne
      have := r.2; omega
    let k : Fin (2 * m - 1) := ⟨r.1, hr_lt⟩
    have hr_eq : r = iL.succAbove k := by rw [succAbove_chartLastIdx hm1]; ext; rfl
    have hr_cast : r = k.castSucc := Fin.ext rfl
    conv_lhs => rw [hr_eq, Fin.insertNth_apply_succAbove]
    conv_rhs => rw [hr_cast]
    change (if hk : k.1 < m then chartU K m ⟨k.1, hk⟩ else chartV K m ⟨k.1 - m, by omega⟩) =
      joinUV (chartU K m) (chartV K m) ((projCoordEquiv hm1).symm k.castSucc)
    simp [joinUV_def, k]

private theorem dehomToCone_dehomogenize (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m)
    (p : MvPolynomial (Fin (2 * m - 1 + 1)) K) :
    dehomToConeAlgHom K hm2 (TauCeti.dehomogenize (chartLastIdx (Nat.one_le_of_lt hm2)) p) =
      aeval (joinUV (chartU K m) (chartV K m) ∘
        (projCoordEquiv (Nat.one_le_of_lt hm2)).symm) p := by
  rw [dehomToConeAlgHom, TauCeti.aeval_dehomogenize, insertNth_dehomToCone K hm2]

private theorem dehomOrbitIdeal_le_comap (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal.map
        (TauCeti.dehomogenize (chartLastIdx (Nat.one_le_of_lt hm2))) ≤
      (chartIdeal K m).comap (dehomToConeAlgHom K hm2).toRingHom := by
  let hm1 := Nat.one_le_of_lt hm2
  rw [Ideal.map_le_iff_le_comap, toIdeal_affineOrbitIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  change dehomToConeAlgHom K hm2 (TauCeti.dehomogenize (chartLastIdx hm1) (pteForm K hm1 j)) ∈
    chartIdeal K m
  rw [dehomToCone_dehomogenize]
  let φ : MvPolynomial (Fin (2 * m - 1 + 1)) K →ₐ[K] MvPolynomial (chartConeVar m) K :=
    aeval (joinUV (chartU K m) (chartV K m) ∘ (projCoordEquiv hm1).symm)
  have hu : ∀ i, φ (X (projCoordEquiv hm1 (uCoord i))) = chartU K m i := fun i ↦ by simp [φ]
  have hv : ∀ i, φ (X (projCoordEquiv hm1 (vCoord i))) = chartV K m i := fun i ↦ by simp [φ]
  change φ (pteForm K hm1 j) ∈ chartIdeal K m
  rw [pteForm_apply]; fin_cases j <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [pteFormPoly_zero, map_sum, map_sum,
      Finset.sum_congr rfl fun i _ ↦ (congrArg φ (rename_X _ _)).trans (hu i), sum_chartU K hm1]
    exact zero_mem _
  · rw [pteFormPoly_one, map_sum, map_sum,
      Finset.sum_congr rfl fun i _ ↦ (congrArg φ (rename_X _ _)).trans (hv i), sum_chartV K hm2]
    exact zero_mem _
  · rw [pteFormPoly_two, map_sum, map_sum, show ∑ i, φ ((rename (projCoordEquiv hm1))
        (X (uCoord i) * X (vCoord i))) = chartQ K m from
      Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, rename_X, rename_X, map_mul, hu, hv]]
    exact chartQ_mem_chartIdeal K m
  · rw [pteFormPoly_three, map_sum, map_sum, show ∑ i, φ ((rename (projCoordEquiv hm1))
        (C 3 * X (uCoord i) ^ 2 * X (vCoord i) + X (vCoord i) ^ 3)) = chartC K m from
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [map_add, map_mul, map_pow, rename_X, algHom_C, hu, hv,
          MvPolynomial.algebraMap_eq]]
    exact chartC_mem_chartIdeal K m

private noncomputable def coneToDehomAlgHom (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    MvPolynomial (chartConeVar m) K →ₐ[K] MvPolynomial (Fin (2 * m - 1)) K :=
  aeval fun
    | Sum.inl j => X ⟨j.1, by omega⟩
    | Sum.inr j => X ⟨m + j.1, by omega⟩

private theorem dehom_mk_u_last (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    Ideal.Quotient.mk
        ((affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal.map
          (TauCeti.dehomogenize (chartLastIdx (Nat.one_le_of_lt hm2))))
        (X ⟨m - 1, by omega⟩ : MvPolynomial (Fin (2 * m - 1)) K) =
      Ideal.Quotient.mk
        ((affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal.map
          (TauCeti.dehomogenize (chartLastIdx (Nat.one_le_of_lt hm2))))
        (-∑ j : Fin (m - 1), X ⟨j.1, by omega⟩) := by
  let hm1 := Nat.one_le_of_lt hm2; let iL := chartLastIdx hm1
  set I := (affineOrbitIdeal K hm1).toIdeal.map (TauCeti.dehomogenize iL)
  set mk := Ideal.Quotient.mk I
  have hdehom_u (i : Fin m) : TauCeti.dehomogenize (R := K) iL
      (X (projCoordEquiv hm1 (uCoord i))) = X ⟨i.1, by omega⟩ := by
    have hsucc : projCoordEquiv hm1 (uCoord i) = iL.succAbove ⟨i.1, by omega⟩ := by
      rw [succAbove_chartLastIdx hm1]; ext; simp
    rw [hsucc, TauCeti.dehomogenize_X]; simp
  have h0 : mk (TauCeti.dehomogenize iL (pteForm K hm1 0)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _
      (by rw [toIdeal_affineOrbitIdeal]; exact Ideal.subset_span ⟨0, rfl⟩))
  rw [pteForm_apply, pteFormPoly_zero, map_sum, map_sum] at h0
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [rename_X, hdehom_u]] at h0
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_castSucc, map_add, map_sum] at h0
  have hsum_j : ∑ j : Fin (m - 1), mk (X ⟨(e j.castSucc).1, by omega⟩) =
      ∑ j : Fin (m - 1), mk (X ⟨j.1, by omega⟩) :=
    Finset.sum_congr rfl fun j _ ↦ congrArg (fun r ↦ mk (X r)) (Fin.ext (by simp [e]))
  have hlast : mk (X ⟨(e (Fin.last (m - 1))).1, by omega⟩) = mk (X ⟨m - 1, by omega⟩) :=
    congrArg (fun r ↦ mk (X r)) (Fin.ext (by simp [e]))
  rw [hsum_j, hlast] at h0
  rw [map_neg, map_sum]
  exact eq_neg_of_add_eq_zero_right h0

private theorem dehom_mk_v_last (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    Ideal.Quotient.mk
        ((affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal.map
          (TauCeti.dehomogenize (chartLastIdx (Nat.one_le_of_lt hm2))))
        (X ⟨m + (m - 2), by omega⟩ : MvPolynomial (Fin (2 * m - 1)) K) =
      Ideal.Quotient.mk
        ((affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal.map
          (TauCeti.dehomogenize (chartLastIdx (Nat.one_le_of_lt hm2))))
        (-1 - ∑ j : Fin (m - 2), X ⟨m + j.1, by omega⟩) := by
  let hm1 := Nat.one_le_of_lt hm2; let iL := chartLastIdx hm1
  set I := (affineOrbitIdeal K hm1).toIdeal.map (TauCeti.dehomogenize iL)
  set mk := Ideal.Quotient.mk I
  have hdehom_v_lt (i : Fin m) (hi : i.1 < m - 1) : TauCeti.dehomogenize (R := K) iL
      (X (projCoordEquiv hm1 (vCoord i))) = X ⟨m + i.1, by omega⟩ := by
    have hsucc : projCoordEquiv hm1 (vCoord i) = iL.succAbove ⟨m + i.1, by omega⟩ := by
      rw [succAbove_chartLastIdx hm1]; ext; simp
    rw [hsucc, TauCeti.dehomogenize_X]; simp
  have hdehom_v_last : TauCeti.dehomogenize (R := K) iL
      (X (projCoordEquiv hm1 (vCoord ⟨m - 1, by omega⟩))) = 1 := by
    rw [show projCoordEquiv hm1 (vCoord ⟨m - 1, by omega⟩) = iL from
      Fin.ext (by simp [iL, chartLastIdx]), TauCeti.dehomogenize_X]
    simp
  have h1 : mk (TauCeti.dehomogenize iL (pteForm K hm1 1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _
      (by rw [toIdeal_affineOrbitIdeal]; exact Ideal.subset_span ⟨1, rfl⟩))
  rw [pteForm_apply, pteFormPoly_one, map_sum, map_sum] at h1
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [rename_X], sum_fin_split2 hm2,
    map_add, map_add, map_sum] at h1
  have hsum_v : ∑ j : Fin (m - 2),
      mk (TauCeti.dehomogenize iL (X (projCoordEquiv hm1 (vCoord ⟨j.1, by omega⟩)))) =
      ∑ j : Fin (m - 2), mk (X ⟨m + j.1, by omega⟩) :=
    Finset.sum_congr rfl fun j _ ↦ congrArg mk (hdehom_v_lt ⟨j.1, by omega⟩ (by dsimp; omega))
  rw [hsum_v, hdehom_v_lt ⟨m - 2, by omega⟩ (by dsimp; omega), hdehom_v_last, map_one] at h1
  rw [map_sub, map_neg, map_one, map_sum]
  exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left (by linear_combination h1))

private theorem chartIdeal_le_comap_coneToDehom (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    chartIdeal K m ≤
      ((affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal.map
        (TauCeti.dehomogenize (chartLastIdx (Nat.one_le_of_lt hm2)))).comap
        (coneToDehomAlgHom K hm2).toRingHom := by
  let hm1 := Nat.one_le_of_lt hm2; let iL := chartLastIdx hm1
  set I := (affineOrbitIdeal K hm1).toIdeal.map (TauCeti.dehomogenize iL)
  set mk := Ideal.Quotient.mk I
  have hdehom_u (i : Fin m) : TauCeti.dehomogenize (R := K) iL
      (X (projCoordEquiv hm1 (uCoord i))) = X ⟨i.1, by omega⟩ := by
    have hsucc : projCoordEquiv hm1 (uCoord i) = iL.succAbove ⟨i.1, by omega⟩ := by
      rw [succAbove_chartLastIdx hm1]; ext; simp
    rw [hsucc, TauCeti.dehomogenize_X]; simp
  have hdehom_v (i : Fin m) : TauCeti.dehomogenize (R := K) iL
      (X (projCoordEquiv hm1 (vCoord i))) =
      if hi : i.1 < m - 1 then X ⟨m + i.1, by omega⟩ else 1 := by
    split_ifs with hi
    · have hsucc : projCoordEquiv hm1 (vCoord i) = iL.succAbove ⟨m + i.1, by omega⟩ := by
        rw [succAbove_chartLastIdx hm1]; ext; simp
      rw [hsucc, TauCeti.dehomogenize_X]; simp
    · rw [show projCoordEquiv hm1 (vCoord i) = iL from
        Fin.ext (by simp [iL, chartLastIdx]; have := i.2; omega), TauCeti.dehomogenize_X]; simp
  have hmk_pte (j : Fin 4) : mk (TauCeti.dehomogenize iL (pteForm K hm1 j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _
      (by rw [toIdeal_affineOrbitIdeal]; exact Ideal.subset_span ⟨j, rfl⟩))
  have hU_eq (i : Fin m) :
      mk (coneToDehomAlgHom K hm2 (chartU K m i)) = mk (X ⟨i.1, by omega⟩) := by
    by_cases hi : i.1 < m - 1; · simp [chartU_lt K hi, coneToDehomAlgHom]
    · have him : i = ⟨m - 1, by omega⟩ := Fin.ext (show i.1 = m - 1 by have := i.2; omega)
      rw [him, chartU, dite_eq_right (lt_irrefl _), map_neg, map_sum]
      simp only [coneToDehomAlgHom, aeval_X, map_neg, map_sum]
      rw [← map_sum mk, ← map_neg mk]
      exact (dehom_mk_u_last K hm2).symm
  have hV_eq (i : Fin m) : mk (coneToDehomAlgHom K hm2 (chartV K m i)) =
      mk (if hi : i.1 < m - 1 then X ⟨m + i.1, by omega⟩ else 1) := by
    by_cases hi : i.1 < m - 2
    · simp [chartV_lt K hi, coneToDehomAlgHom, show i.1 < m - 1 by omega]
    · by_cases hi2 : i.1 = m - 2
      · rw [show i = ⟨m - 2, by omega⟩ from Fin.ext hi2, chartV_penult K hm2,
          dite_eq_left (show (⟨m - 2, by omega⟩ : Fin m).1 < m - 1 by dsimp; omega)]
        simp only [map_sub, map_neg, map_one, map_sum, coneToDehomAlgHom, aeval_X]
        rw [← map_sum mk, ← show mk (1 : MvPolynomial _ K) = 1 from map_one mk, ← map_neg mk,
          ← map_sub mk]
        exact (dehom_mk_v_last K hm2).symm
      · have him : i = ⟨m - 1, by omega⟩ := Fin.ext (show i.1 = m - 1 by have := i.2; omega)
        rw [him, chartV_last K hm2, dite_eq_right (show ¬ (⟨m - 1, by omega⟩ : Fin m).1 < m - 1
          by dsimp; omega)]
        simp
  suffices hker :
      chartIdeal K m ≤ RingHom.ker (mk.comp (coneToDehomAlgHom K hm2).toRingHom) from
    fun p hp ↦ Ideal.mem_comap.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp (hker hp)))
  rw [chartIdeal_le_ker_iff]; refine ⟨?_, ?_⟩
  · have h2 := hmk_pte 2
    rw [pteForm_apply, pteFormPoly_two, map_sum, map_sum, map_sum] at h2
    simp only [rename_X, map_mul, hdehom_u, hdehom_v] at h2
    change mk (coneToDehomAlgHom K hm2 (chartQ K m)) = 0
    rw [chartQ, map_sum, map_sum]
    simpa only [map_mul, hU_eq, hV_eq] using h2
  · have h3 := hmk_pte 3
    rw [pteForm_apply, pteFormPoly_three, map_sum, map_sum, map_sum] at h3
    simp only [rename_X, map_add, map_mul, map_pow, rename_C, hdehom_u, hdehom_v] at h3
    change mk (coneToDehomAlgHom K hm2 (chartC K m)) = 0
    rw [chartC, map_sum, map_sum]
    simpa only [map_add, map_mul, map_pow, algHom_C, map_ofNat, MvPolynomial.algebraMap_eq,
      hU_eq, hV_eq] using h3

private noncomputable def chartDeHomEquiv (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    (MvPolynomial (Fin (2 * m - 1)) K ⧸
        (affineOrbitIdeal K (Nat.one_le_of_lt hm2)).toIdeal.map
          (TauCeti.dehomogenize (chartLastIdx (Nat.one_le_of_lt hm2)))) ≃ₐ[K]
      (MvPolynomial (chartConeVar m) K ⧸ chartIdeal K m) := by
  let hm1 := Nat.one_le_of_lt hm2; let iL := chartLastIdx hm1
  set I := (affineOrbitIdeal K hm1).toIdeal.map (TauCeti.dehomogenize iL)
  let fwd := Ideal.Quotient.liftₐ I
    ((Ideal.Quotient.mkₐ K (chartIdeal K m)).comp (dehomToConeAlgHom K hm2))
    fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (dehomOrbitIdeal_le_comap K hm2 hp)
  let bwd := Ideal.Quotient.liftₐ (chartIdeal K m)
    ((Ideal.Quotient.mkₐ K I).comp (coneToDehomAlgHom K hm2))
    fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (chartIdeal_le_comap_coneToDehom K hm2 hp)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext K; apply MvPolynomial.algHom_ext
    rintro (j | j)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change fwd (Ideal.Quotient.mk I (coneToDehomAlgHom K hm2 (X (Sum.inl j)))) =
        Ideal.Quotient.mk (chartIdeal K m) (X (Sum.inl j))
      simp only [coneToDehomAlgHom, aeval_X]
      change Ideal.Quotient.mk (chartIdeal K m)
        (dehomToConeAlgHom K hm2 (X ⟨j.1, by omega⟩)) = _
      simp only [dehomToConeAlgHom, aeval_X]
      rw [dite_eq_left (show (⟨j.1, by omega⟩ : Fin (2 * m - 1)).1 < m by dsimp; omega),
        chartU_lt K j.isLt]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change fwd (Ideal.Quotient.mk I (coneToDehomAlgHom K hm2 (X (Sum.inr j)))) =
        Ideal.Quotient.mk (chartIdeal K m) (X (Sum.inr j))
      simp only [coneToDehomAlgHom, aeval_X]
      change Ideal.Quotient.mk (chartIdeal K m)
        (dehomToConeAlgHom K hm2 (X ⟨m + j.1, by omega⟩)) = _
      simp only [dehomToConeAlgHom, aeval_X]
      have hidx : (⟨m + j.1, by omega⟩ : Fin (2 * m - 1)).1 - m < m - 2 := by dsimp; omega
      rw [dite_eq_right (show ¬ (⟨m + j.1, by omega⟩ : Fin (2 * m - 1)).1 < m by dsimp; omega),
        @chartV_lt K _ m ⟨(⟨m + j.1, by omega⟩ : Fin (2 * m - 1)).1 - m, by omega⟩ hidx]
      simp
  · apply Ideal.Quotient.algHom_ext K; apply MvPolynomial.algHom_ext; intro k
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    change Ideal.Quotient.mk I (coneToDehomAlgHom K hm2 (dehomToConeAlgHom K hm2 (X k))) =
      Ideal.Quotient.mk I (X k)
    dsimp only [dehomToConeAlgHom]; rw [aeval_X]; split_ifs with hk
    · by_cases hk1 : k.1 < m - 1
      · rw [chartU_lt K hk1]; simp [coneToDehomAlgHom]
      · rw [chartU, dite_eq_right hk1, map_neg, map_sum]
        simp only [coneToDehomAlgHom, aeval_X]
        rw [show k = ⟨m - 1, by omega⟩ from Fin.ext (show k.1 = m - 1 by omega)]
        exact (dehom_mk_u_last K hm2).symm
    · by_cases hk2 : k.1 - m < m - 2
      · rw [chartV_lt K hk2]
        simp [coneToDehomAlgHom, show m + (k.1 - m) = k.1 by omega]
      · rw [chartV, dite_eq_right hk2, ite_eq_left (show (⟨k.1 - m, by omega⟩ : Fin m).1 = m - 2
          by dsimp; omega), map_sub, map_neg, map_one, map_sum]
        simp only [coneToDehomAlgHom, aeval_X]
        rw [show k = ⟨m + (m - 2), by omega⟩ from Fin.ext (show k.1 = m + (m - 2) by omega)]
        exact (dehom_mk_v_last K hm2).symm

end ChartDehomogenization

/-! ### 2. Chart smooth-locus localization equivalence to $\mathbb{A}^{2m-5}_K$ ($m \ge 4$) -/

section ChartParamLocalization

/-- Parameterization coordinates `Fin (m - 2) ⊕ Fin (m - 3)` (`v_0..v_{m-3}` and
`r_0..r_{m-4}`) on $\mathbb{A}^{2m-5}_K$. -/
abbrev chartParamVar (m : ℕ) : Type := Fin (m - 2) ⊕ Fin (m - 3)

/-- Equivalence between `chartParamVar m` and `Fin (2 * m - 5)` for $m \ge 4$. -/
def chartVarEquiv {m : ℕ} (hm4 : 4 ≤ m) : chartParamVar m ≃ Fin (2 * m - 5) :=
  finSumFinEquiv.trans (finCongr (by omega))

private noncomputable def chartParamV (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    MvPolynomial (chartParamVar m) K :=
  if h : i.1 < m - 2 then X (Sum.inl ⟨i.1, h⟩)
  else if i.1 = m - 2 then -1 - ∑ j : Fin (m - 2), X (Sum.inl j) else 1

private theorem chartParamV_lt (K : Type u) [CommRing K] {m : ℕ} {i : Fin m} (hi : i.1 < m - 2) :
    chartParamV K m i = X (Sum.inl ⟨i.1, hi⟩) := by simp [chartParamV, hi]

private theorem chartParamV_last (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    chartParamV K m ⟨m - 1, by omega⟩ = 1 := by
  simp [chartParamV, show ¬ (m - 1 < m - 2) by omega, show m - 1 ≠ m - 2 by omega]

private theorem sum_chartParamV (K : Type u) [CommRing K] {m : ℕ} (hm2 : 2 ≤ m) :
    ∑ i : Fin m, chartParamV K m i = 0 := by
  rw [sum_fin_split2 hm2, chartParamV_last K hm2, Finset.sum_congr rfl fun j _ ↦
    chartParamV_lt K (by dsimp; omega : (⟨j.1, by omega⟩ : Fin m).1 < m - 2)]
  simp only [chartParamV, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]; ring

private noncomputable def chartParamD (K : Type u) [CommRing K] {m : ℕ} (hm1 : 1 ≤ m) :
    MvPolynomial (chartParamVar m) K := chartParamV K m ⟨0, hm1⟩ - chartParamV K m ⟨m - 1, by omega⟩

private noncomputable def chartParamS (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    MvPolynomial (chartParamVar m) K := aeval (chartParamV K m) (sectionLinearPoly K m i)

private noncomputable def chartParamW0 (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (chartParamVar m) K :=
  -(chartParamV K m ⟨1, by omega⟩ - chartParamV K m ⟨m - 1, by omega⟩) -
    ∑ j : Fin (m - 3),
      (chartParamV K m ⟨j.1 + 2, by omega⟩ - chartParamV K m ⟨m - 1, by omega⟩) * X (Sum.inr j)

private noncomputable def chartParamW (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    MvPolynomial (chartParamVar m) K :=
  if i.1 = 0 then chartParamW0 K hm4
  else if i.1 = 1 then chartParamD K (by omega)
  else if h : i.1 < m - 1 then chartParamD K (by omega) * X (Sum.inr ⟨i.1 - 2, by omega⟩)
  else -(chartParamW0 K hm4 + chartParamD K (by omega) +
    ∑ j : Fin (m - 3), chartParamD K (by omega) * X (Sum.inr j))

private theorem chartParamW_zero (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartParamW K hm4 ⟨0, by omega⟩ = chartParamW0 K hm4 := by simp [chartParamW]
private theorem chartParamW_one (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartParamW K hm4 ⟨1, by omega⟩ = chartParamD K (by omega) := by simp [chartParamW]
private theorem chartParamW_mid (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m)
    (j : Fin (m - 3)) :
    chartParamW K hm4 ⟨j.1 + 2, by omega⟩ = chartParamD K (by omega) * X (Sum.inr j) := by
  simp [chartParamW, show j.1 + 2 ≠ 1 by omega, show j.1 + 2 < m - 1 by omega]
private theorem chartParamW_last (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartParamW K hm4 ⟨m - 1, by omega⟩ = -(chartParamW0 K hm4 + chartParamD K (by omega) +
      ∑ j : Fin (m - 3), chartParamD K (by omega) * X (Sum.inr j)) := by
  simp [chartParamW, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]

private theorem sum_fin_split4_chart {M : Type*} [AddCommMonoid M] {m : ℕ} (hm4 : 4 ≤ m)
    (f : Fin m → M) :
    ∑ i : Fin m, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      (∑ j : Fin (m - 3), f ⟨j.1 + 2, by omega⟩) + f ⟨m - 1, by omega⟩ := by
  let e₁ : Fin (m - 1 + 1) ≃ Fin m := finCongr (by omega)
  let e₂ : Fin ((m - 3) + 1 + 1) ≃ Fin (m - 1) := finCongr (by omega)
  rw [← e₁.sum_comp, Fin.sum_univ_castSucc]
  have hmid : ∑ j : Fin (m - 1), f (e₁ j.castSucc) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ j : Fin (m - 3), f ⟨j.1 + 2, by omega⟩ := by
    rw [← e₂.sum_comp, Fin.sum_univ_succ,
      show ∑ x : Fin ((m - 3) + 1), f (e₁ (e₂ x.succ).castSucc) =
        f ⟨1, by omega⟩ + ∑ j : Fin (m - 3), f ⟨j.1 + 2, by omega⟩ from by
        rw [Fin.sum_univ_succ]; congr 1]
    exact (add_assoc _ _ _).symm
  rw [hmid, show e₁ (Fin.last (m - 1)) = ⟨m - 1, by omega⟩ from Fin.ext (by simp [e₁])]

private theorem sum_chartParamW (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    ∑ i : Fin m, chartParamW K hm4 i = 0 := by
  rw [sum_fin_split4_chart hm4, chartParamW_zero, chartParamW_one, chartParamW_last,
    Finset.sum_congr rfl fun j _ ↦ chartParamW_mid K hm4 j]; ring

private theorem sum_chartParamW_mul_V (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    ∑ i : Fin m, chartParamW K hm4 i * chartParamV K m i = 0 := by
  let vL := chartParamV K m ⟨m - 1, by omega⟩; let D := chartParamD K (by omega : 1 ≤ m)
  let S := ∑ j : Fin (m - 3), (chartParamV K m ⟨j.1 + 2, by omega⟩ - vL) * X (Sum.inr j)
  have hdiff : ∑ i, chartParamW K hm4 i * chartParamV K m i =
      ∑ i, chartParamW K hm4 i * (chartParamV K m i - vL) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_chartParamW K hm4,
      zero_mul, sub_zero]
  rw [hdiff, sum_fin_split4_chart hm4, chartParamW_zero, chartParamW_one,
    show ∑ j : Fin (m - 3), chartParamW K hm4 ⟨j.1 + 2, by omega⟩ *
      (chartParamV K m ⟨j.1 + 2, by omega⟩ - vL) = D * S by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [chartParamW_mid]; dsimp only [D]; ring,
    show chartParamW0 K hm4 = -(chartParamV K m ⟨1, by omega⟩ - vL) - S from rfl,
    show chartParamV K m ⟨m - 1, by omega⟩ - vL = 0 from sub_self _, mul_zero, add_zero,
    show chartParamV K m ⟨0, by omega⟩ - vL = D from rfl]; ring

private theorem sum_chartParamS_eq_zero (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    ∑ i : Fin m, chartParamS K m i = 0 :=
  (sum_aeval_sectionLinearPoly (sum_chartParamV K (by omega : 2 ≤ m))).1

private noncomputable def chartParamL1 (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (chartParamVar m) K :=
  2 * ∑ i : Fin m, chartParamS K m i * chartParamW K hm4 i * chartParamV K m i

private noncomputable def chartParamQ2 (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (chartParamVar m) K := ∑ i : Fin m, chartParamW K hm4 i ^ 2 * chartParamV K m i

/-- Nonzero polynomial $H = D \cdot L_1 \cdot Q_2$ in `2m - 5` chart variables defining the
rational open chart on $\mathbb{A}^{2m-5}_K$. -/
noncomputable def chartParamH (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (chartParamVar m) K :=
  chartParamD K (by omega) * chartParamL1 K hm4 * chartParamQ2 K hm4

/-- `chartParamH K hm4` is a nonzero polynomial over any characteristic-zero field `K`. -/
theorem chartParamH_ne_zero (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartParamH K hm4 ≠ 0 := by
  let wv : Fin (m - 2) → K := fun j ↦ if j.1 = 0 ∨ j.1 = 1 then (-1 / 3 : K) else 0
  let w : chartParamVar m → K := Sum.elim wv 0; intro h0
  have hw_V0 : MvPolynomial.eval w (chartParamV K m ⟨0, by omega⟩) = -1 / 3 := by
    rw [chartParamV_lt K (by omega : 0 < m - 2)]; simp [w, wv]
  have hw_V1 : MvPolynomial.eval w (chartParamV K m ⟨1, by omega⟩) = -1 / 3 := by
    rw [chartParamV_lt K (by omega : 1 < m - 2)]; simp [w, wv]
  have hw_VL : MvPolynomial.eval w (chartParamV K m ⟨m - 1, by omega⟩) = 1 := by
    rw [chartParamV_last K (by omega : 2 ≤ m), map_one]
  have hw_D : MvPolynomial.eval w (chartParamD K (by omega : 1 ≤ m)) = -4 / 3 := by
    rw [chartParamD, map_sub, hw_V0, hw_VL]; norm_num
  have hw_W0 : MvPolynomial.eval w (chartParamW0 K hm4) = 4 / 3 := by
    rw [chartParamW0, map_sub, map_neg, map_sub, map_sum, Finset.sum_eq_zero fun j _ ↦ by simp [w],
      sub_zero, hw_V1, hw_VL]; norm_num
  have hw_W_other : ∀ r : Fin m, r ≠ ⟨0, by omega⟩ → r ≠ ⟨1, by omega⟩ →
      MvPolynomial.eval w (chartParamW K hm4 r) = 0 := fun r hr0 hr1 ↦ by
    have h0' := fin_val_ne hr0; have h1' := fin_val_ne hr1
    by_cases hi : r.1 < m - 1
    · rw [chartParamW, ite_eq_right h0', ite_eq_right h1', dite_eq_left hi, map_mul, eval_X]
      simp [w]
    · rw [chartParamW, ite_eq_right h0', ite_eq_right h1', dite_eq_right hi, map_neg, map_add,
        map_add, map_sum, Finset.sum_eq_zero fun j _ ↦ by simp [w], hw_W0, hw_D]; ring
  have hw_L1 : MvPolynomial.eval w (chartParamL1 K hm4) = -16 / 27 := by
    rw [chartParamL1, map_mul, map_ofNat, map_sum,
      sum_eq_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _ fun r hr0 hr1 ↦ by
        simp only [map_mul, hw_W_other r hr0 hr1, mul_zero, zero_mul]]
    simp only [map_mul, chartParamW_zero, chartParamW_one, hw_W0, hw_D, hw_V0, hw_V1]
    have hsub := eval_aeval_sectionLinearPoly_succ_sub (chartParamV K m) w (k := 0) (by omega)
    change MvPolynomial.eval w (chartParamS K m ⟨1, by omega⟩) -
      MvPolynomial.eval w (chartParamS K m ⟨0, by omega⟩) = _ at hsub
    rw [hw_V0, hw_V1] at hsub; change 2 * _ = -16 / 27; linear_combination (8 / 9 : K) * hsub
  have hw_Q2 : MvPolynomial.eval w (chartParamQ2 K hm4) = -32 / 27 := by
    rw [chartParamQ2, map_sum, sum_eq_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _
      fun r hr0 hr1 ↦ by rw [map_mul, map_pow, hw_W_other r hr0 hr1]; simp]
    simp only [map_mul, map_pow, chartParamW_zero, chartParamW_one, hw_W0, hw_D, hw_V0, hw_V1]
    norm_num
  have hval := congrArg (MvPolynomial.eval w) h0
  rw [chartParamH, map_mul, map_mul, hw_D, hw_L1, hw_Q2, map_zero] at hval; norm_num at hval

private noncomputable def chartS (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    MvPolynomial (chartConeVar m) K := aeval (chartV K m) (sectionLinearPoly K m i)

private noncomputable def chartT (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    MvPolynomial (chartConeVar m) K := chartU K m i - chartS K m i

private noncomputable def chartD (K : Type u) [CommRing K] {m : ℕ} (hm1 : 1 ≤ m) :
    MvPolynomial (chartConeVar m) K := chartV K m ⟨0, hm1⟩ - chartV K m ⟨m - 1, by omega⟩

private noncomputable def chartQT (K : Type u) [Field K] (m : ℕ) :
    MvPolynomial (chartConeVar m) K := ∑ i : Fin m, chartT K m i ^ 2 * chartV K m i

private noncomputable def chartRegElem (K : Type u) [Field K] {m : ℕ} (hm2 : 2 ≤ m) :
    MvPolynomial (chartConeVar m) K :=
  chartD K (Nat.one_le_of_lt hm2) * chartT K m ⟨1, hm2⟩ * chartQT K m

private theorem sum_chartT_eq_zero (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm2 : 2 ≤ m) :
    ∑ i : Fin m, chartT K m i = 0 := by
  simp only [chartT, chartS, Finset.sum_sub_distrib, sum_chartU K (Nat.one_le_of_lt hm2),
    (sum_aeval_sectionLinearPoly (sum_chartV K hm2)).1, sub_zero]

private theorem chartQ_eq_sum_chartT (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm2 : 2 ≤ m) :
    chartQ K m = ∑ i : Fin m, chartT K m i * chartV K m i := by
  have hu : ∀ i, chartU K m i = chartS K m i + chartT K m i := fun i ↦ by simp [chartT]
  simp only [chartQ, hu, add_mul, Finset.sum_add_distrib, chartS,
    (sum_aeval_sectionLinearPoly (sum_chartV K hm2)).2.1, zero_add]

private theorem chartC_eq_chartT (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm2 : 2 ≤ m) :
    chartC K m =
      6 * (∑ i : Fin m, chartS K m i * chartT K m i * chartV K m i) + 3 * chartQT K m := by
  have hsplit : ∀ i : Fin m, C 3 * chartU K m i ^ 2 * chartV K m i + chartV K m i ^ 3 =
      (3 * chartS K m i ^ 2 * chartV K m i + chartV K m i ^ 3) +
        6 * (chartS K m i * chartT K m i * chartV K m i) + 3 * (chartT K m i ^ 2 * chartV K m i) :=
    fun i ↦ by
      rw [show chartU K m i = chartS K m i + chartT K m i by simp [chartT],
        show (C (3 : K) : MvPolynomial (chartConeVar m) K) = 3 from map_ofNat _ _]; ring
  rw [chartC, Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  dsimp only [chartS]
  rw [(sum_aeval_sectionLinearPoly (sum_chartV K hm2)).2.2, zero_add, ← Finset.mul_sum,
    ← Finset.mul_sum, chartQT]

private theorem hm2_of_hm4_chart {m : ℕ} (hm4 : 4 ≤ m) : 2 ≤ m := by omega
private abbrev chartQuot (K : Type u) [CommRing K] (m : ℕ) :=
  MvPolynomial (chartConeVar m) K ⧸ chartIdeal K m
private abbrev chartConeLoc (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :=
  Localization.Away (Ideal.Quotient.mk (chartIdeal K m) (chartRegElem K (hm2_of_hm4_chart hm4)))
private abbrev chartParamLoc (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :=
  Localization.Away (chartParamH K hm4)

private noncomputable def chartInvT1 (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartConeLoc K hm4 :=
  algebraMap (chartQuot K m) (chartConeLoc K hm4)
      (Ideal.Quotient.mk (chartIdeal K m)
        (chartD K (Nat.one_le_of_lt (hm2_of_hm4_chart hm4)) * chartQT K m)) *
    IsLocalization.Away.invSelf (S := chartConeLoc K hm4)
      (Ideal.Quotient.mk (chartIdeal K m) (chartRegElem K (hm2_of_hm4_chart hm4)))

private theorem chartT1_mul_inv (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    algebraMap (chartQuot K m) (chartConeLoc K hm4)
        (Ideal.Quotient.mk (chartIdeal K m) (chartT K m ⟨1, hm2_of_hm4_chart hm4⟩)) *
      chartInvT1 K hm4 = 1 := by
  dsimp only [chartInvT1]; rw [← mul_assoc, ← map_mul, ← map_mul,
    show chartT K m ⟨1, hm2_of_hm4_chart hm4⟩ *
        (chartD K (Nat.one_le_of_lt (hm2_of_hm4_chart hm4)) * chartQT K m) =
      chartRegElem K (hm2_of_hm4_chart hm4) by rw [chartRegElem]; ring]
  exact IsLocalization.Away.mul_invSelf _

private noncomputable def chartFwd₀ (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (chartParamVar m) K →ₐ[K] chartConeLoc K hm4 :=
  aeval fun
    | Sum.inl j => algebraMap (chartQuot K m) _ (Ideal.Quotient.mk (chartIdeal K m) (X (Sum.inr j)))
    | Sum.inr j => algebraMap (chartQuot K m) _
        (Ideal.Quotient.mk (chartIdeal K m) (chartT K m ⟨j.1 + 2, by omega⟩)) * chartInvT1 K hm4

private theorem chartFwd₀_V (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    chartFwd₀ K hm4 (chartParamV K m i) =
      algebraMap (chartQuot K m) _ (Ideal.Quotient.mk (chartIdeal K m) (chartV K m i)) := by
  by_cases hi : i.1 < m - 2; · simp [chartFwd₀, chartParamV, chartV, hi]
  · by_cases hi2 : i.1 = m - 2 <;> simp [chartFwd₀, chartParamV, chartV, hi, hi2]

private theorem chartFwd₀_S (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    chartFwd₀ K hm4 (chartParamS K m i) =
      algebraMap (chartQuot K m) _ (Ideal.Quotient.mk (chartIdeal K m) (chartS K m i)) := by
  let toA := IsScalarTower.toAlgHom K (chartQuot K m) (chartConeLoc K hm4)
  rw [chartParamS, chartS]
  exact AlgHom.congr_fun (algHom_ext fun k ↦ by
    simp only [AlgHom.comp_apply, aeval_X, chartFwd₀_V]; rfl :
    (chartFwd₀ K hm4).comp (aeval (chartParamV K m)) =
      (toA.comp (Ideal.Quotient.mkₐ K (chartIdeal K m))).comp (aeval (chartV K m))) _

private theorem chartFwd₀_D (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartFwd₀ K hm4 (chartParamD K (by omega : 1 ≤ m)) =
      algebraMap (chartQuot K m) _
        (Ideal.Quotient.mk (chartIdeal K m) (chartD K (by omega : 1 ≤ m))) := by
  simp [chartParamD, chartD, chartFwd₀_V]

private theorem chartFwd₀_W (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) (i : Fin m) :
    chartFwd₀ K hm4 (chartParamW K hm4 i) =
      algebraMap (chartQuot K m) _ (Ideal.Quotient.mk (chartIdeal K m) (chartT K m i)) *
        chartInvT1 K hm4 * algebraMap (chartQuot K m) _
          (Ideal.Quotient.mk (chartIdeal K m) (chartD K (by omega : 1 ≤ m))) := by
  let mkQ := Ideal.Quotient.mk (chartIdeal K m)
  let toA := algebraMap (chartQuot K m) (chartConeLoc K hm4)
  let vQ := fun k ↦ toA (mkQ (chartV K m k)); let tQ := fun k ↦ toA (mkQ (chartT K m k))
  let dQ := toA (mkQ (chartD K (by omega : 1 ≤ m))); let inv := chartInvT1 K hm4
  have ht1 : tQ ⟨1, by omega⟩ * inv = 1 := chartT1_mul_inv K hm4
  have hsumT : ∑ k : Fin m, tQ k = 0 := by
    simp only [tQ, ← map_sum]; rw [sum_chartT_eq_zero K (by omega : 2 ≤ m), map_zero, map_zero]
  have hsumTV : ∑ k : Fin m, tQ k * vQ k = 0 := by
    rw [show ∑ k, tQ k * vQ k = toA (mkQ (chartQ K m)) from by
        rw [chartQ_eq_sum_chartT K (by omega : 2 ≤ m), map_sum, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [tQ, vQ, map_mul],
      Ideal.Quotient.eq_zero_iff_mem.mpr (chartQ_mem_chartIdeal K m), map_zero]
  have hdQ : dQ = vQ ⟨0, by omega⟩ - vQ ⟨m - 1, by omega⟩ := by simp [dQ, chartD, vQ]
  have hW0 : chartFwd₀ K hm4 (chartParamW0 K hm4) = tQ ⟨0, by omega⟩ * inv * dQ := by
    have hVdiff : ∑ k : Fin m, tQ k * (vQ k - vQ ⟨m - 1, by omega⟩) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsumTV, ← Finset.sum_mul, hsumT,
        zero_mul, sub_zero]
    rw [sum_fin_split4_chart hm4, sub_self, mul_zero, add_zero] at hVdiff
    have hmul := congrArg (· * inv) hVdiff
    rw [zero_mul, add_mul, add_mul, Finset.sum_mul,
      show tQ ⟨1, by omega⟩ * (vQ ⟨1, by omega⟩ - vQ ⟨m - 1, by omega⟩) * inv =
        vQ ⟨1, by omega⟩ - vQ ⟨m - 1, by omega⟩ by
        linear_combination (vQ ⟨1, by omega⟩ - vQ ⟨m - 1, by omega⟩) * ht1] at hmul
    have hmid : chartFwd₀ K hm4 (∑ j : Fin (m - 3),
        (chartParamV K m ⟨j.1 + 2, by omega⟩ - chartParamV K m ⟨m - 1, by omega⟩) * X (Sum.inr j)) =
        ∑ j : Fin (m - 3), tQ ⟨j.1 + 2, by omega⟩ * (vQ ⟨j.1 + 2, by omega⟩ -
          vQ ⟨m - 1, by omega⟩) * inv := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_sub, chartFwd₀_V, chartFwd₀_V]
      simp only [chartFwd₀, aeval_X]; change _ = tQ ⟨j.1 + 2, by omega⟩ * _ * inv; ring
    rw [chartParamW0, map_sub, map_neg, map_sub, chartFwd₀_V, chartFwd₀_V, hmid, hdQ]
    change -(vQ ⟨1, by omega⟩ - vQ ⟨m - 1, by omega⟩) - _ = _; linear_combination -hmul
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, chartParamW_zero, hW0]
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, chartParamW_one, chartFwd₀_D]
      change dQ = tQ ⟨1, by omega⟩ * inv * dQ; rw [ht1, one_mul]
    · by_cases hi : i.1 < m - 1
      · have hi_eq : i = ⟨(⟨i.1 - 2, by omega⟩ : Fin (m - 3)).1 + 2, by omega⟩ :=
          Fin.ext (show i.1 = i.1 - 2 + 2 by omega)
        rw [hi_eq, chartParamW_mid, map_mul, chartFwd₀_D]; simp only [chartFwd₀, aeval_X]
        rw [← hi_eq]; change dQ * (tQ i * inv) = tQ i * inv * dQ; ring
      · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (show i.1 = m - 1 by have := i.2; omega),
          chartParamW_last, map_neg, map_add, map_add, map_sum, hW0, chartFwd₀_D]
        have hmid : ∑ j : Fin (m - 3), chartFwd₀ K hm4 (chartParamD K (by omega) * X (Sum.inr j)) =
            ∑ j : Fin (m - 3), tQ ⟨j.1 + 2, by omega⟩ * (inv * dQ) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [map_mul, chartFwd₀_D]; simp only [chartFwd₀, aeval_X]
            change dQ * (tQ ⟨j.1 + 2, by omega⟩ * inv) = _; ring
        have hmul := congrArg (· * (inv * dQ)) hsumT
        rw [sum_fin_split4_chart hm4, zero_mul, add_mul, add_mul, add_mul, Finset.sum_mul,
          show tQ ⟨1, by omega⟩ * (inv * dQ) = dQ by linear_combination dQ * ht1] at hmul
        rw [hmid]; change -(tQ ⟨0, by omega⟩ * inv * dQ + dQ + _) = tQ ⟨m - 1, by omega⟩ * inv * dQ
        linear_combination -hmul

private theorem chartFwd₀_L1 (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartFwd₀ K hm4 (chartParamL1 K hm4) =
      -(algebraMap (chartQuot K m) _ (Ideal.Quotient.mk (chartIdeal K m) (chartQT K m)) *
        chartInvT1 K hm4 * algebraMap (chartQuot K m) _
          (Ideal.Quotient.mk (chartIdeal K m) (chartD K (by omega : 1 ≤ m)))) := by
  let mkQ := Ideal.Quotient.mk (chartIdeal K m)
  let toA := algebraMap (chartQuot K m) (chartConeLoc K hm4)
  have h2st : 2 * mkQ (∑ i, chartS K m i * chartT K m i * chartV K m i) = -mkQ (chartQT K m) := by
    have hC0 : mkQ (chartC K m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (chartC_mem_chartIdeal K m)
    rw [chartC_eq_chartT K (by omega : 2 ≤ m), map_add, map_mul, map_mul, map_ofNat,
      map_ofNat] at hC0
    have h3 : algebraMap K (chartQuot K m) (3⁻¹) * (3 : chartQuot K m) = 1 := by
      rw [show (3 : chartQuot K m) = algebraMap K _ 3 from (map_ofNat _ 3).symm, ← map_mul,
        inv_mul_cancel₀ (by norm_num), map_one]
    have hmul := congrArg (algebraMap K (chartQuot K m) (3⁻¹) * ·) hC0; rw [mul_zero] at hmul
    linear_combination (norm := ring) hmul -
      (2 * mkQ (∑ i, chartS K m i * chartT K m i * chartV K m i) + mkQ (chartQT K m)) * h3
  have hsum :
      ∑ i : Fin m, chartFwd₀ K hm4 (chartParamS K m i * chartParamW K hm4 i * chartParamV K m i) =
      toA (mkQ (∑ i, chartS K m i * chartT K m i * chartV K m i)) *
        chartInvT1 K hm4 * toA (mkQ (chartD K (by omega : 1 ≤ m))) := by
    rw [map_sum mkQ, map_sum toA, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, map_mul, chartFwd₀_S, chartFwd₀_W, chartFwd₀_V]; simp only [map_mul]; ring
  rw [chartParamL1, map_mul, map_ofNat, map_sum, hsum, ← mul_assoc, ← mul_assoc, ← map_ofNat toA 2,
    ← map_mul, h2st, map_neg]; ring

private theorem chartFwd₀_Q2 (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartFwd₀ K hm4 (chartParamQ2 K hm4) =
      algebraMap (chartQuot K m) _ (Ideal.Quotient.mk (chartIdeal K m) (chartQT K m)) *
        chartInvT1 K hm4 ^ 2 * algebraMap (chartQuot K m) _
          (Ideal.Quotient.mk (chartIdeal K m) (chartD K (by omega : 1 ≤ m))) ^ 2 := by
  let mkQ := Ideal.Quotient.mk (chartIdeal K m)
  let toA := algebraMap (chartQuot K m) (chartConeLoc K hm4)
  rw [chartParamQ2, map_sum, chartQT, map_sum mkQ, map_sum toA, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, map_pow, chartFwd₀_W, chartFwd₀_V, map_mul mkQ, map_pow mkQ,
      map_mul toA, map_pow toA]; ring

private theorem isUnit_chartReg_parts (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    IsUnit (algebraMap (chartQuot K m) (chartConeLoc K hm4)
      (Ideal.Quotient.mk (chartIdeal K m) (chartD K (by omega : 1 ≤ m)))) ∧
    IsUnit (algebraMap (chartQuot K m) (chartConeLoc K hm4)
      (Ideal.Quotient.mk (chartIdeal K m) (chartQT K m))) := by
  have hu : IsUnit (algebraMap (chartQuot K m) (chartConeLoc K hm4)
      (Ideal.Quotient.mk (chartIdeal K m) (chartRegElem K (hm2_of_hm4_chart hm4)))) :=
    isUnit_of_mul_eq_one (IsLocalization.Away.mul_invSelf _)
  have hreg : chartRegElem K (hm2_of_hm4_chart hm4) =
      chartD K (by omega : 1 ≤ m) * chartT K m ⟨1, hm2_of_hm4_chart hm4⟩ * chartQT K m := rfl
  have hu' : IsUnit (algebraMap (chartQuot K m) (chartConeLoc K hm4)
      (Ideal.Quotient.mk (chartIdeal K m)
        (chartD K (by omega : 1 ≤ m) * chartT K m ⟨1, hm2_of_hm4_chart hm4⟩ * chartQT K m))) := by
    simpa only [← hreg] using hu
  rw [map_mul, map_mul, map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hu'
  exact ⟨hu'.1.1, hu'.2⟩

private noncomputable def chartInvQ2 (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartParamLoc K hm4 :=
  algebraMap (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4)
      (chartParamD K (by omega) * chartParamL1 K hm4) *
    IsLocalization.Away.invSelf (chartParamH K hm4)

private theorem chartParamQ2_mul_inv (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    algebraMap (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4) (chartParamQ2 K hm4) *
      chartInvQ2 K hm4 = 1 := by
  dsimp only [chartInvQ2]; rw [← mul_assoc, ← map_mul, show chartParamQ2 K hm4 *
    (chartParamD K (by omega) * chartParamL1 K hm4) = chartParamH K hm4 by rw [chartParamH]; ring]
  exact IsLocalization.Away.mul_invSelf _

private noncomputable def chartMuB (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    chartParamLoc K hm4 :=
  -(algebraMap (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4) (chartParamL1 K hm4) *
    chartInvQ2 K hm4)

private noncomputable def chartBwd₀ (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (chartConeVar m) K →ₐ[K] chartParamLoc K hm4 :=
  aeval fun
    | Sum.inl j => algebraMap _ _ (chartParamS K m ⟨j.1, by omega⟩) +
        chartMuB K hm4 * algebraMap _ _ (chartParamW K hm4 ⟨j.1, by omega⟩)
    | Sum.inr j => algebraMap _ _ (X (Sum.inl j) : MvPolynomial (chartParamVar m) K)

private theorem chartBwd₀_V (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    chartBwd₀ K hm4 (chartV K m i) = algebraMap _ (chartParamLoc K hm4) (chartParamV K m i) := by
  by_cases hi : i.1 < m - 2
  · simp [chartBwd₀, chartV, chartParamV, hi]
  · by_cases hi2 : i.1 = m - 2 <;> simp [chartBwd₀, chartV, chartParamV, hi, hi2]

private theorem chartBwd₀_S (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    chartBwd₀ K hm4 (chartS K m i) = algebraMap _ (chartParamLoc K hm4) (chartParamS K m i) := by
  let toB := IsScalarTower.toAlgHom K (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4)
  rw [chartS, chartParamS]
  exact AlgHom.congr_fun (algHom_ext fun k ↦ by
    simp only [AlgHom.comp_apply, aeval_X, chartBwd₀_V]; rfl :
    (chartBwd₀ K hm4).comp (aeval (chartV K m)) = toB.comp (aeval (chartParamV K m))) _

private theorem chartBwd₀_T (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) (i : Fin m) :
    chartBwd₀ K hm4 (chartT K m i) =
      chartMuB K hm4 * algebraMap _ (chartParamLoc K hm4) (chartParamW K hm4 i) := by
  have hU : chartBwd₀ K hm4 (chartU K m i) =
      algebraMap _ (chartParamLoc K hm4) (chartParamS K m i) +
        chartMuB K hm4 * algebraMap _ (chartParamLoc K hm4) (chartParamW K hm4 i) := by
    by_cases hi : i.1 < m - 1; · simp [chartBwd₀, chartU_lt, hi]
    have hsumS : ∑ k : Fin (m - 1), chartParamS K m ⟨k.1, by omega⟩ =
        -chartParamS K m ⟨m - 1, by omega⟩ := eq_neg_of_add_eq_zero_left <| by
      have h := sum_chartParamS_eq_zero K hm4
      rwa [← (finCongr (by omega) : Fin (m - 1 + 1) ≃ Fin m).sum_comp, Fin.sum_univ_castSucc] at h
    have hsumW : ∑ k : Fin (m - 1), chartParamW K hm4 ⟨k.1, by omega⟩ =
        -chartParamW K hm4 ⟨m - 1, by omega⟩ := eq_neg_of_add_eq_zero_left <| by
      have h := sum_chartParamW K hm4
      rwa [← (finCongr (by omega) : Fin (m - 1 + 1) ≃ Fin m).sum_comp, Fin.sum_univ_castSucc] at h
    rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (show i.1 = m - 1 by have := i.2; omega),
      chartU, dite_eq_right (lt_irrefl _), map_neg, map_sum]
    let toB := algebraMap (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4)
    simp only [chartBwd₀, aeval_X, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← map_sum toB, ← map_sum toB, hsumS, hsumW, map_neg, map_neg]; ring
  rw [chartT, map_sub, hU, chartBwd₀_S]; ring

private theorem chartIdeal_le_ker_chartBwd₀ (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : ∀ p ∈ chartIdeal K m, chartBwd₀ K hm4 p = 0 := fun p hp ↦ by
  suffices hle : chartIdeal K m ≤ RingHom.ker (chartBwd₀ K hm4).toRingHom from
    RingHom.mem_ker.mp (hle hp)
  let toB := algebraMap (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4)
  rw [chartIdeal_le_ker_iff]; refine ⟨?_, ?_⟩
  · change chartBwd₀ K hm4 (chartQ K m) = 0
    rw [chartQ_eq_sum_chartT K (by omega : 2 ≤ m), map_sum,
      show ∑ i : Fin m, chartBwd₀ K hm4 (chartT K m i * chartV K m i) =
        chartMuB K hm4 * toB (∑ i : Fin m, chartParamW K hm4 i * chartParamV K m i) from by
        rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_mul, chartBwd₀_T, chartBwd₀_V, map_mul]; ring,
      sum_chartParamW_mul_V K hm4, map_zero, mul_zero]
  · change chartBwd₀ K hm4 (chartC K m) = 0
    rw [chartC_eq_chartT K (by omega : 2 ≤ m), map_add, map_mul, map_mul, map_ofNat, map_ofNat]
    have hst : chartBwd₀ K hm4 (∑ i, chartS K m i * chartT K m i * chartV K m i) =
        chartMuB K hm4 * toB (∑ i, chartParamS K m i * chartParamW K hm4 i * chartParamV K m i) :=
      by
        rw [map_sum, map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_mul, map_mul, chartBwd₀_S, chartBwd₀_T, chartBwd₀_V, map_mul, map_mul]; ring
    have hqt : chartBwd₀ K hm4 (chartQT K m) = chartMuB K hm4 ^ 2 * toB (chartParamQ2 K hm4) := by
      rw [chartQT, chartParamQ2, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, map_pow, chartBwd₀_T, chartBwd₀_V, map_mul, map_pow]; ring
    have hL1 : (6 : chartParamLoc K hm4) * (chartMuB K hm4 *
        toB (∑ i, chartParamS K m i * chartParamW K hm4 i * chartParamV K m i)) =
        3 * chartMuB K hm4 * toB (chartParamL1 K hm4) := by
      rw [chartParamL1, map_mul, map_ofNat]; ring
    have hlin : toB (chartParamL1 K hm4) + chartMuB K hm4 * toB (chartParamQ2 K hm4) = 0 := by
      dsimp only [chartMuB]
      linear_combination -toB (chartParamL1 K hm4) * chartParamQ2_mul_inv K hm4
    rw [hst, hqt, hL1]; linear_combination (norm := ring) 3 * chartMuB K hm4 * hlin

private noncomputable def chartConeLocAlgEquiv (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : chartConeLoc K hm4 ≃ₐ[K] chartParamLoc K hm4 := by
  have hu_fwd : IsUnit (chartFwd₀ K hm4 (chartParamH K hm4)) := by
    obtain ⟨hu_d, hu_qt⟩ := isUnit_chartReg_parts K hm4
    have hu_inv : IsUnit (chartInvT1 K hm4) :=
      isUnit_of_mul_eq_one (M := chartConeLoc K hm4) ((mul_comm _ _).trans (chartT1_mul_inv K hm4))
    rw [chartParamH, map_mul, map_mul, chartFwd₀_D, chartFwd₀_L1, chartFwd₀_Q2]
    exact (hu_d.mul ((hu_qt.mul hu_inv).mul hu_d).neg).mul
      ((hu_qt.mul (hu_inv.pow 2)).mul (hu_d.pow 2))
  let fwd : chartParamLoc K hm4 →ₐ[K] chartConeLoc K hm4 :=
    IsLocalization.Away.liftAlgHom (chartParamH K hm4) hu_fwd
  let bwdQ : chartQuot K m →ₐ[K] chartParamLoc K hm4 :=
    Ideal.Quotient.liftₐ (chartIdeal K m) (chartBwd₀ K hm4) (chartIdeal_le_ker_chartBwd₀ K hm4)
  have hbwdQ_mk : ∀ p, bwdQ (Ideal.Quotient.mk (chartIdeal K m) p) = chartBwd₀ K hm4 p := fun _ ↦
    Ideal.Quotient.liftₐ_apply _ _ _ _
  have hu_bwd :
      IsUnit (bwdQ (Ideal.Quotient.mk (chartIdeal K m)
        (chartRegElem K (hm2_of_hm4_chart hm4)))) := by
    let H := chartParamH K hm4
    let toB := algebraMap (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4)
    have hD : IsUnit (toB (chartParamD K (by omega : 1 ≤ m))) := isUnit_of_mul_eq_one <| by
      rw [← mul_assoc, ← map_mul, show chartParamD K (by omega) * (chartParamL1 K hm4 *
        chartParamQ2 K hm4) = H by dsimp only [H]; rw [chartParamH]; ring]
      exact IsLocalization.Away.mul_invSelf H
    have hL1 : IsUnit (toB (chartParamL1 K hm4)) := isUnit_of_mul_eq_one <| by
      rw [← mul_assoc, ← map_mul, show chartParamL1 K hm4 * (chartParamD K (by omega) *
        chartParamQ2 K hm4) = H by dsimp only [H]; rw [chartParamH]; ring]
      exact IsLocalization.Away.mul_invSelf H
    have hQ2 := isUnit_of_mul_eq_one (chartParamQ2_mul_inv K hm4)
    have hμ : IsUnit (chartMuB K hm4) := (hL1.mul (isUnit_of_mul_eq_one (M := chartParamLoc K hm4)
      ((mul_comm _ _).trans (chartParamQ2_mul_inv K hm4)))).neg
    have hbd : bwdQ (Ideal.Quotient.mk (chartIdeal K m) (chartD K (by omega))) =
        toB (chartParamD K (by omega)) := by
      rw [hbwdQ_mk, chartD, chartParamD, map_sub, chartBwd₀_V, chartBwd₀_V, map_sub]
    have hbt1 : bwdQ (Ideal.Quotient.mk (chartIdeal K m) (chartT K m ⟨1, by omega⟩)) =
        chartMuB K hm4 * toB (chartParamD K (by omega)) := by
      rw [hbwdQ_mk, chartBwd₀_T, chartParamW_one]
    have hbqt : bwdQ (Ideal.Quotient.mk (chartIdeal K m) (chartQT K m)) =
        chartMuB K hm4 ^ 2 * toB (chartParamQ2 K hm4) := by
      rw [hbwdQ_mk, chartQT, chartParamQ2, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, map_pow, chartBwd₀_T, chartBwd₀_V, map_mul, map_pow]; ring
    rw [chartRegElem, map_mul, map_mul, map_mul, map_mul, hbd, hbt1, hbqt]
    exact (hD.mul (hμ.mul hD)).mul ((hμ.pow 2).mul hQ2)
  let bwd : chartConeLoc K hm4 →ₐ[K] chartParamLoc K hm4 :=
    IsLocalization.Away.liftAlgHom _ hu_bwd
  have hfwd_app : ∀ p, fwd (algebraMap _ (chartParamLoc K hm4) p) = chartFwd₀ K hm4 p := fun p ↦
    (IsLocalization.Away.liftAlgHom_apply _ _ _).trans (IsLocalization.Away.lift_eq _ _ p)
  have hbwd_app : ∀ q, bwd (algebraMap _ (chartConeLoc K hm4) q) = bwdQ q := fun q ↦
    (IsLocalization.Away.liftAlgHom_apply _ _ _).trans (IsLocalization.Away.lift_eq _ _ q)
  refine AlgEquiv.ofAlgHom bwd fwd ?_ ?_
  · refine Localization.algHom_ext (Submonoid.powers (chartParamH K hm4)) ?_
    apply MvPolynomial.algHom_ext; rintro (j | j)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [show Algebra.algHom K (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4)
        (X (Sum.inl j)) = algebraMap _ (chartParamLoc K hm4) (X (Sum.inl j)) from rfl, hfwd_app]
      simp [chartFwd₀, hbwd_app, hbwdQ_mk, chartBwd₀]
    · have hinv : (chartMuB K hm4 *
          algebraMap _ (chartParamLoc K hm4) (chartParamD K (by omega : 1 ≤ m))) *
          bwd (chartInvT1 K hm4) = 1 := by
        have h := congrArg bwd (chartT1_mul_inv K hm4)
        rwa [map_mul, map_one, hbwd_app, hbwdQ_mk, chartBwd₀_T, chartParamW_one] at h
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [show Algebra.algHom K (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4)
        (X (Sum.inr j)) = algebraMap _ (chartParamLoc K hm4) (X (Sum.inr j)) from rfl, hfwd_app]
      simp only [chartFwd₀, aeval_X, map_mul, hbwd_app, hbwdQ_mk, chartBwd₀_T,
        chartParamW_mid, map_mul]
      change _ =
        algebraMap (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4) (X (Sum.inr j))
      linear_combination (norm := ring)
        algebraMap (MvPolynomial (chartParamVar m) K) (chartParamLoc K hm4) (X (Sum.inr j)) * hinv
  · refine Localization.algHom_ext (Submonoid.powers _) ?_
    apply Ideal.Quotient.algHom_ext K; apply MvPolynomial.algHom_ext
    have hμ_fwd : fwd (chartMuB K hm4) * (chartInvT1 K hm4 *
        algebraMap _ (chartConeLoc K hm4)
          (Ideal.Quotient.mk (chartIdeal K m) (chartD K (by omega : 1 ≤ m)))) = 1 := by
      have hlin : chartMuB K hm4 * algebraMap _ (chartParamLoc K hm4) (chartParamQ2 K hm4) +
          algebraMap _ (chartParamLoc K hm4) (chartParamL1 K hm4) = 0 := by
        dsimp only [chartMuB]
        linear_combination -algebraMap _ (chartParamLoc K hm4) (chartParamL1 K hm4) *
          chartParamQ2_mul_inv K hm4
      have hf := congrArg fwd hlin
      rw [map_add, map_mul, map_zero, hfwd_app, hfwd_app, chartFwd₀_Q2, chartFwd₀_L1] at hf
      obtain ⟨hu_d, hu_qt⟩ := isUnit_chartReg_parts K hm4
      have hu_inv : IsUnit (chartInvT1 K hm4) :=
        isUnit_of_mul_eq_one (M := chartConeLoc K hm4)
          ((mul_comm _ _).trans (chartT1_mul_inv K hm4))
      refine sub_eq_zero.mp (((hu_qt.mul hu_inv).mul hu_d).mul_left_eq_zero.mp ?_)
      linear_combination hf
    rintro (j | j)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [show Algebra.algHom K (chartQuot K m) (chartConeLoc K hm4) _ =
        algebraMap _ (chartConeLoc K hm4) _ from rfl, hbwd_app, hbwdQ_mk, chartBwd₀, aeval_X,
        map_add, map_mul, hfwd_app, hfwd_app, chartFwd₀_S, chartFwd₀_W]
      rw [show (X (Sum.inl j) : MvPolynomial (chartConeVar m) K) =
          chartS K m ⟨j.1, by omega⟩ + chartT K m ⟨j.1, by omega⟩ by
          rw [chartT, chartU_lt K j.isLt]; ring, map_add, map_add]
      linear_combination (norm := ring) algebraMap _ (chartConeLoc K hm4)
        (Ideal.Quotient.mk (chartIdeal K m) (chartT K m ⟨j.1, by omega⟩)) * hμ_fwd
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [show Algebra.algHom K (chartQuot K m) (chartConeLoc K hm4) _ =
        algebraMap _ (chartConeLoc K hm4) _ from rfl, hbwd_app, hbwdQ_mk, chartBwd₀, aeval_X]
      dsimp only; rw [hfwd_app, chartFwd₀, aeval_X]

private noncomputable def locAwayEquivOfAlgEquiv {K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) (x : A) (y : B) (hxy : e x = y) :
    Localization.Away x ≃ₐ[K] Localization.Away y := by
  let toB : A →ₐ[K] Localization.Away y :=
    (IsScalarTower.toAlgHom K B (Localization.Away y)).comp e.toAlgHom
  let toA : B →ₐ[K] Localization.Away x :=
    (IsScalarTower.toAlgHom K A (Localization.Away x)).comp e.symm.toAlgHom
  have hxB : IsUnit (toB.toRingHom x) := by
    change IsUnit (algebraMap B (Localization.Away y) (e x))
    rw [hxy]; exact IsLocalization.Away.algebraMap_isUnit y
  have hyA : IsUnit (toA.toRingHom y) := by
    change IsUnit (algebraMap A (Localization.Away x) (e.symm y))
    rw [← hxy, e.symm_apply_apply]; exact IsLocalization.Away.algebraMap_isUnit x
  let fwd : Localization.Away x →ₐ[K] Localization.Away y :=
    { toRingHom := IsLocalization.Away.lift x hxB
      commutes' := fun k ↦ by
        change IsLocalization.Away.lift x hxB (algebraMap K (Localization.Away x) k) =
          algebraMap K (Localization.Away y) k
        rw [IsScalarTower.algebraMap_apply K A (Localization.Away x) k,
          IsLocalization.Away.lift_eq]
        exact AlgHom.commutes toB k }
  let bwd : Localization.Away y →ₐ[K] Localization.Away x :=
    { toRingHom := IsLocalization.Away.lift y hyA
      commutes' := fun k ↦ by
        change IsLocalization.Away.lift y hyA (algebraMap K (Localization.Away y) k) =
          algebraMap K (Localization.Away x) k
        rw [IsScalarTower.algebraMap_apply K B (Localization.Away y) k,
          IsLocalization.Away.lift_eq]
        exact AlgHom.commutes toA k }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine Localization.algHom_ext (Submonoid.powers y) (AlgHom.ext fun b ↦ ?_)
    simp only [AlgHom.comp_apply, AlgHom.id_apply, show Algebra.algHom K B (Localization.Away y) b
      = algebraMap B _ b from rfl]
    rw [show bwd (algebraMap B _ b) = toA b from IsLocalization.Away.lift_eq y hyA b,
      show fwd (toA b) = toB (e.symm b) from IsLocalization.Away.lift_eq x hxB (e.symm b)]
    simp [toB]
  · refine Localization.algHom_ext (Submonoid.powers x) (AlgHom.ext fun a ↦ ?_)
    simp only [AlgHom.comp_apply, AlgHom.id_apply, show Algebra.algHom K A (Localization.Away x) a
      = algebraMap A _ a from rfl]
    rw [show fwd (algebraMap A _ a) = toB a from IsLocalization.Away.lift_eq x hxB a,
      show bwd (toB a) = toA (e a) from IsLocalization.Away.lift_eq y hyA (e a)]
    simp [toA]

/-- Smooth-locus element in the homogeneous localization of $X_m$ at $v_m$ corresponding to
`chartRegElem K hm2`. -/
noncomputable def chartAwayElem (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    Away (affineOrbitIdeal K (by omega : 1 ≤ m)).quotientGrading
      (Ideal.Quotient.mk (affineOrbitIdeal K (by omega : 1 ≤ m)).toIdeal
        (X (chartLastIdx (by omega : 1 ≤ m)))) :=
  ((affineOrbitIdeal K (by omega : 1 ≤ m)).awayEquivDehomogenize (chartLastIdx (by omega))).symm
    ((chartDeHomEquiv K (hm2_of_hm4_chart hm4)).symm
      (Ideal.Quotient.mk (chartIdeal K m) (chartRegElem K (hm2_of_hm4_chart hm4))))

/-- Explicit $K$-algebra isomorphism identifying the distinguished open localization
`Localization.Away (chartAwayElem K hm4)` on the chart $D_+(v_m) \subset X_m$ with the
principal open localization `Localization.Away (chartParamH K hm4)` of $\mathbb{A}^{2m-5}_K$. -/
noncomputable def chartLocAlgEquiv (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    Localization.Away (chartAwayElem K hm4) ≃ₐ[K] Localization.Away (chartParamH K hm4) := by
  let hm1 : 1 ≤ m := by omega
  let hm2 : 2 ≤ m := hm2_of_hm4_chart hm4
  let eHom : Away (affineOrbitIdeal K hm1).quotientGrading
      (Ideal.Quotient.mk (affineOrbitIdeal K hm1).toIdeal (X (chartLastIdx hm1))) ≃ₐ[K]
      chartQuot K m :=
    ((affineOrbitIdeal K hm1).awayEquivDehomogenize (chartLastIdx hm1)).trans
      (chartDeHomEquiv K hm2)
  have he : eHom (chartAwayElem K hm4) =
      Ideal.Quotient.mk (chartIdeal K m) (chartRegElem K hm2) := by
    simp [eHom, chartAwayElem]
  exact (locAwayEquivOfAlgEquiv eHom (chartAwayElem K hm4) _ he).trans (chartConeLocAlgEquiv K hm4)

end ChartParamLocalization

end Papers.arxiv_2610_26092

end
