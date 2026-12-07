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

public import PaperLib.AlgebraicGeometry.Variety.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2610_26092.ConeRegularity

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-!
# Section 3: Integrality and Proper Variety Structure of $X_m$ ($m \ge 4$)

This module establishes the explicit localization isomorphism `coneLocAlgEquiv` between the smooth
locus `(K[U, V] ⧸ coneIdeal K m)_{D T_1 Q_T}` and a principal open localization
`K[V_0, ..., V_{m-2}, r_0, ..., r_{m-4}]_H` of $\mathbb{A}^{2m-4}_K$, deduces via
`isSMulRegular_coneRegElem` that `coneIdeal K m` and `affineOrbitIdeal K hm` are prime ideals for
$m \ge 4$ over any characteristic-zero field $K$, and concludes that `affineOrbitSchemeOver K hm`
and `affineOrbitScheme hm` are integral proper algebraic varieties.

## Main declarations

* `Papers.«arxiv-2610.26092».paramVar`, `Papers.«arxiv-2610.26092».coneParamH`,
  `Papers.«arxiv-2610.26092».coneParamH_ne_zero`,
  `Papers.«arxiv-2610.26092».coneLocAlgEquiv`: explicit localization isomorphism on the smooth
  generic locus of the affine cone over $X_m$.
* `Papers.«arxiv-2610.26092».isDomain_quotient_coneIdeal`,
  `Papers.«arxiv-2610.26092».isDomain_quotient_affineOrbitIdeal`: primality of the defining ideals
  for $m \ge 4$ over any characteristic-zero field $K$.
* `Papers.«arxiv-2610.26092».irrelevant_affineOrbitIdeal_ne_bot`: nonvanishing of the irrelevant
  ideal for $m \ge 2$.
* `Papers.«arxiv-2610.26092».isIntegral_affineOrbitSchemeOver`,
  `Papers.«arxiv-2610.26092».isIntegral_affineOrbitScheme`,
  `Papers.«arxiv-2610.26092».isProperVarietyOver_affineOrbitSchemeOver`,
  `Papers.«arxiv-2610.26092».isProperVarietyOver_affineOrbitScheme`: integrality and proper
  variety structure on $X_m$ for $m \ge 4$.

## Source correspondence

* `millicharge.tex` (`arXiv:2610.26092v2`), lines 265–323.
-/

public section

universe u

namespace Papers.arxiv_2610_26092

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Localization equivalence on the smooth generic locus ($m \ge 4$) -/

section ConeLocalization

private theorem sum_fin_split4 {M : Type*} [AddCommMonoid M] {m : ℕ} (hm4 : 4 ≤ m) (f : Fin m → M) :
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

/-- Variable type `Fin (m - 1) ⊕ Fin (m - 3)` for the rational parameterization
$\mathbb{A}^{2m-4}_K$ of the affine cone over $X_m$ ($v_0, \dots, v_{m-2}$ and
$r_0, \dots, r_{m-4}$). -/
abbrev paramVar (m : ℕ) : Type := Fin (m - 1) ⊕ Fin (m - 3)

private noncomputable def paramV (K : Type u) [CommRing K] (m : ℕ) (i : Fin m) :
    MvPolynomial (paramVar m) K :=
  if h : i.1 < m - 1 then X (Sum.inl ⟨i.1, h⟩) else -∑ j : Fin (m - 1), X (Sum.inl j)

private noncomputable def paramD (K : Type u) [CommRing K] {m : ℕ} (hm1 : 1 ≤ m) :
    MvPolynomial (paramVar m) K := paramV K m ⟨0, hm1⟩ - paramV K m ⟨m - 1, by omega⟩

private noncomputable def paramS (K : Type u) [Field K] (m : ℕ) (i : Fin m) :
    MvPolynomial (paramVar m) K := aeval (paramV K m) (sectionLinearPoly K m i)

private noncomputable def paramW0 (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (paramVar m) K :=
  -(paramV K m ⟨1, by omega⟩ - paramV K m ⟨m - 1, by omega⟩) -
    ∑ j : Fin (m - 3),
      (paramV K m ⟨j.1 + 2, by omega⟩ - paramV K m ⟨m - 1, by omega⟩) * X (Sum.inr j)

private noncomputable def paramW (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    MvPolynomial (paramVar m) K :=
  if i.1 = 0 then paramW0 K hm4
  else if i.1 = 1 then paramD K (by omega)
  else if h : i.1 < m - 1 then paramD K (by omega) * X (Sum.inr ⟨i.1 - 2, by omega⟩)
  else -(paramW0 K hm4 + paramD K (by omega) +
    ∑ j : Fin (m - 3), paramD K (by omega) * X (Sum.inr j))

private theorem paramW_zero (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    paramW K hm4 ⟨0, by omega⟩ = paramW0 K hm4 := by simp [paramW]
private theorem paramW_one (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    paramW K hm4 ⟨1, by omega⟩ = paramD K (by omega) := by simp [paramW]
private theorem paramW_mid (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) (j : Fin (m - 3)) :
    paramW K hm4 ⟨j.1 + 2, by omega⟩ = paramD K (by omega) * X (Sum.inr j) := by
  simp [paramW, show j.1 + 2 ≠ 1 by omega, show j.1 + 2 < m - 1 by omega]
private theorem paramW_last (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    paramW K hm4 ⟨m - 1, by omega⟩ = -(paramW0 K hm4 + paramD K (by omega) +
      ∑ j : Fin (m - 3), paramD K (by omega) * X (Sum.inr j)) := by
  simp [paramW, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]

private noncomputable def paramL1 (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (paramVar m) K := 2 * ∑ i : Fin m, paramS K m i * paramW K hm4 i * paramV K m i

private noncomputable def paramQ2 (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (paramVar m) K := ∑ i : Fin m, paramW K hm4 i ^ 2 * paramV K m i

/-- Nonzero polynomial $H = D \cdot L_1 \cdot Q_2$ in `2m - 4` variables defining the open chart
on $\mathbb{A}^{2m-4}_K$ isomorphic to the smooth cone locus. -/
noncomputable def coneParamH (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (paramVar m) K := paramD K (by omega) * paramL1 K hm4 * paramQ2 K hm4

private theorem coneParamH_def (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    coneParamH K hm4 = paramD K (by omega) * paramL1 K hm4 * paramQ2 K hm4 := by rfl

private theorem sum_paramV (K : Type u) [CommRing K] {m : ℕ} (hm1 : 1 ≤ m) :
    ∑ i : Fin m, paramV K m i = 0 := by
  rw [show paramV K m = elimLast (fun j ↦ (X (Sum.inl j) : MvPolynomial (paramVar m) K)) by
    ext i; simp [paramV, elimLast_def]]
  exact sum_elimLast hm1 _

private theorem sum_paramW (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    ∑ i : Fin m, paramW K hm4 i = 0 := by
  rw [sum_fin_split4 hm4, paramW_zero, paramW_one, paramW_last,
    Finset.sum_congr rfl fun j _ ↦ paramW_mid K hm4 j]; ring

private theorem sum_paramW_mul_paramV (K : Type u) [CommRing K] {m : ℕ} (hm4 : 4 ≤ m) :
    ∑ i : Fin m, paramW K hm4 i * paramV K m i = 0 := by
  let vL := paramV K m ⟨m - 1, by omega⟩; let D := paramD K (by omega : 1 ≤ m)
  let S := ∑ j : Fin (m - 3), (paramV K m ⟨j.1 + 2, by omega⟩ - vL) * X (Sum.inr j)
  have hdiff : ∑ i, paramW K hm4 i * paramV K m i = ∑ i, paramW K hm4 i * (paramV K m i - vL) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_paramW K hm4,
      zero_mul, sub_zero]
  rw [hdiff, sum_fin_split4 hm4, paramW_zero, paramW_one,
    show ∑ j : Fin (m - 3), paramW K hm4 ⟨j.1 + 2, by omega⟩ *
      (paramV K m ⟨j.1 + 2, by omega⟩ - vL) = D * S by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [paramW_mid]; dsimp only [D]; ring,
    show paramW0 K hm4 = -(paramV K m ⟨1, by omega⟩ - vL) - S from rfl,
    show paramV K m ⟨m - 1, by omega⟩ - vL = 0 from sub_self _, mul_zero, add_zero,
    show paramV K m ⟨0, by omega⟩ - vL = D from rfl]; ring

private theorem sum_paramS_eq_zero (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm1 : 1 ≤ m) :
    ∑ i : Fin m, paramS K m i = 0 := (sum_aeval_sectionLinearPoly (sum_paramV K hm1)).1

/-- `coneParamH K hm4` is a nonzero polynomial over any characteristic-zero field `K`. -/
theorem coneParamH_ne_zero (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    coneParamH K hm4 ≠ 0 := by
  let w : paramVar m → K := Sum.elim (testPt3 K m) 0; intro h0
  have hw_V : ∀ i, MvPolynomial.eval w (paramV K m i) =
      MvPolynomial.eval (testPt3 K m) (baseV K m i) := fun i ↦ by
    by_cases hi : i.1 < m - 1 <;> simp [paramV, baseV_def, hi, w]
  obtain ⟨hp0, hp1, -, hpL⟩ := eval_baseV_testPt3_pts K hm4
  have hpV0 : MvPolynomial.eval w (paramV K m ⟨0, by omega⟩) = 1 := (hw_V _).trans hp0
  have hpV1 : MvPolynomial.eval w (paramV K m ⟨1, by omega⟩) = 1 := (hw_V _).trans hp1
  have hpVL : MvPolynomial.eval w (paramV K m ⟨m - 1, by omega⟩) = -3 := (hw_V _).trans hpL
  have hw_D : MvPolynomial.eval w (paramD K (by omega : 1 ≤ m)) = 4 := by
    rw [paramD, map_sub, hpV0, hpVL]; norm_num
  have hw_W0 : MvPolynomial.eval w (paramW0 K hm4) = -4 := by
    rw [paramW0, map_sub, map_neg, map_sub, map_sum, Finset.sum_eq_zero fun j _ ↦ by simp [w],
      sub_zero, hpV1, hpVL]; norm_num
  have hw_W_other : ∀ r : Fin m, r ≠ ⟨0, by omega⟩ → r ≠ ⟨1, by omega⟩ →
      MvPolynomial.eval w (paramW K hm4 r) = 0 := fun r hr0 hr1 ↦ by
    have h0' := fin_val_ne hr0; have h1' := fin_val_ne hr1
    by_cases hi : r.1 < m - 1
    · rw [paramW, ite_eq_right h0', ite_eq_right h1', dite_eq_left hi, map_mul, eval_X]; simp [w]
    · rw [paramW, ite_eq_right h0', ite_eq_right h1', dite_eq_right hi, map_neg, map_add, map_add,
        map_sum, Finset.sum_eq_zero fun j _ ↦ by simp [w], hw_W0, hw_D]; ring
  have hw_L1 : MvPolynomial.eval w (paramL1 K hm4) = 16 := by
    rw [paramL1, map_mul, map_ofNat, map_sum,
      sum_eq_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _ fun r hr0 hr1 ↦ by
        simp only [map_mul, hw_W_other r hr0 hr1, mul_zero, zero_mul]]
    simp only [map_mul, paramW_zero, paramW_one, hw_W0, hw_D, hpV0, hpV1]
    have hsub := eval_aeval_sectionLinearPoly_succ_sub (paramV K m) w (k := 0) (by omega)
    change MvPolynomial.eval w (paramS K m ⟨1, by omega⟩) -
      MvPolynomial.eval w (paramS K m ⟨0, by omega⟩) = _ at hsub
    rw [hpV0, hpV1] at hsub; change 2 * _ = 16; linear_combination 8 * hsub
  have hw_Q2 : MvPolynomial.eval w (paramQ2 K hm4) = 32 := by
    rw [paramQ2, map_sum, sum_eq_pair ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _
      fun r hr0 hr1 ↦ by rw [map_mul, map_pow, hw_W_other r hr0 hr1]; simp]
    simp only [map_mul, map_pow, paramW_zero, paramW_one, hw_W0, hw_D, hpV0, hpV1]; norm_num
  have hval := congrArg (MvPolynomial.eval w) h0
  rw [coneParamH, map_mul, map_mul, hw_D, hw_L1, hw_Q2, map_zero] at hval; norm_num at hval

private theorem hm2_of_hm4 {m : ℕ} (hm4 : 4 ≤ m) : 2 ≤ m := by omega
private abbrev coneQuot (K : Type u) [CommRing K] (m : ℕ) :=
  MvPolynomial (coneVar m) K ⧸ coneIdeal K m
private abbrev coneLoc (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :=
  Localization.Away (Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K (hm2_of_hm4 hm4)))
private abbrev paramLoc (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :=
  Localization.Away (coneParamH K hm4)

private noncomputable def coneInvT1 (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) : coneLoc K hm4 :=
  algebraMap (coneQuot K m) (coneLoc K hm4)
      (Ideal.Quotient.mk (coneIdeal K m) (coneD K (by omega : 1 ≤ m) * coneQT K m)) *
    IsLocalization.Away.invSelf (S := coneLoc K hm4)
      (Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K (hm2_of_hm4 hm4)))

private theorem coneT1_mul_inv (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    algebraMap (coneQuot K m) (coneLoc K hm4)
        (Ideal.Quotient.mk (coneIdeal K m) (coneT K m ⟨1, by omega⟩)) * coneInvT1 K hm4 = 1 := by
  dsimp only [coneInvT1]; rw [← mul_assoc, ← map_mul, ← map_mul,
    show coneT K m ⟨1, by omega⟩ * (coneD K (by omega : 1 ≤ m) * coneQT K m) =
      coneRegElem K (hm2_of_hm4 hm4) by rw [coneRegElem_def]; ring]
  exact IsLocalization.Away.mul_invSelf _

private noncomputable def coneLocFwd₀ (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (paramVar m) K →ₐ[K] coneLoc K hm4 :=
  aeval fun
    | Sum.inl j => algebraMap (coneQuot K m) _ (Ideal.Quotient.mk (coneIdeal K m) (X (Sum.inr j)))
    | Sum.inr j => algebraMap (coneQuot K m) _
        (Ideal.Quotient.mk (coneIdeal K m) (coneT K m ⟨j.1 + 2, by omega⟩)) * coneInvT1 K hm4

private theorem coneLocFwd₀_paramV (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    coneLocFwd₀ K hm4 (paramV K m i) =
      algebraMap (coneQuot K m) _ (Ideal.Quotient.mk (coneIdeal K m) (coneV K m i)) := by
  by_cases hi : i.1 < m - 1 <;> simp [coneLocFwd₀, paramV, coneV_def, hi]

private theorem coneLocFwd₀_paramS (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    coneLocFwd₀ K hm4 (paramS K m i) =
      algebraMap (coneQuot K m) _ (Ideal.Quotient.mk (coneIdeal K m) (coneS K m i)) := by
  let toA := IsScalarTower.toAlgHom K (coneQuot K m) (coneLoc K hm4)
  rw [paramS, coneS_def]
  exact AlgHom.congr_fun (algHom_ext fun k ↦ by
    simp only [AlgHom.comp_apply, aeval_X, coneLocFwd₀_paramV]; rfl :
    (coneLocFwd₀ K hm4).comp (aeval (paramV K m)) =
      (toA.comp (Ideal.Quotient.mkₐ K (coneIdeal K m))).comp (aeval (coneV K m))) _

private theorem coneLocFwd₀_paramD (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    coneLocFwd₀ K hm4 (paramD K (by omega : 1 ≤ m)) =
      algebraMap (coneQuot K m) _
        (Ideal.Quotient.mk (coneIdeal K m) (coneD K (by omega : 1 ≤ m))) := by
  simp [paramD, coneD_def, coneLocFwd₀_paramV]

private theorem coneLocFwd₀_paramW (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) (i : Fin m) :
    coneLocFwd₀ K hm4 (paramW K hm4 i) =
      algebraMap (coneQuot K m) _ (Ideal.Quotient.mk (coneIdeal K m) (coneT K m i)) *
        coneInvT1 K hm4 * algebraMap (coneQuot K m) _
          (Ideal.Quotient.mk (coneIdeal K m) (coneD K (by omega : 1 ≤ m))) := by
  let mkQ := Ideal.Quotient.mk (coneIdeal K m); let toA := algebraMap (coneQuot K m) (coneLoc K hm4)
  let vQ := fun k ↦ toA (mkQ (coneV K m k)); let tQ := fun k ↦ toA (mkQ (coneT K m k))
  let dQ := toA (mkQ (coneD K (by omega : 1 ≤ m))); let inv := coneInvT1 K hm4
  have ht1 : tQ ⟨1, by omega⟩ * inv = 1 := coneT1_mul_inv K hm4
  have hsumT : ∑ k : Fin m, tQ k = 0 := by
    simp only [tQ, ← map_sum]; rw [sum_coneT_eq_zero K (by omega : 1 ≤ m), map_zero, map_zero]
  have hsumTV : ∑ k : Fin m, tQ k * vQ k = 0 := by
    rw [show ∑ k, tQ k * vQ k = toA (mkQ (coneQ K m)) from by
        rw [coneQ_eq_sum_coneT K (by omega : 1 ≤ m), map_sum, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [tQ, vQ, map_mul],
      Ideal.Quotient.eq_zero_iff_mem.mpr (coneQ_mem_coneIdeal K m), map_zero]
  have hdQ : dQ = vQ ⟨0, by omega⟩ - vQ ⟨m - 1, by omega⟩ := by simp [dQ, coneD_def, vQ]
  have hW0 : coneLocFwd₀ K hm4 (paramW0 K hm4) = tQ ⟨0, by omega⟩ * inv * dQ := by
    have hVdiff : ∑ k : Fin m, tQ k * (vQ k - vQ ⟨m - 1, by omega⟩) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsumTV, ← Finset.sum_mul, hsumT,
        zero_mul, sub_zero]
    rw [sum_fin_split4 hm4, sub_self, mul_zero, add_zero] at hVdiff
    have hmul := congrArg (· * inv) hVdiff
    rw [zero_mul, add_mul, add_mul, Finset.sum_mul,
      show tQ ⟨1, by omega⟩ * (vQ ⟨1, by omega⟩ - vQ ⟨m - 1, by omega⟩) * inv =
        vQ ⟨1, by omega⟩ - vQ ⟨m - 1, by omega⟩ by
        linear_combination (vQ ⟨1, by omega⟩ - vQ ⟨m - 1, by omega⟩) * ht1] at hmul
    have hmid : coneLocFwd₀ K hm4 (∑ j : Fin (m - 3),
        (paramV K m ⟨j.1 + 2, by omega⟩ - paramV K m ⟨m - 1, by omega⟩) * X (Sum.inr j)) =
        ∑ j : Fin (m - 3), tQ ⟨j.1 + 2, by omega⟩ * (vQ ⟨j.1 + 2, by omega⟩ -
          vQ ⟨m - 1, by omega⟩) * inv := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_sub, coneLocFwd₀_paramV, coneLocFwd₀_paramV]
      simp only [coneLocFwd₀, aeval_X]; change _ = tQ ⟨j.1 + 2, by omega⟩ * _ * inv; ring
    rw [paramW0, map_sub, map_neg, map_sub, coneLocFwd₀_paramV, coneLocFwd₀_paramV, hmid, hdQ]
    change -(vQ ⟨1, by omega⟩ - vQ ⟨m - 1, by omega⟩) - _ = _; linear_combination -hmul
  by_cases h0 : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, paramW_zero, hW0]
  · by_cases h1 : i.1 = 1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, paramW_one, coneLocFwd₀_paramD]
      change dQ = tQ ⟨1, by omega⟩ * inv * dQ; rw [ht1, one_mul]
    · by_cases hi : i.1 < m - 1
      · have hi_eq : i = ⟨(⟨i.1 - 2, by omega⟩ : Fin (m - 3)).1 + 2, by omega⟩ :=
          Fin.ext (show i.1 = i.1 - 2 + 2 by omega)
        rw [hi_eq, paramW_mid, map_mul, coneLocFwd₀_paramD]; simp only [coneLocFwd₀, aeval_X]
        rw [← hi_eq]; change dQ * (tQ i * inv) = tQ i * inv * dQ; ring
      · rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (show i.1 = m - 1 by have := i.2; omega),
          paramW_last, map_neg, map_add, map_add, map_sum, hW0, coneLocFwd₀_paramD]
        have hmid : ∑ j : Fin (m - 3), coneLocFwd₀ K hm4 (paramD K (by omega) * X (Sum.inr j)) =
            ∑ j : Fin (m - 3), tQ ⟨j.1 + 2, by omega⟩ * (inv * dQ) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [map_mul, coneLocFwd₀_paramD]; simp only [coneLocFwd₀, aeval_X]
            change dQ * (tQ ⟨j.1 + 2, by omega⟩ * inv) = _; ring
        have hmul := congrArg (· * (inv * dQ)) hsumT
        rw [sum_fin_split4 hm4, zero_mul, add_mul, add_mul, add_mul, Finset.sum_mul,
          show tQ ⟨1, by omega⟩ * (inv * dQ) = dQ by linear_combination dQ * ht1] at hmul
        rw [hmid]; change -(tQ ⟨0, by omega⟩ * inv * dQ + dQ + _) = tQ ⟨m - 1, by omega⟩ * inv * dQ
        linear_combination -hmul

private theorem coneLocFwd₀_paramL1 (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    coneLocFwd₀ K hm4 (paramL1 K hm4) =
      -(algebraMap (coneQuot K m) _ (Ideal.Quotient.mk (coneIdeal K m) (coneQT K m)) *
        coneInvT1 K hm4 * algebraMap (coneQuot K m) _
          (Ideal.Quotient.mk (coneIdeal K m) (coneD K (by omega : 1 ≤ m)))) := by
  let mkQ := Ideal.Quotient.mk (coneIdeal K m); let toA := algebraMap (coneQuot K m) (coneLoc K hm4)
  have h2st : 2 * mkQ (∑ i, coneS K m i * coneT K m i * coneV K m i) = -mkQ (coneQT K m) := by
    have hC0 : mkQ (coneC K m) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (coneC_mem_coneIdeal K m)
    rw [coneC_eq_coneT K (by omega : 1 ≤ m), map_add, map_mul, map_mul, map_ofNat, map_ofNat] at hC0
    have h3 : algebraMap K (coneQuot K m) (3⁻¹) * (3 : coneQuot K m) = 1 := by
      rw [show (3 : coneQuot K m) = algebraMap K _ 3 from (map_ofNat _ 3).symm, ← map_mul,
        inv_mul_cancel₀ (by norm_num), map_one]
    have hmul := congrArg (algebraMap K (coneQuot K m) (3⁻¹) * ·) hC0; rw [mul_zero] at hmul
    linear_combination (norm := ring) hmul -
      (2 * mkQ (∑ i, coneS K m i * coneT K m i * coneV K m i) + mkQ (coneQT K m)) * h3
  have hsum : ∑ i : Fin m, coneLocFwd₀ K hm4 (paramS K m i * paramW K hm4 i * paramV K m i) =
      toA (mkQ (∑ i, coneS K m i * coneT K m i * coneV K m i)) *
        coneInvT1 K hm4 * toA (mkQ (coneD K (by omega : 1 ≤ m))) := by
    rw [map_sum mkQ, map_sum toA, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, map_mul, coneLocFwd₀_paramS, coneLocFwd₀_paramW, coneLocFwd₀_paramV]
      simp only [map_mul]; ring
  rw [paramL1, map_mul, map_ofNat, map_sum, hsum, ← mul_assoc, ← mul_assoc, ← map_ofNat toA 2,
    ← map_mul, h2st, map_neg]; ring

private theorem coneLocFwd₀_paramQ2 (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    coneLocFwd₀ K hm4 (paramQ2 K hm4) =
      algebraMap (coneQuot K m) _ (Ideal.Quotient.mk (coneIdeal K m) (coneQT K m)) *
        coneInvT1 K hm4 ^ 2 * algebraMap (coneQuot K m) _
          (Ideal.Quotient.mk (coneIdeal K m) (coneD K (by omega : 1 ≤ m))) ^ 2 := by
  let mkQ := Ideal.Quotient.mk (coneIdeal K m); let toA := algebraMap (coneQuot K m) (coneLoc K hm4)
  rw [paramQ2, map_sum, coneQT_def, map_sum mkQ, map_sum toA, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_mul, map_pow, coneLocFwd₀_paramW, coneLocFwd₀_paramV, map_mul mkQ, map_pow mkQ,
      map_mul toA, map_pow toA]; ring

private theorem isUnit_coneReg_parts (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    IsUnit (algebraMap (coneQuot K m) (coneLoc K hm4)
      (Ideal.Quotient.mk (coneIdeal K m) (coneD K (by omega : 1 ≤ m)))) ∧
    IsUnit (algebraMap (coneQuot K m) (coneLoc K hm4)
      (Ideal.Quotient.mk (coneIdeal K m) (coneQT K m))) := by
  have hu : IsUnit (algebraMap (coneQuot K m) (coneLoc K hm4)
      (Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K (hm2_of_hm4 hm4)))) :=
    isUnit_of_mul_eq_one (IsLocalization.Away.mul_invSelf _)
  have hu' : IsUnit (algebraMap (coneQuot K m) (coneLoc K hm4)
      (Ideal.Quotient.mk (coneIdeal K m)
        (coneD K (by omega : 1 ≤ m) * coneT K m ⟨1, hm2_of_hm4 hm4⟩ * coneQT K m))) := by
    rwa [← congrArg (fun x ↦ algebraMap (coneQuot K m) (coneLoc K hm4)
      (Ideal.Quotient.mk (coneIdeal K m) x)) (coneRegElem_def K (hm2_of_hm4 hm4))]
  rw [map_mul, map_mul, map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hu'
  exact ⟨hu'.1.1, hu'.2⟩

private theorem isUnit_coneLocFwd₀_coneParamH (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : IsUnit (coneLocFwd₀ K hm4 (coneParamH K hm4)) := by
  obtain ⟨hu_d, hu_qt⟩ := isUnit_coneReg_parts K hm4
  have hu_inv : IsUnit (coneInvT1 K hm4) :=
    isUnit_of_mul_eq_one (M := coneLoc K hm4) ((mul_comm _ _).trans (coneT1_mul_inv K hm4))
  rw [coneParamH, map_mul, map_mul, coneLocFwd₀_paramD, coneLocFwd₀_paramL1, coneLocFwd₀_paramQ2]
  exact (hu_d.mul ((hu_qt.mul hu_inv).mul hu_d).neg).mul
    ((hu_qt.mul (hu_inv.pow 2)).mul (hu_d.pow 2))

private noncomputable def coneLocFwd (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    paramLoc K hm4 →ₐ[K] coneLoc K hm4 :=
  IsLocalization.Away.liftAlgHom (coneParamH K hm4) (isUnit_coneLocFwd₀_coneParamH K hm4)

private noncomputable def coneInvQ2 (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) : paramLoc K hm4 :=
  algebraMap (MvPolynomial (paramVar m) K) (paramLoc K hm4)
      (paramD K (by omega) * paramL1 K hm4) * IsLocalization.Away.invSelf (coneParamH K hm4)

private theorem paramQ2_mul_inv (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    algebraMap (MvPolynomial (paramVar m) K) (paramLoc K hm4) (paramQ2 K hm4) *
      coneInvQ2 K hm4 = 1 := by
  dsimp only [coneInvQ2]; rw [← mul_assoc, ← map_mul, show paramQ2 K hm4 *
    (paramD K (by omega) * paramL1 K hm4) = coneParamH K hm4 by rw [coneParamH]; ring]
  exact IsLocalization.Away.mul_invSelf _

private noncomputable def coneMuB (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) : paramLoc K hm4 :=
  -(algebraMap (MvPolynomial (paramVar m) K) (paramLoc K hm4) (paramL1 K hm4) * coneInvQ2 K hm4)

private noncomputable def coneLocBwd₀ (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) :
    MvPolynomial (coneVar m) K →ₐ[K] paramLoc K hm4 :=
  aeval fun
    | Sum.inl j => algebraMap _ _ (paramS K m ⟨j.1, by omega⟩) +
        coneMuB K hm4 * algebraMap _ _ (paramW K hm4 ⟨j.1, by omega⟩)
    | Sum.inr j => algebraMap _ _ (X (Sum.inl j) : MvPolynomial (paramVar m) K)

private theorem coneLocBwd₀_coneV (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    coneLocBwd₀ K hm4 (coneV K m i) = algebraMap _ (paramLoc K hm4) (paramV K m i) := by
  by_cases hi : i.1 < m - 1 <;> simp [coneLocBwd₀, coneV_def, paramV, hi]

private theorem coneLocBwd₀_coneS (K : Type u) [Field K] {m : ℕ} (hm4 : 4 ≤ m) (i : Fin m) :
    coneLocBwd₀ K hm4 (coneS K m i) = algebraMap _ (paramLoc K hm4) (paramS K m i) := by
  let toB := IsScalarTower.toAlgHom K (MvPolynomial (paramVar m) K) (paramLoc K hm4)
  rw [coneS_def, paramS]
  exact AlgHom.congr_fun (algHom_ext fun k ↦ by
    simp only [AlgHom.comp_apply, aeval_X, coneLocBwd₀_coneV]; rfl :
    (coneLocBwd₀ K hm4).comp (aeval (coneV K m)) = toB.comp (aeval (paramV K m))) _

private theorem coneLocBwd₀_coneT (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) (i : Fin m) :
    coneLocBwd₀ K hm4 (coneT K m i) =
      coneMuB K hm4 * algebraMap _ (paramLoc K hm4) (paramW K hm4 i) := by
  have hU : coneLocBwd₀ K hm4 (coneU K m i) = algebraMap _ (paramLoc K hm4) (paramS K m i) +
      coneMuB K hm4 * algebraMap _ (paramLoc K hm4) (paramW K hm4 i) := by
    by_cases hi : i.1 < m - 1; · simp [coneLocBwd₀, coneU_lt, hi]
    have hsumS : ∑ k : Fin (m - 1), paramS K m ⟨k.1, by omega⟩ =
        -paramS K m ⟨m - 1, by omega⟩ := eq_neg_of_add_eq_zero_left <| by
      have h := sum_paramS_eq_zero K (by omega : 1 ≤ m)
      rwa [← (finCongr (by omega) : Fin (m - 1 + 1) ≃ Fin m).sum_comp, Fin.sum_univ_castSucc] at h
    have hsumW : ∑ k : Fin (m - 1), paramW K hm4 ⟨k.1, by omega⟩ =
        -paramW K hm4 ⟨m - 1, by omega⟩ := eq_neg_of_add_eq_zero_left <| by
      have h := sum_paramW K hm4
      rwa [← (finCongr (by omega) : Fin (m - 1 + 1) ≃ Fin m).sum_comp, Fin.sum_univ_castSucc] at h
    rw [show i = ⟨m - 1, by omega⟩ from Fin.ext (show i.1 = m - 1 by have := i.2; omega),
      coneU_def, dite_eq_right (lt_irrefl _), map_neg, map_sum]
    let toB := algebraMap (MvPolynomial (paramVar m) K) (paramLoc K hm4)
    simp only [coneLocBwd₀, aeval_X, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← map_sum toB, ← map_sum toB, hsumS, hsumW, map_neg, map_neg]; ring
  rw [coneT_def, map_sub, hU, coneLocBwd₀_coneS]; ring

private theorem coneIdeal_le_ker_coneLocBwd₀ (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : ∀ p ∈ coneIdeal K m, coneLocBwd₀ K hm4 p = 0 := fun p hp ↦ by
  suffices hle : coneIdeal K m ≤ RingHom.ker (coneLocBwd₀ K hm4).toRingHom from
    RingHom.mem_ker.mp (hle hp)
  let toB := algebraMap (MvPolynomial (paramVar m) K) (paramLoc K hm4)
  rw [coneIdeal_le_ker_iff]; refine ⟨?_, ?_⟩
  · change coneLocBwd₀ K hm4 (coneQ K m) = 0
    rw [coneQ_eq_sum_coneT K (by omega : 1 ≤ m), map_sum,
      show ∑ i : Fin m, coneLocBwd₀ K hm4 (coneT K m i * coneV K m i) =
        coneMuB K hm4 * toB (∑ i : Fin m, paramW K hm4 i * paramV K m i) from by
        rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [map_mul, coneLocBwd₀_coneT, coneLocBwd₀_coneV, map_mul]; ring,
      sum_paramW_mul_paramV K hm4, map_zero, mul_zero]
  · change coneLocBwd₀ K hm4 (coneC K m) = 0
    rw [coneC_eq_coneT K (by omega : 1 ≤ m), map_add, map_mul, map_mul, map_ofNat, map_ofNat]
    have hst : coneLocBwd₀ K hm4 (∑ i, coneS K m i * coneT K m i * coneV K m i) =
        coneMuB K hm4 * toB (∑ i, paramS K m i * paramW K hm4 i * paramV K m i) := by
      rw [map_sum, map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, map_mul, coneLocBwd₀_coneS, coneLocBwd₀_coneT, coneLocBwd₀_coneV,
          map_mul, map_mul]; ring
    have hqt : coneLocBwd₀ K hm4 (coneQT K m) = coneMuB K hm4 ^ 2 * toB (paramQ2 K hm4) := by
      rw [coneQT_def, paramQ2, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, map_pow, coneLocBwd₀_coneT, coneLocBwd₀_coneV, map_mul, map_pow]; ring
    have hL1 : (6 : paramLoc K hm4) * (coneMuB K hm4 *
        toB (∑ i, paramS K m i * paramW K hm4 i * paramV K m i)) =
        3 * coneMuB K hm4 * toB (paramL1 K hm4) := by rw [paramL1, map_mul, map_ofNat]; ring
    have hlin : toB (paramL1 K hm4) + coneMuB K hm4 * toB (paramQ2 K hm4) = 0 := by
      dsimp only [coneMuB]; linear_combination -toB (paramL1 K hm4) * paramQ2_mul_inv K hm4
    rw [hst, hqt, hL1]; linear_combination (norm := ring) 3 * coneMuB K hm4 * hlin

private noncomputable def coneLocBwdQuot (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : coneQuot K m →ₐ[K] paramLoc K hm4 :=
  Ideal.Quotient.liftₐ (coneIdeal K m) (coneLocBwd₀ K hm4) (coneIdeal_le_ker_coneLocBwd₀ K hm4)

private theorem coneLocBwdQuot_mk (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) (p) :
    coneLocBwdQuot K hm4 (Ideal.Quotient.mk (coneIdeal K m) p) = coneLocBwd₀ K hm4 p :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

private theorem isUnit_coneLocBwdQuot_reg (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) :
    IsUnit (coneLocBwdQuot K hm4
      (Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K (hm2_of_hm4 hm4)))) := by
  let H := coneParamH K hm4; let toB := algebraMap (MvPolynomial (paramVar m) K) (paramLoc K hm4)
  have hD : IsUnit (toB (paramD K (by omega : 1 ≤ m))) := isUnit_of_mul_eq_one <| by
    rw [← mul_assoc, ← map_mul, show paramD K (by omega) * (paramL1 K hm4 * paramQ2 K hm4) = H by
      dsimp only [H]; rw [coneParamH]; ring]
    exact IsLocalization.Away.mul_invSelf H
  have hL1 : IsUnit (toB (paramL1 K hm4)) := isUnit_of_mul_eq_one <| by
    rw [← mul_assoc, ← map_mul, show paramL1 K hm4 * (paramD K (by omega) * paramQ2 K hm4) = H by
      dsimp only [H]; rw [coneParamH]; ring]
    exact IsLocalization.Away.mul_invSelf H
  have hQ2 := isUnit_of_mul_eq_one (paramQ2_mul_inv K hm4)
  have hμ : IsUnit (coneMuB K hm4) := (hL1.mul (isUnit_of_mul_eq_one (M := paramLoc K hm4)
    ((mul_comm _ _).trans (paramQ2_mul_inv K hm4)))).neg
  have hbd : coneLocBwdQuot K hm4 (Ideal.Quotient.mk (coneIdeal K m) (coneD K (by omega))) =
      toB (paramD K (by omega)) := by
    rw [coneLocBwdQuot_mk, coneD_def, paramD, map_sub, coneLocBwd₀_coneV, coneLocBwd₀_coneV,
      map_sub]
  have hbt1 : coneLocBwdQuot K hm4 (Ideal.Quotient.mk (coneIdeal K m) (coneT K m ⟨1, by omega⟩)) =
      coneMuB K hm4 * toB (paramD K (by omega)) := by
    rw [coneLocBwdQuot_mk, coneLocBwd₀_coneT, paramW_one]
  have hbqt : coneLocBwdQuot K hm4 (Ideal.Quotient.mk (coneIdeal K m) (coneQT K m)) =
      coneMuB K hm4 ^ 2 * toB (paramQ2 K hm4) := by
    rw [coneLocBwdQuot_mk, coneQT_def, paramQ2, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, map_pow, coneLocBwd₀_coneT, coneLocBwd₀_coneV, map_mul, map_pow]; ring
  rw [coneRegElem_def, map_mul, map_mul, map_mul, map_mul, hbd, hbt1, hbqt]
  exact (hD.mul (hμ.mul hD)).mul ((hμ.pow 2).mul hQ2)

private noncomputable def coneLocBwd (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    coneLoc K hm4 →ₐ[K] paramLoc K hm4 :=
  IsLocalization.Away.liftAlgHom _ (isUnit_coneLocBwdQuot_reg K hm4)

/-- Explicit $K$-algebra localization equivalence between `(K[U,V] ⧸ (Q,C))_{D T_1 Q_T}` and
`K[V_0..V_{m-2}, r_0..r_{m-4}]_H` for $m \ge 4$. -/
noncomputable def coneLocAlgEquiv (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    Localization.Away (Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K (by omega : 2 ≤ m)))
      ≃ₐ[K] Localization.Away (coneParamH K hm4) := by
  let fwd := coneLocFwd K hm4; let bwd := coneLocBwd K hm4
  have hfwd_app : ∀ p, fwd (algebraMap _ (paramLoc K hm4) p) = coneLocFwd₀ K hm4 p := fun p ↦
    (IsLocalization.Away.liftAlgHom_apply _ _ _).trans (IsLocalization.Away.lift_eq _ _ p)
  have hbwd_app : ∀ q, bwd (algebraMap _ (coneLoc K hm4) q) = coneLocBwdQuot K hm4 q := fun q ↦
    (IsLocalization.Away.liftAlgHom_apply _ _ _).trans (IsLocalization.Away.lift_eq _ _ q)
  refine AlgEquiv.ofAlgHom bwd fwd ?_ ?_
  · refine Localization.algHom_ext (Submonoid.powers (coneParamH K hm4)) ?_
    apply MvPolynomial.algHom_ext; rintro (j | j)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [show Algebra.algHom K (MvPolynomial (paramVar m) K) (paramLoc K hm4) (X (Sum.inl j)) =
        algebraMap _ (paramLoc K hm4) (X (Sum.inl j)) from rfl, hfwd_app]
      simp [coneLocFwd₀, hbwd_app, coneLocBwdQuot_mk, coneLocBwd₀]
    · have hinv : (coneMuB K hm4 *
          algebraMap _ (paramLoc K hm4) (paramD K (by omega : 1 ≤ m))) *
          bwd (coneInvT1 K hm4) = 1 := by
        have h := congrArg bwd (coneT1_mul_inv K hm4)
        rwa [map_mul, map_one, hbwd_app, coneLocBwdQuot_mk, coneLocBwd₀_coneT, paramW_one] at h
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [show Algebra.algHom K (MvPolynomial (paramVar m) K) (paramLoc K hm4) (X (Sum.inr j)) =
        algebraMap _ (paramLoc K hm4) (X (Sum.inr j)) from rfl, hfwd_app]
      simp only [coneLocFwd₀, aeval_X, map_mul, hbwd_app, coneLocBwdQuot_mk, coneLocBwd₀_coneT,
        paramW_mid, map_mul]
      change _ = algebraMap (MvPolynomial (paramVar m) K) (paramLoc K hm4) (X (Sum.inr j))
      linear_combination (norm := ring)
        algebraMap (MvPolynomial (paramVar m) K) (paramLoc K hm4) (X (Sum.inr j)) * hinv
  · refine Localization.algHom_ext (Submonoid.powers _) ?_
    apply Ideal.Quotient.algHom_ext K; apply MvPolynomial.algHom_ext
    have hμ_fwd : fwd (coneMuB K hm4) * (coneInvT1 K hm4 *
        algebraMap _ (coneLoc K hm4)
          (Ideal.Quotient.mk (coneIdeal K m) (coneD K (by omega : 1 ≤ m)))) = 1 := by
      have hlin : coneMuB K hm4 * algebraMap _ (paramLoc K hm4) (paramQ2 K hm4) +
          algebraMap _ (paramLoc K hm4) (paramL1 K hm4) = 0 := by
        dsimp only [coneMuB]
        linear_combination -algebraMap _ (paramLoc K hm4) (paramL1 K hm4) * paramQ2_mul_inv K hm4
      have hf := congrArg fwd hlin
      rw [map_add, map_mul, map_zero, hfwd_app, hfwd_app, coneLocFwd₀_paramQ2,
        coneLocFwd₀_paramL1] at hf
      obtain ⟨hu_d, hu_qt⟩ := isUnit_coneReg_parts K hm4
      have hu_inv : IsUnit (coneInvT1 K hm4) :=
        isUnit_of_mul_eq_one (M := coneLoc K hm4) ((mul_comm _ _).trans (coneT1_mul_inv K hm4))
      refine sub_eq_zero.mp (((hu_qt.mul hu_inv).mul hu_d).mul_left_eq_zero.mp ?_)
      linear_combination hf
    rintro (j | j)
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [show Algebra.algHom K (coneQuot K m) (coneLoc K hm4) _ = algebraMap _ (coneLoc K hm4) _
        from rfl, hbwd_app, coneLocBwdQuot_mk, coneLocBwd₀, aeval_X, map_add, map_mul, hfwd_app,
        hfwd_app, coneLocFwd₀_paramS, coneLocFwd₀_paramW]
      change _ = algebraMap (coneQuot K m) (coneLoc K hm4) (Ideal.Quotient.mk _ (X (Sum.inl j)))
      rw [show (X (Sum.inl j) : MvPolynomial (coneVar m) K) =
          coneS K m ⟨j.1, by omega⟩ + coneT K m ⟨j.1, by omega⟩ by
          rw [coneT_def, coneU_lt K j.isLt]; ring, map_add, map_add]
      linear_combination (norm := ring) algebraMap _ (coneLoc K hm4)
        (Ideal.Quotient.mk (coneIdeal K m) (coneT K m ⟨j.1, by omega⟩)) * hμ_fwd
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [show Algebra.algHom K (coneQuot K m) (coneLoc K hm4) _ = algebraMap _ (coneLoc K hm4) _
        from rfl, hbwd_app, coneLocBwdQuot_mk, coneLocBwd₀, aeval_X]
      dsimp only; rw [hfwd_app, coneLocFwd₀, aeval_X]

/-- For $m \ge 4$ over any characteristic-zero field $K$, the reduced cone quotient
`MvPolynomial (coneVar m) K ⧸ coneIdeal K m` is an integral domain. -/
theorem isDomain_quotient_coneIdeal (K : Type u) [Field K] [CharZero K] {m : ℕ} (hm4 : 4 ≤ m) :
    IsDomain (MvPolynomial (coneVar m) K ⧸ coneIdeal K m) := by
  let Q_c := MvPolynomial (coneVar m) K ⧸ coneIdeal K m
  let g := Ideal.Quotient.mk (coneIdeal K m) (coneRegElem K (by omega : 2 ≤ m))
  have hg_mem : g ∈ nonZeroDivisors Q_c := by
    have hreg := isSMulRegular_coneRegElem K hm4
    exact mem_nonZeroDivisors_iff.mpr ⟨fun _ hx ↦ hreg (by simpa [smul_eq_mul] using hx),
      fun _ hx ↦ hreg (by simpa [smul_eq_mul, mul_comm] using hx)⟩
  have _ : IsDomain (Localization.Away (coneParamH K hm4)) :=
    IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (coneParamH_ne_zero K hm4)))
  have _ : IsDomain (Localization.Away g) :=
    MulEquiv.isDomain (Localization.Away (coneParamH K hm4)) (coneLocAlgEquiv K hm4).toMulEquiv
  exact Function.Injective.isDomain (algebraMap Q_c (Localization.Away g))
    (IsLocalization.injective (Localization.Away g) (Submonoid.powers_le.mpr hg_mem))

/-- For $m \ge 4$ over any characteristic-zero field $K$, the homogeneous coordinate ring of $X_m$
is an integral domain. -/
theorem isDomain_quotient_affineOrbitIdeal (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) :
    IsDomain (MvPolynomial (Fin (2 * m - 1 + 1)) K ⧸
      (affineOrbitIdeal K (by omega : 1 ≤ m)).toIdeal) :=
  have _ : IsDomain (MvPolynomial (coneVar m) K ⧸ coneIdeal K m) :=
    isDomain_quotient_coneIdeal K hm4
  MulEquiv.isDomain (MvPolynomial (coneVar m) K ⧸ coneIdeal K m)
    (orbitQuotEquivConeQuot K (by omega : 2 ≤ m)).toMulEquiv

end ConeLocalization

/-! ### 2. Integrality and proper variety structure of $X_m$ ($m \ge 4$) -/

section GlobalVariety

/-- For $m \ge 2$, the irrelevant ideal of the homogeneous coordinate ring of $X_m$ is nonzero. -/
theorem irrelevant_affineOrbitIdeal_ne_bot (K : Type u) [Field K] {m : ℕ} (hm2 : 2 ≤ m) :
    HomogeneousIdeal.irrelevant (affineOrbitIdeal K (by omega : 1 ≤ m)).quotientGrading ≠ ⊥ := by
  let hm1 : 1 ≤ m := (by omega); let k₀ := projCoordEquiv hm1 (uCoord ⟨0, by omega⟩)
  let x₀ := Ideal.Quotient.mk (affineOrbitIdeal K hm1).toIdeal (X k₀ : MvPolynomial _ K)
  have hx₀_mem : x₀ ∈ HomogeneousIdeal.irrelevant (affineOrbitIdeal K hm1).quotientGrading :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
      ((affineOrbitIdeal K hm1).mk_X_mem_quotientGrading k₀)
  have hx₀_ne : x₀ ≠ 0 := fun hx0 ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx0
    let u₀ : Fin m → K := Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1
    let w := joinUV u₀ 0 ∘ (projCoordEquiv hm1).symm
    have hle : (affineOrbitIdeal K hm1).toIdeal ≤ RingHom.ker (aeval w).toRingHom := by
      rw [toIdeal_affineOrbitIdeal, Ideal.span_le]; rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        pteForm_apply]
      change MvPolynomial.eval w (rename (projCoordEquiv hm1) (pteFormPoly m j)) = 0
      rw [eval_rename, show w ∘ projCoordEquiv hm1 = joinUV u₀ 0 by ext k; simp [w]]
      refine (forall_eval_pteFormPoly_eq_zero_iff u₀ 0).mpr ?_ j
      rw [isPTEUV_iff]; exact ⟨by simp [u₀, Finset.sum_sub_distrib], by simp, by simp, by simp⟩
    have h0 : aeval w (X k₀) = 0 := RingHom.mem_ker.mp (hle hx0)
    simp [k₀, w, u₀, show (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff]] at h0
  exact fun hbot ↦ hx₀_ne (by rw [hbot] at hx₀_mem; exact hx₀_mem)

/-- For $m \ge 4$ over any characteristic-zero field $K$, `affineOrbitSchemeOver K hm` is an
integral scheme. -/
theorem isIntegral_affineOrbitSchemeOver (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : IsIntegral (affineOrbitSchemeOver K (by omega : 1 ≤ m)) := by
  have _ : IsDomain (MvPolynomial (Fin (2 * m - 1 + 1)) K ⧸
      (affineOrbitIdeal K (by omega : 1 ≤ m)).toIdeal) :=
    isDomain_quotient_affineOrbitIdeal K hm4
  rw [affineOrbitSchemeOver_def]
  exact Proj.isIntegral_of_isDomain _ (irrelevant_affineOrbitIdeal_ne_bot K (by omega : 2 ≤ m))

/-- For $m \ge 4$, the rational projective variety of affine orbits `affineOrbitScheme hm` is an
integral scheme. -/
theorem isIntegral_affineOrbitScheme {m : ℕ} (hm4 : 4 ≤ m) :
    IsIntegral (affineOrbitScheme (by omega : 1 ≤ m)) :=
  isIntegral_affineOrbitSchemeOver ℚ hm4

/-- For $m \ge 4$ over any characteristic-zero field $K$, `affineOrbitSchemeOver K hm` is a
proper algebraic variety over $K$. -/
theorem isProperVarietyOver_affineOrbitSchemeOver (K : Type u) [Field K] [CharZero K] {m : ℕ}
    (hm4 : 4 ≤ m) : (affineOrbitSchemeOver K (by omega : 1 ≤ m)).IsProperVarietyOver K :=
  have _ : IsIntegral (affineOrbitSchemeOver K (by omega : 1 ≤ m)) :=
    isIntegral_affineOrbitSchemeOver K hm4
  Scheme.IsProperVarietyOver.of_isProper K

/-- For $m \ge 4$, `affineOrbitScheme hm` is a proper algebraic variety over $\mathbb{Q}$. -/
theorem isProperVarietyOver_affineOrbitScheme {m : ℕ} (hm4 : 4 ≤ m) :
    (affineOrbitScheme (by omega : 1 ≤ m)).IsProperVarietyOver ℚ :=
  isProperVarietyOver_affineOrbitSchemeOver ℚ hm4

end GlobalVariety

end Papers.arxiv_2610_26092

end
