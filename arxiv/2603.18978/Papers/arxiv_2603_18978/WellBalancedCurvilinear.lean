module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, "On
   Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
   Nonconservative Hyperbolic Systems", arXiv:2603.18978, https://arxiv.org/abs/2603.18978v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha,
"On Affordable High-Order Entropy-Conservative/Stable and Well-Balanced Methods for
Nonconservative Hyperbolic Systems", arXiv:2603.18978 (v3), https://arxiv.org/abs/2603.18978v3.
Original paper copyright (c) 2026 Marco Artiano, Hendrik Ranocha, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2603_18978.SBPGLL2D
public import Papers.arxiv_2603_18978.WellBalanced

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvilinear SBP Well-Balancedness and Multi-Term Curved-Mesh Witnesses

Formalization of Theorem 6.6 and the curvilinear well-balancedness remark
for shallow-water and hyperbolized Sainte-Marie steady states in Section 6.1 of Artiano–Ranocha
(`arXiv:2603.18978v3`, lines 230–261) under standard Lean axioms.

## Main declarations

* **Single-parameter curvilinear SBP well-balancedness**:
  `IsMultidimNCConvexWellBalancedRight`, `IsMultidimNCConvexWellBalanced`,
  `sbpBoundaryFluxDir_eq_mul_flux_of_wellBalanced`, `sbpCurvilinearVol_eq_zero_of_wellBalanced`,
  `sbpCurvilinearMassSurf_eq_zero_of_wellBalanced`, `sbpCurvilinearSurf_eq_zero_of_wellBalanced`,
  `sbpCurvilinear_wellBalanced`, `sbpCartesian_wellBalanced`,
  `sbpCurvilinear_gll2D_sw_lakeAtRest_wellBalanced`.
* **Multi-term curvilinear SBP extension and Sainte-Marie curved-mesh witness**:
  `IsNCMultiConvexWellBalancedRight`, `IsNCMultiConvexWellBalancedLeft`,
  `IsNCMultiConvexWellBalanced`, `fvNCMultiConvex_isFVWellBalanced_iff`,
  `sbpCurvilinearMultiVolTerm`, `sbpCurvilinearMultiVol`, `sbpMultiBoundaryFluxDir`,
  `sbpCurvilinearMultiMassSurf`, `sbpCurvilinearMultiSurf`, `sbpCurvilinearMultiRHS`,
  `sbpCurvilinearMulti_wellBalanced`, `sbpCurvilinearMulti_gll2D_sm_lakeAtRest_wellBalanced`.

## Source correspondence

* `6_sbp_curvilinear.tex` (Section 6.1, Theorem 6.6 and lines 231–260):
  `sbpCurvilinearVol_eq_zero_of_wellBalanced`, `sbpCurvilinearSurf_eq_zero_of_wellBalanced`,
  `sbpCurvilinear_wellBalanced`, `sbpCartesian_wellBalanced`,
  `sbpCurvilinear_gll2D_sw_lakeAtRest_wellBalanced`, `sbpCurvilinearMulti_wellBalanced`,
  `sbpCurvilinearMulti_gll2D_sm_lakeAtRest_wellBalanced`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18978

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Curvilinear SBP Well-Balancedness (Theorem 6.6) -/

section CurvilinearWellBalanced

variable {d N Nb n m : ℕ}

/-- Multidimensional right-interface two-point well-balanced condition on `S`. -/
@[expose] def IsMultidimNCConvexWellBalancedRight (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ l : Fin d, IsNCConvexWellBalancedRight S α (f l) (H l) (g l) (fNum l) (HNum l)

theorem isMultidimNCConvexWellBalancedRight_def (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsMultidimNCConvexWellBalancedRight S α f H g fNum HNum =
      ∀ l : Fin d, IsNCConvexWellBalancedRight S α (f l) (H l) (g l) (fNum l) (HNum l) := rfl

@[simp, grind =]
theorem isMultidimNCConvexWellBalancedRight_iff (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsMultidimNCConvexWellBalancedRight S α f H g fNum HNum ↔
      ∀ l : Fin d, IsNCConvexWellBalancedRight S α (f l) (H l) (g l) (fNum l) (HNum l) := Iff.rfl

/-- Multidimensional two-point well-balanced condition (both right and left interfaces) on `S`. -/
@[expose] def IsMultidimNCConvexWellBalanced (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ l : Fin d, IsNCConvexWellBalanced S α (f l) (H l) (g l) (fNum l) (HNum l)

theorem isMultidimNCConvexWellBalanced_def (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsMultidimNCConvexWellBalanced S α f H g fNum HNum =
      ∀ l : Fin d, IsNCConvexWellBalanced S α (f l) (H l) (g l) (fNum l) (HNum l) := rfl

@[simp, grind =]
theorem isMultidimNCConvexWellBalanced_iff (S : Set (Fin n → ℝ)) (α : ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (g : Fin d → (Fin n → ℝ) → (Fin m → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) :
    IsMultidimNCConvexWellBalanced S α f H g fNum HNum ↔
      ∀ l : Fin d, IsNCConvexWellBalanced S α (f l) (H l) (g l) (fNum l) (HNum l) := Iff.rfl

/-- At any boundary node with normal weight `s ∈ ℝ`, a two-point well-balanced flux pair collapses
`sbpBoundaryFluxDir` identically to `s • f uInt`. -/
theorem sbpBoundaryFluxDir_eq_mul_flux_of_wellBalanced {S : Set (Fin n → ℝ)} (α s : ℝ)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hWB : IsNCConvexWellBalanced S α f H g fNum HNum)
    {uInt uExt : Fin n → ℝ} (hInt : uInt ∈ S) (hExt : uExt ∈ S) :
    sbpBoundaryFluxDir α s fNum H HNum g uInt uExt = s • f uInt := by
  simp only [sbpBoundaryFluxDir_apply, orientedLeft_apply, orientedRight_apply]
  split_ifs with hs
  · rw [abs_of_nonneg hs]
    have hR := hWB.1 uInt hInt uExt hExt
    ext c
    have hc := congr_fun hR c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
    linear_combination s * hc
  · rw [abs_of_neg (not_le.mp hs)]
    have hL := hWB.2 uExt hExt uInt hInt
    ext c
    have hc := congr_fun hL c
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hc ⊢
    linear_combination (-s) * hc

/-- Curvilinear SBP volume well-balancedness: under constant exactness `∑ k, D j i k = 0`,
discrete metric identities, and right-interface well-balancedness of `(fVol, HVol)` on `S`, the
curvilinear volume term vanishes identically for every nodal state `u` taking values in `S`. -/
theorem sbpCurvilinearVol_eq_zero_of_wellBalanced {S : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {metric : Fin d → Fin d → Fin N → ℝ}
    (hD : ∀ (j : Fin d) (i : Fin N), ∑ k : Fin N, D j i k = 0)
    (hM : IsDiscreteMetricIdentity D metric)
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hWB : IsMultidimNCConvexWellBalancedRight S α f H g fVol HVol)
    {u : Fin N → Fin n → ℝ} (hu : ∀ i : Fin N, u i ∈ S) :
    sbpCurvilinearVol α D metric fVol H HVol g u = 0 := by
  ext i c
  simp only [sbpCurvilinearVol_apply, sbpCurvilinearVolTerm_apply, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hterm : ∀ j l : Fin d,
      (∑ k : Fin N, 2 * D j i k * scalarMean (metric j l i) (metric j l k) *
          fVol l (u i) (u k) c) +
        α * (∑ k : Fin N, D j i k * scalarMean (metric j l i) (metric j l k) *
          (HVol l (u i) (u k) *ᵥ vecJump (g l (u i)) (g l (u k))) c) +
        (1 - α) * (∑ k : Fin N, D j i k * scalarMean (metric j l i) (metric j l k) *
          (H l (u i) *ᵥ vecJump (g l (u i)) (g l (u k))) c) =
      f l (u i) c * ((∑ k : Fin N, D j i k * metric j l k) +
        metric j l i * ∑ k : Fin N, D j i k) := fun j l ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hR := congr_fun (hWB l (u i) (hu i) (u k) (hu k)) c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hR
    rw [scalarMean_apply]
    linear_combination (D j i k * (metric j l k + metric j l i)) * hR
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hM.sum_eq_zero l i,
    Finset.sum_eq_zero fun j _ ↦ by rw [hD j i, mul_zero], add_zero, mul_zero]

/-- Curvilinear SBP mass-weighted surface well-balancedness: whenever the surface fluxes
`(fNum, HNum)` satisfy `IsMultidimNCConvexWellBalanced` on `S`, `sbpCurvilinearMassSurf` vanishes
identically for all interior and exterior states taking values in `S`. -/
theorem sbpCurvilinearMassSurf_eq_zero_of_wellBalanced {S : Set (Fin n → ℝ)} (α : ℝ)
    (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hWB : IsMultidimNCConvexWellBalanced S α f H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ S) (huExt : ∀ b : Fin Nb, uExt b ∈ S) :
    sbpCurvilinearMassSurf α bndNode bW nRef metric f fNum H HNum g u uExt = 0 := by
  ext i c
  simp only [sbpCurvilinearMassSurf_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have h1 :
      ∑ b : Fin Nb, (if bndNode b = i then
          bW b • ∑ l : Fin d,
            sbpBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
              (fNum l) (H l) (HNum l) (g l) (u (bndNode b)) (uExt b)
        else 0) c =
      ∑ b : Fin Nb, if bndNode b = i then
          bW b * ∑ l : Fin d, curvilinearBndNormal bndNode nRef metric l b * f l (u i) c
        else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hbi : bndNode b = i
    · subst hbi
      simp only [↓reduceIte, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [sbpBoundaryFluxDir_eq_mul_flux_of_wellBalanced α _ (hWB l) (hu (bndNode b)) (huExt b)]
      simp
    · simp [hbi]
  have h2 :
      ∑ j : Fin d,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
            nodalBoundaryMatrix bndNode) i i *
            (∑ l : Fin d, metric j l i * f l (u i) c) =
      ∑ b : Fin Nb, if bndNode b = i then
          bW b * ∑ l : Fin d, curvilinearBndNormal bndNode nRef metric l b * f l (u i) c
        else 0 := by
    simp_rw [nodalBoundaryMatrix_boundaryOp_diag, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hbi : bndNode b = i
    · subst hbi
      simp only [↓reduceIte, curvilinearBndNormal_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [hbi]
  rw [h1, h2, sub_self]

/-- Curvilinear SBP surface well-balancedness. -/
theorem sbpCurvilinearSurf_eq_zero_of_wellBalanced {S : Set (Fin n → ℝ)} (α : ℝ)
    (mW : Fin N → ℝ) (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hWB : IsMultidimNCConvexWellBalanced S α f H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ S) (huExt : ∀ b : Fin Nb, uExt b ∈ S) :
    sbpCurvilinearSurf α mW bndNode bW nRef metric f fNum H HNum g u uExt = 0 := by
  ext i c
  rw [sbpCurvilinearSurf_apply,
    sbpCurvilinearMassSurf_eq_zero_of_wellBalanced α bndNode bW nRef metric hWB hu huExt]
  simp

/-- Main curvilinear SBP well-balancedness theorem: for any multidimensional SBP operator with
discrete metric identities, well-balanced volume fluxes, and well-balanced surface fluxes on `S`,
the curvilinear semi-discretization preserves every steady state in `S` identically
(`sbpCurvilinearRHS = 0`). -/
theorem sbpCurvilinear_wellBalanced {p : ℕ} {S : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nRef : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ} {metric : Fin d → Fin d → Fin N → ℝ}
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nRef j)) nodes)
    (hM : IsDiscreteMetricIdentity D metric)
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hVolWB : IsMultidimNCConvexWellBalancedRight S α f H g fVol HVol)
    (hSurfWB : IsMultidimNCConvexWellBalanced S α f H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ S) (huExt : ∀ b : Fin Nb, uExt b ∈ S) :
    sbpCurvilinearRHS α D mW bndNode bW nRef metric f fVol fNum H HVol HNum g u uExt = 0 := by
  ext i c
  rw [sbpCurvilinearRHS_apply,
    sbpCurvilinearVol_eq_zero_of_wellBalanced α hSBP.row_sum_eq_zero hM hVolWB hu,
    sbpCurvilinearSurf_eq_zero_of_wellBalanced α mW bndNode bW nRef metric hSurfWB hu huExt]
  simp

/-- Cartesian specialization of `sbpCurvilinear_wellBalanced`. -/
theorem sbpCartesian_wellBalanced {p : ℕ} {S : Set (Fin n → ℝ)} (α : ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nRef : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ}
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nRef j)) nodes)
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)}
    {H : Fin d → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    {g : Fin d → (Fin n → ℝ) → (Fin m → ℝ)}
    {fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HVol HNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ}
    (hVolWB : IsMultidimNCConvexWellBalancedRight S α f H g fVol HVol)
    (hSurfWB : IsMultidimNCConvexWellBalanced S α f H g fNum HNum)
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ S) (huExt : ∀ b : Fin Nb, uExt b ∈ S) :
    sbpCartesianRHS α D mW bndNode bW nRef f fVol fNum H HVol HNum g u uExt = 0 := by
  rw [← sbpCurvilinearRHS_cartesianMetric]
  exact sbpCurvilinear_wellBalanced α hSBP
    (isDiscreteMetricIdentity_cartesianMetric hSBP.row_sum_eq_zero) hVolWB hSurfWB hu huExt

/-- Arbitrary-order (`P ≥ 1`) curved 2D GLL well-balancedness witness for the shallow-water
lake-at-rest steady state (`IsLakeAtRestSW H₀`) on any curved geometry `(X, Y)`. -/
theorem sbpCurvilinear_gll2D_sw_lakeAtRest_wellBalanced {P : ℕ} (hP : 1 ≤ P)
    (g_grav α H₀ : ℝ) (X Y : Fin ((P + 1) * (P + 1)) → ℝ)
    {u : Fin ((P + 1) * (P + 1)) → Fin 3 → ℝ} {uExt : Fin (4 * (P + 1)) → Fin 3 → ℝ}
    (hu : ∀ i, IsLakeAtRestSW H₀ (u i)) (huExt : ∀ b, IsLakeAtRestSW H₀ (uExt b)) :
    let D := gll2DDiff P
    let metric := curvilinearMetric2D (D 0 *ᵥ X) (D 1 *ᵥ X) (D 0 *ᵥ Y) (D 1 *ᵥ Y)
    sbpCurvilinearRHS α D (gll2DMassWeights P) (gll2DBndNode P) (gll2DBndWeights P)
      (gll2DBndNormal P) metric (fun _ ↦ swFlux g_grav) (fun _ ↦ swNumFlux g_grav α)
      (fun _ ↦ swNumFlux g_grav α) (fun _ ↦ swNCMat g_grav) (fun _ ↦ swNCNumMat g_grav)
      (fun _ ↦ swNCNumMat g_grav) (fun _ ↦ swNCVar) u uExt = 0 := by
  have hsub : {v : Fin 3 → ℝ | IsLakeAtRestSW H₀ v} ⊆ swDomain := fun _ hv ↦ hv.1
  have hR : IsNCConvexWellBalancedRight {v | IsLakeAtRestSW H₀ v} α (swFlux g_grav)
      (swNCMat g_grav) swNCVar (swNumFlux g_grav α) (swNCNumMat g_grav) :=
    fun _ hM _ hP ↦ sw_wellBalanced_right_interface g_grav α H₀ hM hP
  have hWB : IsNCConvexWellBalanced {v | IsLakeAtRestSW H₀ v} α (swFlux g_grav) (swNCMat g_grav)
      swNCVar (swNumFlux g_grav α) (swNCNumMat g_grav) :=
    ⟨hR, hR.isNCConvexWellBalancedLeft_of_symm
      ((isSymmetricFlux_swNumFlux g_grav α).mono hsub)
      ((isSymmetricFlux_swNCNumMat g_grav).mono hsub)⟩
  exact sbpCurvilinear_wellBalanced (S := {v | IsLakeAtRestSW H₀ v}) α
    (isMultidimSBPOperator_gll2D hP)
    (isDiscreteMetricIdentity_curvilinearMetric2D_of_comm (gll2DDiff_comm P) X Y)
    (fun _ ↦ hR) (fun _ ↦ hWB) hu huExt

end CurvilinearWellBalanced

/-! ### 2. Multi-Term Curvilinear SBP Extension and Sainte-Marie Witness -/

section MultiTermCurvilinearWB

variable {d N Nb n K : ℕ}

/-- Multi-term right-interface two-point well-balanced condition on `S`. -/
@[expose] def IsNCMultiConvexWellBalancedRight (S : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ uMinus ∈ S, ∀ uPlus ∈ S,
    fNum uMinus uPlus + ∑ r : Fin K,
        ((α r / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • HkNum r uMinus uPlus) +
          ((1 - α r) / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • Hk r uMinus)) =
      f uMinus

theorem isNCMultiConvexWellBalancedRight_def (S : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexWellBalancedRight S α f Hk HkNum gk fNum =
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        fNum uMinus uPlus + ∑ r : Fin K,
            ((α r / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • HkNum r uMinus uPlus) +
              ((1 - α r) / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • Hk r uMinus)) =
          f uMinus := rfl

@[simp, grind =]
theorem isNCMultiConvexWellBalancedRight_iff (S : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexWellBalancedRight S α f Hk HkNum gk fNum ↔
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        fNum uMinus uPlus + ∑ r : Fin K,
            ((α r / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • HkNum r uMinus uPlus) +
              ((1 - α r) / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • Hk r uMinus)) =
          f uMinus := Iff.rfl

/-- Multi-term left-interface two-point well-balanced condition on `S`. -/
@[expose] def IsNCMultiConvexWellBalancedLeft (S : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ uMinus ∈ S, ∀ uPlus ∈ S,
    -fNum uMinus uPlus + ∑ r : Fin K,
        ((α r / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • HkNum r uMinus uPlus) +
          ((1 - α r) / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • Hk r uPlus)) =
      -f uPlus

theorem isNCMultiConvexWellBalancedLeft_def (S : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexWellBalancedLeft S α f Hk HkNum gk fNum =
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        -fNum uMinus uPlus + ∑ r : Fin K,
            ((α r / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • HkNum r uMinus uPlus) +
              ((1 - α r) / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • Hk r uPlus)) =
          -f uPlus := rfl

@[simp, grind =]
theorem isNCMultiConvexWellBalancedLeft_iff (S : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexWellBalancedLeft S α f Hk HkNum gk fNum ↔
      ∀ uMinus ∈ S, ∀ uPlus ∈ S,
        -fNum uMinus uPlus + ∑ r : Fin K,
            ((α r / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • HkNum r uMinus uPlus) +
              ((1 - α r) / 2) • (scalarJump (gk r uMinus) (gk r uPlus) • Hk r uPlus)) =
          -f uPlus := Iff.rfl

/-- Combined multi-term two-point well-balanced condition on `S`. -/
@[expose] def IsNCMultiConvexWellBalanced (S : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  IsNCMultiConvexWellBalancedRight S α f Hk HkNum gk fNum ∧
    IsNCMultiConvexWellBalancedLeft S α f Hk HkNum gk fNum

theorem isNCMultiConvexWellBalanced_def (S : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexWellBalanced S α f Hk HkNum gk fNum =
      (IsNCMultiConvexWellBalancedRight S α f Hk HkNum gk fNum ∧
        IsNCMultiConvexWellBalancedLeft S α f Hk HkNum gk fNum) := rfl

@[simp, grind =]
theorem isNCMultiConvexWellBalanced_iff (S : Set (Fin n → ℝ)) (α : Fin K → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsNCMultiConvexWellBalanced S α f Hk HkNum gk fNum ↔
      IsNCMultiConvexWellBalancedRight S α f Hk HkNum gk fNum ∧
        IsNCMultiConvexWellBalancedLeft S α f Hk HkNum gk fNum := Iff.rfl

/-- Finite-volume well-balanced characterization for `fvNCMultiConvexCellRHS`. -/
theorem fvNCMultiConvex_isFVWellBalanced_iff {S : Set (Fin n → ℝ)} (α : Fin K → ℝ)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ)
    {fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hfcons : IsConsistentFlux S f fNum) :
    IsFVWellBalanced S (fun Δx ↦ fvNCMultiConvexCellRHS Δx α fNum Hk HkNum gk) ↔
      IsNCMultiConvexWellBalanced S α f Hk HkNum gk fNum := by
  rw [show (fun Δx ↦ fvNCMultiConvexCellRHS Δx α fNum Hk HkNum gk) =
      fun Δx uM u0 uP ↦ -(Δx⁻¹) • (fNum u0 uP - fNum uM u0 +
        ∑ r : Fin K,
          ((α r / 2) • (scalarJump (gk r u0) (gk r uP) • HkNum r u0 uP +
              scalarJump (gk r uM) (gk r u0) • HkNum r uM u0) +
            ((1 - α r) / 2) • ((scalarJump (gk r u0) (gk r uP) +
              scalarJump (gk r uM) (gk r u0)) • Hk r u0))) by rfl,
    isFVWellBalanced_neg_inv_smul_iff, isNCMultiConvexWellBalanced_iff]
  constructor
  · intro h
    refine ⟨fun uMinus huM uPlus huP ↦ ?_, fun uMinus huM uPlus huP ↦ ?_⟩
    · have hM := h uMinus huM uMinus huM uPlus huP
      rw [hfcons.apply huM] at hM
      ext c
      have hc := congr_fun hM c
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, scalarJump_self, zero_mul, add_zero] at hc ⊢
      linarith
    · have hP := h uMinus huM uPlus huP uPlus huP
      rw [hfcons.apply huP] at hP
      ext c
      have hc := congr_fun hP c
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, scalarJump_self, zero_mul, zero_add] at hc ⊢
      linarith
  · rintro ⟨hR, hL⟩ uMinus huM u0 hu0 uPlus huP
    have h1 := hR u0 hu0 uPlus huP
    have h2 := hL uMinus huM u0 hu0
    ext c
    have hc1 := congr_fun h1 c
    have hc2 := congr_fun h2 c
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hc1 hc2 ⊢
    have hsum :
        (∑ r : Fin K, (α r / 2 * (scalarJump (gk r u0) (gk r uPlus) * HkNum r u0 uPlus c +
              scalarJump (gk r uMinus) (gk r u0) * HkNum r uMinus u0 c) +
            (1 - α r) / 2 * ((scalarJump (gk r u0) (gk r uPlus) +
              scalarJump (gk r uMinus) (gk r u0)) * Hk r u0 c))) =
          (∑ r : Fin K, (α r / 2 * (scalarJump (gk r u0) (gk r uPlus) * HkNum r u0 uPlus c) +
              (1 - α r) / 2 * (scalarJump (gk r u0) (gk r uPlus) * Hk r u0 c))) +
          (∑ r : Fin K, (α r / 2 * (scalarJump (gk r uMinus) (gk r u0) * HkNum r uMinus u0 c) +
              (1 - α r) / 2 * (scalarJump (gk r uMinus) (gk r u0) * Hk r u0 c))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith

/-- Single reference/physical direction `(j, l)` multi-term curvilinear SBP volume term. -/
@[expose]
noncomputable def sbpCurvilinearMultiVolTerm (α : Fin K → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (nJL : Fin N → ℝ) (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkVol : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (u : Fin N → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  (∑ k : Fin N, (2 * D i k * scalarMean (nJL i) (nJL k)) • fVol (u i) (u k)) +
    ∑ r : Fin K,
      (α r • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k) *
          scalarJump (gk r (u i)) (gk r (u k))) • HkVol r (u i) (u k)) +
        (1 - α r) • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k) *
          scalarJump (gk r (u i)) (gk r (u k))) • Hk r (u i)))

theorem sbpCurvilinearMultiVolTerm_def (α : Fin K → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (nJL : Fin N → ℝ) (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkVol : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (u : Fin N → Fin n → ℝ) :
    sbpCurvilinearMultiVolTerm α D nJL fVol Hk HkVol gk u = fun i ↦
      (∑ k : Fin N, (2 * D i k * scalarMean (nJL i) (nJL k)) • fVol (u i) (u k)) +
        ∑ r : Fin K,
          (α r • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k) *
              scalarJump (gk r (u i)) (gk r (u k))) • HkVol r (u i) (u k)) +
            (1 - α r) • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k) *
              scalarJump (gk r (u i)) (gk r (u k))) • Hk r (u i))) := rfl

@[simp, grind =]
theorem sbpCurvilinearMultiVolTerm_apply (α : Fin K → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (nJL : Fin N → ℝ) (fVol : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkVol : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearMultiVolTerm α D nJL fVol Hk HkVol gk u i =
      (∑ k : Fin N, (2 * D i k * scalarMean (nJL i) (nJL k)) • fVol (u i) (u k)) +
        ∑ r : Fin K,
          (α r • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k) *
              scalarJump (gk r (u i)) (gk r (u k))) • HkVol r (u i) (u k)) +
            (1 - α r) • (∑ k : Fin N, (D i k * scalarMean (nJL i) (nJL k) *
              scalarJump (gk r (u i)) (gk r (u k))) • Hk r (u i))) := rfl

/-- Total `d`-dimensional multi-term curvilinear SBP volume operator. -/
@[expose]
noncomputable def sbpCurvilinearMultiVol (α : Fin K → ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkVol : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ) (u : Fin N → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  ∑ j : Fin d, ∑ l : Fin d,
    sbpCurvilinearMultiVolTerm α (D j) (metric j l) (fVol l) (Hk l) (HkVol l) (gk l) u i

theorem sbpCurvilinearMultiVol_def (α : Fin K → ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkVol : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ) (u : Fin N → Fin n → ℝ) :
    sbpCurvilinearMultiVol α D metric fVol Hk HkVol gk u = fun i ↦
      ∑ j : Fin d, ∑ l : Fin d,
        sbpCurvilinearMultiVolTerm α (D j) (metric j l) (fVol l) (Hk l) (HkVol l) (gk l) u i := rfl

@[simp, grind =]
theorem sbpCurvilinearMultiVol_apply (α : Fin K → ℝ) (D : Fin d → Matrix (Fin N) (Fin N) ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (fVol : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkVol : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ) (u : Fin N → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearMultiVol α D metric fVol Hk HkVol gk u i =
      ∑ j : Fin d, ∑ l : Fin d,
        sbpCurvilinearMultiVolTerm α (D j) (metric j l) (fVol l) (Hk l) (HkVol l) (gk l) u i := rfl

/-- Directional multi-term surface numerical flux at a boundary node with normal weight `s`. -/
@[expose] noncomputable def sbpMultiBoundaryFluxDir (α : Fin K → ℝ) (s : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (uInt uExt : Fin n → ℝ) : Fin n → ℝ :=
  let uL := orientedLeft s uInt uExt
  let uR := orientedRight s uInt uExt
  s • fNum uL uR + ∑ r : Fin K,
    (((α r / 2) * |s| * scalarJump (gk r uL) (gk r uR)) • HkNum r uL uR +
      (((1 - α r) / 2) * |s| * scalarJump (gk r uL) (gk r uR)) • Hk r uInt)

theorem sbpMultiBoundaryFluxDir_def (α : Fin K → ℝ) (s : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) :
    sbpMultiBoundaryFluxDir α s fNum Hk HkNum gk = fun uInt uExt ↦
      let uL := orientedLeft s uInt uExt
      let uR := orientedRight s uInt uExt
      s • fNum uL uR + ∑ r : Fin K,
        (((α r / 2) * |s| * scalarJump (gk r uL) (gk r uR)) • HkNum r uL uR +
          (((1 - α r) / 2) * |s| * scalarJump (gk r uL) (gk r uR)) • Hk r uInt) := rfl

@[simp, grind =]
theorem sbpMultiBoundaryFluxDir_apply (α : Fin K → ℝ) (s : ℝ)
    (fNum : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin K → (Fin n → ℝ) → ℝ) (uInt uExt : Fin n → ℝ) :
    sbpMultiBoundaryFluxDir α s fNum Hk HkNum gk uInt uExt =
      let uL := orientedLeft s uInt uExt
      let uR := orientedRight s uInt uExt
      s • fNum uL uR + ∑ r : Fin K,
        (((α r / 2) * |s| * scalarJump (gk r uL) (gk r uR)) • HkNum r uL uR +
          (((1 - α r) / 2) * |s| * scalarJump (gk r uL) (gk r uR)) • Hk r uInt) := rfl

/-- Mass-weighted multi-term curvilinear SBP surface operator `M * SURF`. -/
@[expose] noncomputable def sbpCurvilinearMultiMassSurf (α : Fin K → ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  (∑ b : Fin Nb, if bndNode b = i then
      bW b • ∑ l : Fin d,
        sbpMultiBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
          (fNum l) (Hk l) (HkNum l) (gk l) (u (bndNode b)) (uExt b)
    else 0) -
    ∑ j : Fin d,
      ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
        nodalBoundaryMatrix bndNode) i i •
        (∑ l : Fin d, metric j l i • f l (u i))

theorem sbpCurvilinearMultiMassSurf_def (α : Fin K → ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearMultiMassSurf α bndNode bW nRef metric f fNum Hk HkNum gk u uExt = fun i ↦
      (∑ b : Fin Nb, if bndNode b = i then
          bW b • ∑ l : Fin d,
            sbpMultiBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
              (fNum l) (Hk l) (HkNum l) (gk l) (u (bndNode b)) (uExt b)
        else 0) -
        ∑ j : Fin d,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
            nodalBoundaryMatrix bndNode) i i •
            (∑ l : Fin d, metric j l i • f l (u i)) := rfl

@[simp, grind =]
theorem sbpCurvilinearMultiMassSurf_apply (α : Fin K → ℝ) (bndNode : Fin Nb → Fin N)
    (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ) (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearMultiMassSurf α bndNode bW nRef metric f fNum Hk HkNum gk u uExt i =
      (∑ b : Fin Nb, if bndNode b = i then
          bW b • ∑ l : Fin d,
            sbpMultiBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
              (fNum l) (Hk l) (HkNum l) (gk l) (u (bndNode b)) (uExt b)
        else 0) -
        ∑ j : Fin d,
          ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
            nodalBoundaryMatrix bndNode) i i •
            (∑ l : Fin d, metric j l i • f l (u i)) := rfl

/-- Multi-term curvilinear SBP surface operator `SURF = M⁻¹ (M * SURF)`. -/
@[expose] noncomputable def sbpCurvilinearMultiSurf (α : Fin K → ℝ) (mW : Fin N → ℝ)
    (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  (mW i)⁻¹ • sbpCurvilinearMultiMassSurf α bndNode bW nRef metric f fNum Hk HkNum gk u uExt i

theorem sbpCurvilinearMultiSurf_def (α : Fin K → ℝ) (mW : Fin N → ℝ)
    (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearMultiSurf α mW bndNode bW nRef metric f fNum Hk HkNum gk u uExt = fun i ↦
      (mW i)⁻¹ • sbpCurvilinearMultiMassSurf α bndNode bW nRef metric f fNum Hk HkNum gk u uExt i :=
  rfl

@[simp, grind =]
theorem sbpCurvilinearMultiSurf_apply (α : Fin K → ℝ) (mW : Fin N → ℝ)
    (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearMultiSurf α mW bndNode bW nRef metric f fNum Hk HkNum gk u uExt i =
      (mW i)⁻¹ • sbpCurvilinearMultiMassSurf α bndNode bW nRef metric f fNum Hk HkNum gk u uExt i :=
  rfl

/-- Full multi-term curvilinear SBP semi-discretization right-hand side
`J ∂_t u_i = -VOL_i - SURF_i`. -/
@[expose] noncomputable def sbpCurvilinearMultiRHS (α : Fin K → ℝ)
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ) (mW : Fin N → ℝ)
    (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkVol HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) : Fin n → ℝ :=
  -sbpCurvilinearMultiVol α D metric fVol Hk HkVol gk u i -
    sbpCurvilinearMultiSurf α mW bndNode bW nRef metric f fNum Hk HkNum gk u uExt i

theorem sbpCurvilinearMultiRHS_def (α : Fin K → ℝ)
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ) (mW : Fin N → ℝ)
    (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkVol HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) :
    sbpCurvilinearMultiRHS α D mW bndNode bW nRef metric f fVol fNum Hk HkVol HkNum gk u uExt =
      fun i ↦ -sbpCurvilinearMultiVol α D metric fVol Hk HkVol gk u i -
        sbpCurvilinearMultiSurf α mW bndNode bW nRef metric f fNum Hk HkNum gk u uExt i := rfl

@[simp, grind =]
theorem sbpCurvilinearMultiRHS_apply (α : Fin K → ℝ)
    (D : Fin d → Matrix (Fin N) (Fin N) ℝ) (mW : Fin N → ℝ)
    (bndNode : Fin Nb → Fin N) (bW : Fin Nb → ℝ) (nRef : Fin d → Fin Nb → ℝ)
    (metric : Fin d → Fin d → Fin N → ℝ)
    (f : Fin d → (Fin n → ℝ) → (Fin n → ℝ))
    (fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ))
    (HkVol HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (gk : Fin d → Fin K → (Fin n → ℝ) → ℝ)
    (u : Fin N → Fin n → ℝ) (uExt : Fin Nb → Fin n → ℝ) (i : Fin N) :
    sbpCurvilinearMultiRHS α D mW bndNode bW nRef metric f fVol fNum Hk HkVol HkNum gk u uExt i =
      -sbpCurvilinearMultiVol α D metric fVol Hk HkVol gk u i -
        sbpCurvilinearMultiSurf α mW bndNode bW nRef metric f fNum Hk HkNum gk u uExt i := rfl

/-- Multi-term curvilinear SBP well-balancedness theorem extending curvilinear SBP well-balancedness
to systems with per-term parameters `α : Fin K → ℝ` (such as hyperbolized Sainte-Marie). -/
theorem sbpCurvilinearMulti_wellBalanced {p : ℕ} {S : Set (Fin n → ℝ)} (α : Fin K → ℝ)
    {D : Fin d → Matrix (Fin N) (Fin N) ℝ} {mW : Fin N → ℝ}
    {bndNode : Fin Nb → Fin N} {bW : Fin Nb → ℝ} {nRef : Fin d → Fin Nb → ℝ}
    {nodes : Fin N → Fin d → ℝ} {metric : Fin d → Fin d → Fin N → ℝ}
    (hSBP : IsMultidimSBPOperator p D (Matrix.diagonal mW) (nodalBoundaryMatrix bndNode)
      (Matrix.diagonal bW) (fun j ↦ Matrix.diagonal (nRef j)) nodes)
    (hM : IsDiscreteMetricIdentity D metric)
    {f : Fin d → (Fin n → ℝ) → (Fin n → ℝ)}
    {Hk : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ)}
    {gk : Fin d → Fin K → (Fin n → ℝ) → ℝ}
    {fVol fNum : Fin d → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {HkVol HkNum : Fin d → Fin K → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hVolWB : ∀ l : Fin d,
      IsNCMultiConvexWellBalancedRight S α (f l) (Hk l) (HkVol l) (gk l) (fVol l))
    (hSurfWB : ∀ l : Fin d,
      IsNCMultiConvexWellBalanced S α (f l) (Hk l) (HkNum l) (gk l) (fNum l))
    {u : Fin N → Fin n → ℝ} {uExt : Fin Nb → Fin n → ℝ}
    (hu : ∀ i : Fin N, u i ∈ S) (huExt : ∀ b : Fin Nb, uExt b ∈ S) :
    sbpCurvilinearMultiRHS α D mW bndNode bW nRef metric f fVol fNum Hk HkVol HkNum gk u uExt =
      0 := by
  have hvol : sbpCurvilinearMultiVol α D metric fVol Hk HkVol gk u = 0 := by
    ext i c
    simp only [sbpCurvilinearMultiVol_apply, sbpCurvilinearMultiVolTerm_apply, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hterm : ∀ j l : Fin d,
        (∑ k : Fin N, 2 * D j i k * scalarMean (metric j l i) (metric j l k) *
            fVol l (u i) (u k) c) +
          ∑ r : Fin K,
            (α r * (∑ k : Fin N, D j i k * scalarMean (metric j l i) (metric j l k) *
                scalarJump (gk l r (u i)) (gk l r (u k)) * HkVol l r (u i) (u k) c) +
              (1 - α r) * (∑ k : Fin N, D j i k * scalarMean (metric j l i) (metric j l k) *
                scalarJump (gk l r (u i)) (gk l r (u k)) * Hk l r (u i) c)) =
        f l (u i) c * ((∑ k : Fin N, D j i k * metric j l k) +
          metric j l i * ∑ k : Fin N, D j i k) := fun j l ↦ by
      have hcomm :
          ∑ r : Fin K,
              (α r * (∑ k : Fin N, D j i k * scalarMean (metric j l i) (metric j l k) *
                  scalarJump (gk l r (u i)) (gk l r (u k)) * HkVol l r (u i) (u k) c) +
                (1 - α r) * (∑ k : Fin N, D j i k * scalarMean (metric j l i) (metric j l k) *
                  scalarJump (gk l r (u i)) (gk l r (u k)) * Hk l r (u i) c)) =
            ∑ k : Fin N, (2 * D j i k * scalarMean (metric j l i) (metric j l k)) *
              ∑ r : Fin K,
                (α r / 2 * (scalarJump (gk l r (u i)) (gk l r (u k)) * HkVol l r (u i) (u k) c) +
                  (1 - α r) / 2 * (scalarJump (gk l r (u i)) (gk l r (u k)) * Hk l r (u i) c)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hcomm, ← Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hR := congr_fun (hVolWB l (u i) (hu i) (u k) (hu k)) c
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hR
      rw [scalarMean_apply]
      linear_combination (D j i k * (metric j l k + metric j l i)) * hR
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hM.sum_eq_zero l i,
      Finset.sum_eq_zero fun j _ ↦ by rw [hSBP.row_sum_eq_zero j i, mul_zero], add_zero, mul_zero]
  have hsurf : sbpCurvilinearMultiMassSurf α bndNode bW nRef metric f fNum Hk HkNum gk u uExt =
      0 := by
    have hdir : ∀ (l : Fin d) (s : ℝ) (uInt uExt' : Fin n → ℝ),
        uInt ∈ S → uExt' ∈ S →
        sbpMultiBoundaryFluxDir α s (fNum l) (Hk l) (HkNum l) (gk l) uInt uExt' =
          s • f l uInt := fun l s uInt uExt' hInt hExt' ↦ by
      simp only [sbpMultiBoundaryFluxDir_apply, orientedLeft_apply, orientedRight_apply]
      split_ifs with hs
      · rw [abs_of_nonneg hs]
        have hR := (hSurfWB l).1 uInt hInt uExt' hExt'
        ext c
        have hc := congr_fun hR c
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
        have hsum :
            ∑ r : Fin K, (α r / 2 * s * scalarJump (gk l r uInt) (gk l r uExt') *
                  HkNum l r uInt uExt' c +
                (1 - α r) / 2 * s * scalarJump (gk l r uInt) (gk l r uExt') * Hk l r uInt c) =
              s * ∑ r : Fin K, (α r / 2 * (scalarJump (gk l r uInt) (gk l r uExt') *
                    HkNum l r uInt uExt' c) +
                  (1 - α r) / 2 * (scalarJump (gk l r uInt) (gk l r uExt') * Hk l r uInt c)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        linear_combination hsum + s * hc
      · rw [abs_of_neg (not_le.mp hs)]
        have hL := (hSurfWB l).2 uExt' hExt' uInt hInt
        ext c
        have hc := congr_fun hL c
        simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at hc ⊢
        have hsum :
            ∑ r : Fin K, (α r / 2 * (-s) * scalarJump (gk l r uExt') (gk l r uInt) *
                  HkNum l r uExt' uInt c +
                (1 - α r) / 2 * (-s) * scalarJump (gk l r uExt') (gk l r uInt) * Hk l r uInt c) =
              (-s) * ∑ r : Fin K, (α r / 2 * (scalarJump (gk l r uExt') (gk l r uInt) *
                    HkNum l r uExt' uInt c) +
                  (1 - α r) / 2 * (scalarJump (gk l r uExt') (gk l r uInt) * Hk l r uInt c)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        linear_combination hsum + (-s) * hc
    ext i c
    simp only [sbpCurvilinearMultiMassSurf_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 :
        ∑ b : Fin Nb, (if bndNode b = i then
            bW b • ∑ l : Fin d,
              sbpMultiBoundaryFluxDir α (curvilinearBndNormal bndNode nRef metric l b)
                (fNum l) (Hk l) (HkNum l) (gk l) (u (bndNode b)) (uExt b)
          else 0) c =
        ∑ b : Fin Nb, if bndNode b = i then
            bW b * ∑ l : Fin d, curvilinearBndNormal bndNode nRef metric l b * f l (u i) c
          else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hbi : bndNode b = i
      · subst hbi
        simp only [↓reduceIte, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hdir l _ _ _ (hu (bndNode b)) (huExt b)]
        simp
      · simp [hbi]
    have h2 :
        ∑ j : Fin d,
            ((nodalBoundaryMatrix bndNode)ᵀ * Matrix.diagonal bW * Matrix.diagonal (nRef j) *
              nodalBoundaryMatrix bndNode) i i *
              (∑ l : Fin d, metric j l i * f l (u i) c) =
        ∑ b : Fin Nb, if bndNode b = i then
            bW b * ∑ l : Fin d, curvilinearBndNormal bndNode nRef metric l b * f l (u i) c
          else 0 := by
      simp_rw [nodalBoundaryMatrix_boundaryOp_diag, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hbi : bndNode b = i
      · subst hbi
        simp only [↓reduceIte, curvilinearBndNormal_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · simp [hbi]
    rw [h1, h2, sub_self]
  ext i c
  rw [sbpCurvilinearMultiRHS_apply, hvol, sbpCurvilinearMultiSurf_apply, hsurf]
  simp

/-- Arbitrary-order (`P ≥ 1`) curved 2D GLL well-balancedness witness for the hyperbolized
Sainte-Marie lake-at-rest steady state (`IsLakeAtRestSM H₀`): on every curved 2D GLL element
`(X, Y)` and for all parameters `g_grav, c, α₁, α₂, α₃, H₀`, the multi-term curvilinear SBP
semi-discretization preserves lake-at-rest identically. -/
theorem sbpCurvilinearMulti_gll2D_sm_lakeAtRest_wellBalanced {P : ℕ} (hP : 1 ≤ P)
    (g_grav c α₁ α₂ α₃ H₀ : ℝ) (X Y : Fin ((P + 1) * (P + 1)) → ℝ)
    {u : Fin ((P + 1) * (P + 1)) → Fin 5 → ℝ} {uExt : Fin (4 * (P + 1)) → Fin 5 → ℝ}
    (hu : ∀ i, IsLakeAtRestSM H₀ (u i)) (huExt : ∀ b, IsLakeAtRestSM H₀ (uExt b)) :
    let D := gll2DDiff P
    let metric := curvilinearMetric2D (D 0 *ᵥ X) (D 1 *ᵥ X) (D 0 *ᵥ Y) (D 1 *ᵥ Y)
    sbpCurvilinearMultiRHS (smAlpha α₁ α₂ α₃) D (gll2DMassWeights P) (gll2DBndNode P)
      (gll2DBndWeights P) (gll2DBndNormal P) metric (fun _ ↦ smFlux g_grav)
      (fun _ ↦ smNumFlux g_grav α₁ α₃) (fun _ ↦ smNumFlux g_grav α₁ α₃)
      (fun _ ↦ smNCVec g_grav c) (fun _ ↦ smNCNumVec g_grav c) (fun _ ↦ smNCNumVec g_grav c)
      (fun _ ↦ smNCVar) u uExt = 0 := by
  have hR : IsNCMultiConvexWellBalancedRight {v | IsLakeAtRestSM H₀ v} (smAlpha α₁ α₂ α₃)
      (smFlux g_grav) (smNCVec g_grav c) (smNCNumVec g_grav c) smNCVar
      (smNumFlux g_grav α₁ α₃) :=
    fun _ hM _ hP ↦ sm_wellBalanced_right_interface g_grav c α₁ α₂ α₃ H₀ hM hP
  have hL : IsNCMultiConvexWellBalancedLeft {v | IsLakeAtRestSM H₀ v} (smAlpha α₁ α₂ α₃)
      (smFlux g_grav) (smNCVec g_grav c) (smNCNumVec g_grav c) smNCVar
      (smNumFlux g_grav α₁ α₃) := by
    intro uM hM uP hP
    have hl := sm_wellBalanced_left_interface g_grav c α₁ α₂ α₃ H₀ hM hP
    ext k
    have hk := congr_fun hl k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hk ⊢
    linarith
  exact sbpCurvilinearMulti_wellBalanced (S := {v | IsLakeAtRestSM H₀ v}) (smAlpha α₁ α₂ α₃)
    (isMultidimSBPOperator_gll2D hP)
    (isDiscreteMetricIdentity_curvilinearMetric2D_of_comm (gll2DDiff_comm P) X Y)
    (fun _ ↦ hR) (fun _ ↦ ⟨hR, hL⟩) hu huExt

end MultiTermCurvilinearWB

end Papers.arxiv_2603_18978
