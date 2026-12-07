module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Analysis.Normed.Operator.Extend
public import Papers.arxiv_2602_16191.PiecewisePolyProjections

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Piecewise Polynomial Interpolatory Projections on `[0, 1]`

Formalizes Section 3.2 (lines 329--359) of
`SKS-GR-ASR_v3.tex` (`arXiv:2602.16191v1`): equidistant collocation
nodes, nodal polynomials, piecewise Lagrange interpolatory projections $Q_n$ ((11)),
Hahn--Banach extension to $L^\infty[0, 1]$, divided-difference and Hermite--Genocchi remainder
identities, and error bounds ((12)).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16191

open MeasureTheory Set Filter TopologicalSpace
open scoped Real Topology ENNReal Polynomial

private abbrev LInf01 :=
  MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

private abbrev SubLInf (n : ℕ) (j : Fin n) :=
  MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (subInterval n j))

private instance (n : ℕ) (j : Fin n) : CompactSpace (subInterval n j) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

section InterpolatoryProjection

/-- Equidistant reference nodes on $[0, 1]$: midpoint $1/2$ for $r = 0$, and $i / (2r)$ for
$r \ge 1$ (line 333). -/
@[expose, nolint defsWithUnderscore] def refNode (r : ℕ) (i : Fin (2 * r + 1)) : ℝ :=
  if r = 0 then 1 / 2 else (i.1 : ℝ) / (2 * (r : ℝ))

/-- Equidistant collocation nodes $\tau_j^i$ on $\Delta_j = [t_j, t_{j+1}]$ (line 333). -/
@[expose, nolint defsWithUnderscore]
def collocNode (n r : ℕ) (j : Fin n) (i : Fin (2 * r + 1)) : ℝ :=
  affineFromUnit n j (refNode r i)

/-- Nodal polynomial $\Psi_j(t) = \prod_{i=0}^{2r} (t - \tau_j^i)$ on $\Delta_j$ (line 341). -/
@[expose, nolint defsWithUnderscore] def nodalPoly (n r : ℕ) (j : Fin n) : ℝ[X] :=
  ∏ i : Fin (2 * r + 1), (Polynomial.X - Polynomial.C (collocNode n r j i))

/-- Unfolding lemma for `refNode`. -/
theorem refNode_def (r : ℕ) (i : Fin (2 * r + 1)) :
    refNode r i = if r = 0 then 1 / 2 else (i.1 : ℝ) / (2 * (r : ℝ)) := rfl

/-- For `r = 0`, the single reference node is `1 / 2`. -/
theorem refNode_zero (i : Fin (2 * 0 + 1)) : refNode 0 i = 1 / 2 := rfl

/-- Unfolding lemma for `collocNode`. -/
theorem collocNode_def (n r : ℕ) (j : Fin n) (i : Fin (2 * r + 1)) :
    collocNode n r j i = affineFromUnit n j (refNode r i) := rfl

lemma refNode_mem_Icc (r : ℕ) (i : Fin (2 * r + 1)) : refNode r i ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [refNode]; split_ifs with hr
  · constructor <;> norm_num
  · refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast Nat.lt_succ_iff.mp i.2

lemma refNode_strictMono (r : ℕ) : StrictMono (refNode r) := fun i k hik ↦ by
  rcases eq_or_ne r 0 with rfl | hr
  · exact absurd (Fin.ext (by omega)) hik.ne
  · simp only [refNode, hr, ↓reduceIte]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hik) (by positivity)

lemma refNode_injective (r : ℕ) : Function.Injective (refNode r) := (refNode_strictMono r).injective

lemma collocNode_mem_subInterval {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) (i : Fin (2 * r + 1)) :
    collocNode n r j i ∈ subInterval n j :=
  (affineFromUnit_mem_subInterval_iff hn j).mpr (refNode_mem_Icc r i)

lemma collocNode_mem_Icc {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) (i : Fin (2 * r + 1)) :
    collocNode n r j i ∈ Set.Icc (0 : ℝ) 1 :=
  subInterval_subset j (collocNode_mem_subInterval hn j i)

lemma collocNode_strictMono {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) : StrictMono (collocNode n r j) :=
  fun _ _ hik ↦ by
    simp only [collocNode, affineFromUnit_def]
    linarith [mul_lt_mul_of_pos_right (refNode_strictMono r hik) (meshStep_pos hn)]

lemma collocNode_injective {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Function.Injective (collocNode n r j) := (collocNode_strictMono hn j).injective

lemma eval_nodalPoly (n r : ℕ) (j : Fin n) (t : ℝ) :
    (nodalPoly n r j).eval t = ∏ i : Fin (2 * r + 1), (t - collocNode n r j i) := by
  simp [nodalPoly, Polynomial.eval_prod]

@[simp] lemma eval_nodalPoly_at_collocNode (n r : ℕ) (j : Fin n) (i : Fin (2 * r + 1)) :
    (nodalPoly n r j).eval (collocNode n r j i) = 0 := by
  rw [eval_nodalPoly]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

lemma monic_nodalPoly (n r : ℕ) (j : Fin n) : (nodalPoly n r j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (collocNode n r j i)

lemma natDegree_nodalPoly (n r : ℕ) (j : Fin n) : (nodalPoly n r j).natDegree = 2 * r + 1 := by
  rw [nodalPoly, Polynomial.natDegree_prod_of_monic _ _
    fun i _ ↦ Polynomial.monic_X_sub_C (collocNode n r j i)]; simp

lemma abs_eval_nodalPoly_le {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) {t : ℝ}
    (ht : t ∈ subInterval n j) : |(nodalPoly n r j).eval t| ≤ (meshStep n) ^ (2 * r + 1) := by
  rw [eval_nodalPoly, Finset.abs_prod]
  have hprod : (∏ i : Fin (2 * r + 1), |t - collocNode n r j i|) ≤
      ∏ _i : Fin (2 * r + 1), meshStep n :=
    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      have hi := collocNode_mem_subInterval (r := r) hn j i; have := gridPt_succ n j.1
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hi.1, hi.2]
  exact hprod.trans_eq (by simp)

/-- Symmetry identity $\int_{t_j}^{t_{j+1}} \Psi_j(t)\, dt = 0$ for the odd-degree nodal
polynomial on $\Delta_j$. -/
theorem integral_nodalPoly_eq_zero (n r : ℕ) (_hn : 1 ≤ n) (j : Fin n) :
    ∫ t in gridPt n j.1..gridPt n (j.1 + 1), (nodalPoly n r j).eval t = 0 := by
  let a := gridPt n j.1; let b := gridPt n (j.1 + 1)
  have href_rev (i : Fin (2 * r + 1)) : refNode r i.rev = 1 - refNode r i := by
    dsimp only [refNode]; split_ifs with hr
    · norm_num
    · have hval : (i.rev.1 : ℝ) = 2 * (r : ℝ) - (i.1 : ℝ) := by
        rw [Fin.val_rev, show (2 * r + 1) - (i.1 + 1) = 2 * r - i.1 by omega,
          Nat.cast_sub (Nat.lt_succ_iff.mp i.2), Nat.cast_mul, Nat.cast_ofNat]
      rw [hval, sub_div, div_self (by positivity)]
  have hodd (t : ℝ) : (nodalPoly n r j).eval ((a + b) - t) = -(nodalPoly n r j).eval t := by
    rw [eval_nodalPoly, eval_nodalPoly, ← Equiv.prod_comp Fin.revPerm]
    have hfac (i : Fin (2 * r + 1)) : ((a + b) - t) - collocNode n r j i.rev =
        (-1 : ℝ) * (t - collocNode n r j i) := by
      simp only [collocNode, affineFromUnit_def, a, b]; rw [href_rev i, gridPt_succ]; ring
    simp_rw [Fin.revPerm_apply, hfac, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
  have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ (nodalPoly n r j).eval t) (a + b)
    (a := a) (b := b)
  rw [add_sub_cancel_left, add_sub_cancel_right] at hsub
  simp_rw [hodd, intervalIntegral.integral_neg] at hsub
  change ∫ t in a..b, (nodalPoly n r j).eval t = 0; linarith

/-- Local subinterval Lagrange interpolating polynomial $Q_{n,j} x$ on $\Delta_j$. -/
@[expose, nolint defsWithUnderscore]
def subInterpPoly (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (collocNode n r j) (fun i ↦ x (collocNode n r j i))

/-- Unfolding lemma for `subInterpPoly`. -/
theorem subInterpPoly_def (n r : ℕ) (j : Fin n) (x : ℝ → ℝ) :
    subInterpPoly n r j x =
      Lagrange.interpolate Finset.univ (collocNode n r j) (fun i ↦ x (collocNode n r j i)) := rfl

lemma eval_subInterpPoly_at_collocNode {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) (x : ℝ → ℝ)
    (i : Fin (2 * r + 1)) :
    (subInterpPoly n r j x).eval (collocNode n r j i) = x (collocNode n r j i) :=
  Lagrange.eval_interpolate_at_node (fun k ↦ x (collocNode n r j k))
    (collocNode_injective hn j).injOn (Finset.mem_univ i)

lemma natDegree_subInterpPoly_le {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) (x : ℝ → ℝ) :
    (subInterpPoly n r j x).natDegree ≤ 2 * r := by
  have hlt : (subInterpPoly n r j x).degree < (Finset.univ : Finset (Fin (2 * r + 1))).card :=
    Lagrange.degree_interpolate_lt (fun k ↦ x (collocNode n r j k))
      (collocNode_injective hn j).injOn
  simp only [Finset.card_univ, Fintype.card_fin] at hlt
  rcases eq_or_ne (subInterpPoly n r j x) 0 with h0 | h0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hlt; omega

/-- Pointwise representative of the interpolatory projection $(Q_n x)(t)$ on $[0, 1]$
((11)). -/
@[expose, nolint defsWithUnderscore]
def interpProjFun (n r : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin n, (subIntervalPart n hn j).indicator (fun s ↦ (subInterpPoly n r j x).eval s) t

lemma interpProjFun_eq_eval_subInterpPoly {n r : ℕ} {hn : 1 ≤ n} {j : Fin n} (x : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ subIntervalPart n hn j) :
    interpProjFun n r hn x t = (subInterpPoly n r j x).eval t := by
  dsimp only [interpProjFun]
  rw [sum_subIntervalPart_eq_single hn j ht
    (fun k ↦ (subIntervalPart n hn k).indicator (fun s ↦ (subInterpPoly n r k x).eval s) t)
    (fun k hnot ↦ Set.indicator_of_notMem hnot _), Set.indicator_of_mem ht]

lemma interpProjFun_eq_eval_subInterpPoly_of_one_le {n r : ℕ} {hn : 1 ≤ n} (hr : 1 ≤ r)
    {j : Fin n} (x : ℝ → ℝ) {t : ℝ} (ht : t ∈ subInterval n j) :
    interpProjFun n r hn x t = (subInterpPoly n r j x).eval t := by
  by_cases hpart : t ∈ subIntervalPart n hn j
  · exact interpProjFun_eq_eval_subInterpPoly x hpart
  · have hj0 : j ≠ ⟨0, hn⟩ := fun h ↦ hpart (by
      simp only [subIntervalPart_def]; rw [ite_eq_left_iff.mpr fun h0 ↦ absurd h h0]; exact ht)
    have ht_eq : t = gridPt n j.1 := by
      simp only [subIntervalPart_def] at hpart; split_ifs at hpart with h0
      · exact absurd h0 hj0
      · simp only [Set.mem_Ioc, not_and_or, not_lt] at hpart
        exact hpart.elim (fun h1 ↦ le_antisymm h1 ht.1)
          (fun h2 ↦ absurd ht.2 (not_le.mpr (lt_of_not_ge h2)))
    have hj_pos : 1 ≤ j.1 := by by_contra! h0; exact hj0 (Fin.ext (by dsimp; omega))
    let j' : Fin n := ⟨j.1 - 1, by omega⟩
    have hj'_succ : j'.1 + 1 = j.1 := Nat.sub_add_cancel hj_pos
    have hmem' : t ∈ subIntervalPart n hn j' := by
      rw [ht_eq, ← hj'_succ]; simp only [subIntervalPart_def]; split_ifs
      exacts [⟨(gridPt_lt_succ hn j'.1).le, le_rfl⟩, ⟨gridPt_lt_succ hn j'.1, le_rfl⟩]
    have hr0 : r ≠ 0 := by omega
    have hnode0 : collocNode n r j 0 = gridPt n j.1 := by
      simp [collocNode, affineFromUnit_def, refNode, hr0]
    have hnode1 : collocNode n r j' ⟨2 * r, by omega⟩ = gridPt n j.1 := by
      have hdiv : ((2 * r : ℕ) : ℝ) / (2 * (r : ℝ)) = 1 := by
        push_cast; exact div_self (by positivity)
      simp only [collocNode, affineFromUnit_def, refNode, hr0, ↓reduceIte, hdiv, one_mul,
        ← gridPt_succ, hj'_succ]
    rw [interpProjFun_eq_eval_subInterpPoly x hmem', ht_eq, ← hnode1,
      eval_subInterpPoly_at_collocNode hn j' x, hnode1, ← hnode0,
      eval_subInterpPoly_at_collocNode hn j x, hnode0]

/-- Nodal interpolation property $(Q_n x)(\tau_j^i) = x(\tau_j^i)$ ((11)). -/
theorem interpProjFun_at_collocNode (n r : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ)
    (j : Fin n) (i : Fin (2 * r + 1)) :
    interpProjFun n r hn x (collocNode n r j i) = x (collocNode n r j i) := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hmem : collocNode n 0 j i ∈ subIntervalPart n hn j :=
      Ioo_subset_subIntervalPart hn j (by
        simp only [collocNode, affineFromUnit_def, refNode, ↓reduceIte, Set.mem_Ioo, gridPt_succ]
        have hh := meshStep_pos hn; constructor <;> linarith)
    rw [interpProjFun_eq_eval_subInterpPoly x hmem, eval_subInterpPoly_at_collocNode hn j x i]
  · rw [interpProjFun_eq_eval_subInterpPoly_of_one_le (Nat.pos_of_ne_zero hr) x
      (collocNode_mem_subInterval hn j i), eval_subInterpPoly_at_collocNode hn j x i]

private lemma eval_lagrange_basis_collocNode (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    (i : Fin (2 * r + 1)) (t : ℝ) :
    (Lagrange.basis Finset.univ (collocNode n r j) i).eval t =
      (Lagrange.basis Finset.univ (refNode r) i).eval (affineToUnit n j t) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hh : meshStep n ≠ 0 := (meshStep_pos hn).ne'
  have hrik : refNode r i - refNode r k ≠ 0 :=
    sub_ne_zero.mpr ((refNode_injective r).ne (Finset.mem_erase.mp hk).1.symm)
  simp only [collocNode, affineFromUnit_def, affineToUnit_def]
  rw [show t - (gridPt n j.1 + refNode r k * meshStep n) =
      (t - gridPt n j.1) - refNode r k * meshStep n by ring,
    show (gridPt n j.1 + refNode r i * meshStep n) - (gridPt n j.1 + refNode r k * meshStep n) =
      (refNode r i - refNode r k) * meshStep n by ring]
  field_simp [hh, hrik]

private def subIntervalExt (n : ℕ) (hn : 1 ≤ n) (j : Fin n) (f : C(subInterval n j, ℝ))
    (t : ℝ) : ℝ :=
  f (Set.projIcc (gridPt n j.1) (gridPt n (j.1 + 1)) (gridPt_lt_succ hn j.1).le t)

private lemma memLp_subIntervalExt (n : ℕ) (hn : 1 ≤ n) (j : Fin n) (f : C(subInterval n j, ℝ)) :
    MemLp (subIntervalExt n hn j f) ⊤ (volume.restrict (subInterval n j)) :=
  (f.continuous.comp continuous_projIcc).continuousOn.memLp_top_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Icc Subset.rfl

private def contSubIntervalToLp (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    C(subInterval n j, ℝ) →L[ℝ] SubLInf n j :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_subIntervalExt n hn j f).toLp (subIntervalExt n hn j f)
      map_add' := fun _ _ ↦ by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ rfl) }
    1 (fun f ↦ by
      rw [one_mul]; refine Lp.norm_top_le_of_ae_bound (norm_nonneg f) ?_
      filter_upwards [(memLp_subIntervalExt n hn j f).coeFn_toLp,
        ae_restrict_mem measurableSet_Icc] with t ht_coe ht_mem
      change |⇑((memLp_subIntervalExt n hn j f).toLp (subIntervalExt n hn j f)) t| ≤ ‖f‖
      rw [ht_coe, subIntervalExt, Set.projIcc_of_mem (gridPt_lt_succ hn j.1).le ht_mem]
      exact ContinuousMap.norm_coe_le_norm f ⟨t, ht_mem⟩)

private lemma exists_hahnBanach_node_eval (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    (i : Fin (2 * r + 1)) :
    ∃ φ : StrongDual ℝ (SubLInf n j), ‖φ‖ ≤ 1 ∧ ∀ f : C(subInterval n j, ℝ),
      φ (contSubIntervalToLp n hn j f) =
        f ⟨collocNode n r j i, collocNode_mem_subInterval hn j i⟩ := by
  have hnorm (f : C(subInterval n j, ℝ)) : ‖f‖ ≤ ‖contSubIntervalToLp n hn j f‖ := by
    by_contra! hlt
    have hnot : ¬ ‖f‖ ≤ ‖contSubIntervalToLp n hn j f‖ := not_le.mpr hlt
    rw [ContinuousMap.norm_le f (norm_nonneg _)] at hnot; push Not at hnot
    obtain ⟨t₀, ht₀⟩ := hnot; rw [Real.norm_eq_abs] at ht₀
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := t₀))
      (|f t₀| - ‖contSubIntervalToLp n hn j f‖) (sub_pos.mpr ht₀)
    let a' := max (gridPt n j.1) (t₀.1 - δ); let b' := min (gridPt n (j.1 + 1)) (t₀.1 + δ)
    have hab' : a' < b' := max_lt_iff.mpr
      ⟨lt_min_iff.mpr ⟨gridPt_lt_succ hn j.1, by linarith [t₀.2.1]⟩,
       lt_min_iff.mpr ⟨by linarith [t₀.2.2], by linarith⟩⟩
    have hsub_oo : Set.Ioo a' b' ⊆ subInterval n j := fun t ht ↦
      ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have hne : (ae (volume.restrict (Set.Ioo a' b'))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab')).ne'
    obtain ⟨t, ht_le, ht_oo⟩ := (by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_oo le_rfl)
          (Lp.ae_norm_le_norm_top (contSubIntervalToLp n hn j f)),
        ae_mono (Measure.restrict_mono hsub_oo le_rfl) (memLp_subIntervalExt n hn j f).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3
      rw [Real.norm_eq_abs] at h1
      change |⇑((memLp_subIntervalExt n hn j f).toLp (subIntervalExt n hn j f)) t| ≤ _ at h1
      exact ⟨h2 ▸ h1, h3⟩ : ∀ᵐ t ∂volume.restrict (Set.Ioo a' b'),
        |subIntervalExt n hn j f t| ≤ ‖contSubIntervalToLp n hn j f‖ ∧ t ∈ Set.Ioo a' b').exists
    have ht_mem : t ∈ subInterval n j := hsub_oo ht_oo
    have hfd := hδ (show dist (⟨t, ht_mem⟩ : subInterval n j) t₀ < δ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (gridPt n j.1) (t₀.1 - δ), ht_oo.1],
        by linarith [min_le_right (gridPt n (j.1 + 1)) (t₀.1 + δ), ht_oo.2]⟩)
    rw [Real.dist_eq, abs_sub_comm] at hfd; dsimp only [subIntervalExt] at ht_le
    rw [Set.projIcc_of_mem (gridPt_lt_succ hn j.1).le ht_mem] at ht_le
    exact not_lt_of_ge ((sub_le_sub_left ht_le _).trans
      (abs_sub_abs_le_abs_sub (f t₀) (f ⟨t, ht_mem⟩))) hfd
  let node : subInterval n j := ⟨collocNode n r j i, collocNode_mem_subInterval hn j i⟩
  let ev : C(subInterval n j, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f node, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ι := (contSubIntervalToLp n hn j).toLinearMap
  have hbd : ∀ f : C(subInterval n j, ℝ), ‖ev f‖ ≤ 1 * ‖ι f‖ := fun f ↦
    (one_mul ‖ι f‖).symm ▸ (ContinuousMap.norm_coe_le_norm f node).trans (hnorm f)
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq (LinearMap.range ι)
    (ev.compLeftInverse ι)
  refine ⟨φ, ?_, fun f ↦ (hφ_ext ⟨ι f, f, rfl⟩).trans
    (LinearMap.compLeftInverse_apply_of_bdd ev ι ⟨1, hbd⟩ f (ι f) rfl)⟩
  rw [hφ_norm]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ⟨_, f, hf⟩ ↦ ?_
  subst hf; rw [one_mul, LinearMap.compLeftInverse_apply_of_bdd ev ι ⟨1, hbd⟩ f (ι f) rfl]
  simpa [one_mul] using hbd f

private def hahnBanachNodeEval (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (i : Fin (2 * r + 1)) :
    StrongDual ℝ (SubLInf n j) := Classical.choose (exists_hahnBanach_node_eval n r hn j i)

private def restrictSubIntervalCLM (n : ℕ) (j : Fin n) : LInf01 →L[ℝ] SubLInf n j :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_measure
        (Measure.restrict_mono (subInterval_subset j) le_rfl)).toLp u
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_mono
          (Measure.restrict_mono (subInterval_subset j) le_rfl) (Lp.coeFn_add u v))
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_mono
          (Measure.restrict_mono (subInterval_subset j) le_rfl) (Lp.coeFn_smul c u)) }
    1 (fun u ↦ by
      rw [one_mul]
      exact lpNorm_le_norm_of_ae_eq_of_le (Measure.restrict_mono (subInterval_subset j) le_rfl)
        ((Lp.memLp u).mono_measure
          (Measure.restrict_mono (subInterval_subset j) le_rfl)).coeFn_toLp)

private lemma hahnBanachNodeEval_restrict_eq_of_ae_continuous (n r : ℕ) (hn : 1 ≤ n)
    (j : Fin n) (i : Fin (2 * r + 1)) (u : LInf01) (f : C(subInterval n j, ℝ))
    (hae : ∀ᵐ t ∂volume.restrict (subInterval n j),
      ∃ ht : t ∈ subInterval n j, (u : ℝ → ℝ) t = f ⟨t, ht⟩) :
    hahnBanachNodeEval n r hn j i (restrictSubIntervalCLM n j u) =
      f ⟨collocNode n r j i, collocNode_mem_subInterval hn j i⟩ := by
  have heq : restrictSubIntervalCLM n j u = contSubIntervalToLp n hn j f := by
    rw [Lp.ext_iff]
    filter_upwards [((Lp.memLp u).mono_measure
        (Measure.restrict_mono (subInterval_subset j) le_rfl)).coeFn_toLp,
      (memLp_subIntervalExt n hn j f).coeFn_toLp, hae] with t h1 h2 ⟨ht, h3⟩
    change ⇑(((Lp.memLp u).mono_measure
        (Measure.restrict_mono (subInterval_subset j) le_rfl)).toLp u) t =
      ⇑((memLp_subIntervalExt n hn j f).toLp (subIntervalExt n hn j f)) t
    rw [h1, h2, h3]; dsimp only [subIntervalExt]
    exact congrArg f (Set.projIcc_of_mem (gridPt_lt_succ hn j.1).le ht).symm
  rw [heq]; exact (Classical.choose_spec (exists_hahnBanach_node_eval n r hn j i)).2 f

/-- Piecewise Lagrange cardinal basis function on $[0, 1]$ supported on the $j$-th cell. -/
@[expose, nolint defsWithUnderscore]
def piecewiseLagrangeBasis (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (i : Fin (2 * r + 1))
    (t : ℝ) : ℝ :=
  (subIntervalPart n hn j).indicator
    (fun s ↦ (Lagrange.basis Finset.univ (collocNode n r j) i).eval s) t

private lemma memLp_piecewiseLagrangeBasis (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    (i : Fin (2 * r + 1)) :
    MemLp (piecewiseLagrangeBasis n r hn j i) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hbdd : BddAbove ((fun x ↦ ‖(Lagrange.basis Finset.univ (collocNode n r j) i).eval x‖) ''
      Set.Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn
    (Lagrange.basis Finset.univ (collocNode n r j) i).continuous.continuousOn.norm).bddAbove
  refine memLp_top_of_bound
    ((Lagrange.basis Finset.univ (collocNode n r j) i).continuous.measurable.indicator
      (measurableSet_subIntervalPart hn j)).aestronglyMeasurable
    (max (sSup ((fun x ↦ ‖(Lagrange.basis Finset.univ (collocNode n r j) i).eval x‖) ''
      Set.Icc (0 : ℝ) 1)) 0) (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ subIntervalPart n hn j
  · dsimp only [piecewiseLagrangeBasis]; rw [Set.indicator_of_mem ht]
    exact (le_csSup hbdd ⟨t, subIntervalPart_subset_Icc hn j ht, rfl⟩).trans (le_max_left _ _)
  · dsimp only [piecewiseLagrangeBasis]; rw [Set.indicator_of_notMem ht, norm_zero]
    exact le_max_right _ _

/-- The basis element `piecewiseLagrangeBasis n r hn j i` as an element of $L^\infty[0, 1]$. -/
@[nolint defsWithUnderscore]
def piecewiseLagrangeLp (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (i : Fin (2 * r + 1)) :
    MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_piecewiseLagrangeBasis n r hn j i).toLp (piecewiseLagrangeBasis n r hn j i)

/-- The $L^\infty[0, 1]$ interpolatory projection operator $Q_n : L^\infty[0, 1] \toL[\mathbb{R}]
L^\infty[0, 1]$ constructed via subinterval Hahn--Banach extension ((11)). -/
@[nolint defsWithUnderscore]
def interpProjLInf (n r : ℕ) (hn : 1 ≤ n) :
    MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ∑ j : Fin n, ∑ i : Fin (2 * r + 1),
    ((hahnBanachNodeEval n r hn j i).comp (restrictSubIntervalCLM n j)).smulRight
      (piecewiseLagrangeLp n r hn j i)

private lemma interpProjLInf_ae_eq_sum (n r : ℕ) (hn : 1 ≤ n) (u : LInf01) :
    (interpProjLInf n r hn u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ ∑ j : Fin n, ∑ i : Fin (2 * r + 1),
        hahnBanachNodeEval n r hn j i (restrictSubIntervalCLM n j u) *
          piecewiseLagrangeBasis n r hn j i t := by
  filter_upwards [coeFn_sum_smul_toLp (fun p : Fin n × Fin (2 * r + 1) ↦
      hahnBanachNodeEval n r hn p.1 p.2 (restrictSubIntervalCLM n p.1 u))
    (fun p ↦ piecewiseLagrangeBasis n r hn p.1 p.2)
    (fun p ↦ memLp_piecewiseLagrangeBasis n r hn p.1 p.2)] with t ht
  have happ : interpProjLInf n r hn u = ∑ j : Fin n, ∑ i : Fin (2 * r + 1),
      (hahnBanachNodeEval n r hn j i (restrictSubIntervalCLM n j u)) •
        piecewiseLagrangeLp n r hn j i := by simp [interpProjLInf]
  rw [happ, ← Fintype.sum_prod_type fun p : Fin n × Fin (2 * r + 1) ↦
    hahnBanachNodeEval n r hn p.1 p.2 (restrictSubIntervalCLM n p.1 u) •
      piecewiseLagrangeLp n r hn p.1 p.2]
  exact ht.trans (Fintype.sum_prod_type fun p : Fin n × Fin (2 * r + 1) ↦
    hahnBanachNodeEval n r hn p.1 p.2 (restrictSubIntervalCLM n p.1 u) *
      piecewiseLagrangeBasis n r hn p.1 p.2 t)

/-- Agreement of `interpProjLInf` with `interpProjFun` on continuous functions on `[0, 1]`. -/
theorem interpProjLInf_eq_of_continuousOn (n r : ℕ) (hn : 1 ≤ n) {x : ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc (0 : ℝ) 1))
    (hx_mem : MeasureTheory.MemLp x ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (interpProjLInf n r hn (hx_mem.toLp x) : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] interpProjFun n r hn x := by
  have hnode (j : Fin n) (i : Fin (2 * r + 1)) :
      hahnBanachNodeEval n r hn j i (restrictSubIntervalCLM n j (hx_mem.toLp x)) =
        x (collocNode n r j i) := by
    let f : C(subInterval n j, ℝ) :=
      ⟨fun t ↦ x t.1, hx.comp_continuous continuous_subtype_val (fun t ↦ subInterval_subset j t.2)⟩
    refine hahnBanachNodeEval_restrict_eq_of_ae_continuous n r hn j i (hx_mem.toLp x) f ?_
    filter_upwards [ae_mono (Measure.restrict_mono (subInterval_subset j) le_rfl)
      hx_mem.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t ht1 ht2
    exact ⟨ht2, ht1⟩
  filter_upwards [interpProjLInf_ae_eq_sum n r hn (hx_mem.toLp x)] with t ht
  rw [ht, interpProjFun]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases htj : t ∈ subIntervalPart n hn j
  · rw [Set.indicator_of_mem htj]; simp_rw [hnode, piecewiseLagrangeBasis, Set.indicator_of_mem htj]
    simp [subInterpPoly, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm]
  · rw [Set.indicator_of_notMem htj]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [piecewiseLagrangeBasis, Set.indicator_of_notMem htj]

private lemma interpProjLInf_ae_eq_subInterval (n r : ℕ) (hn : 1 ≤ n) (u : LInf01) (j : Fin n) :
    (interpProjLInf n r hn u : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)))]
      fun t ↦ ∑ i : Fin (2 * r + 1),
        hahnBanachNodeEval n r hn j i (restrictSubIntervalCLM n j u) *
          (Lagrange.basis Finset.univ (collocNode n r j) i).eval t := by
  filter_upwards [ae_mono (Measure.restrict_mono
      ((Ioo_subset_subIntervalPart hn j).trans (subIntervalPart_subset_Icc hn j)) le_rfl)
      (interpProjLInf_ae_eq_sum n r hn u), ae_restrict_mem measurableSet_Ioo] with t ht1 ht_oo
  rw [ht1, sum_subIntervalPart_eq_single hn j (Ioo_subset_subIntervalPart hn j ht_oo)
    (fun k ↦ ∑ i : Fin (2 * r + 1), hahnBanachNodeEval n r hn k i (restrictSubIntervalCLM n k u) *
      piecewiseLagrangeBasis n r hn k i t)
    (fun k hnot ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [piecewiseLagrangeBasis, Set.indicator_of_notMem hnot, mul_zero])]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [piecewiseLagrangeBasis, Set.indicator_of_mem (Ioo_subset_subIntervalPart hn j ht_oo)]

private lemma interpProjLInf_mem_piecewisePolySubspace (n r : ℕ) (hn : 1 ≤ n) (u : LInf01) :
    interpProjLInf n r hn u ∈ piecewisePolySubspace n r hn := by
  classical
  rw [mem_piecewisePolySubspace_iff]
  intro j
  refine ⟨∑ i : Fin (2 * r + 1),
      Polynomial.C (hahnBanachNodeEval n r hn j i (restrictSubIntervalCLM n j u)) *
        Lagrange.basis Finset.univ (collocNode n r j) i,
    (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun i _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans <| by
        rw [Lagrange.natDegree_basis (collocNode_injective hn j).injOn (Finset.mem_univ i)]; simp,
    ?_⟩
  filter_upwards [interpProjLInf_ae_eq_subInterval n r hn u j] with t ht
  rw [ht]; simp [Polynomial.eval_finsetSum]

private lemma interpProjLInf_of_mem_piecewisePolySubspace (n r : ℕ) (hn : 1 ≤ n)
    {w : LInf01} (hw : w ∈ piecewisePolySubspace n r hn) : interpProjLInf n r hn w = w := by
  rw [Lp.ext_iff]; refine ae_eq_Icc_of_forall_Ioo hn fun j ↦ ?_
  obtain ⟨p, hp_deg, hp_ae⟩ := (mem_piecewisePolySubspace_iff n r hn w).mp hw j
  let f : C(subInterval n j, ℝ) := ⟨fun t ↦ p.eval t.1, p.continuous.comp continuous_subtype_val⟩
  have hnode (i : Fin (2 * r + 1)) :
      hahnBanachNodeEval n r hn j i (restrictSubIntervalCLM n j w) =
        p.eval (collocNode n r j i) := by
    refine hahnBanachNodeEval_restrict_eq_of_ae_continuous n r hn j i w f ?_
    have hp_sub : (w : ℝ → ℝ) =ᵐ[volume.restrict (subInterval n j)] fun t ↦ p.eval t :=
      (Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ioo_ae_eq_Icc).symm ▸ hp_ae
    filter_upwards [hp_sub, ae_restrict_mem measurableSet_Icc] with t ht1 ht2; exact ⟨ht2, ht1⟩
  have hp_lt : p.degree < (Finset.univ : Finset (Fin (2 * r + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact degree_lt_of_natDegree_le hp_deg
  have hinterp : Lagrange.interpolate Finset.univ (collocNode n r j)
      (fun i ↦ p.eval (collocNode n r j i)) = p :=
    (Lagrange.eq_interpolate (collocNode_injective hn j).injOn hp_lt).symm
  filter_upwards [interpProjLInf_ae_eq_subInterval n r hn w j, hp_ae] with t ht1 ht2
  rw [ht1, ht2]; simp_rw [hnode]; conv_rhs => rw [← hinterp]
  simp [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm]

/-- Idempotence $Q_n^2 = Q_n$ of the interpolatory projection on $L^\infty[0, 1]$. -/
theorem interpProjLInf_idem (n r : ℕ) (hn : 1 ≤ n) :
    interpProjLInf n r hn * interpProjLInf n r hn = interpProjLInf n r hn :=
  ContinuousLinearMap.ext fun u ↦ interpProjLInf_of_mem_piecewisePolySubspace n r hn
    (interpProjLInf_mem_piecewisePolySubspace n r hn u)

/-- Range identification $\mathcal{R}(Q_n) = \mathcal{X}_n$. -/
theorem range_interpProjLInf (n r : ℕ) (hn : 1 ≤ n) :
    LinearMap.range (interpProjLInf n r hn).toLinearMap = piecewisePolySubspace n r hn :=
  le_antisymm (by rintro _ ⟨u, rfl⟩; exact interpProjLInf_mem_piecewisePolySubspace n r hn u)
    (fun w hw ↦ ⟨w, interpProjLInf_of_mem_piecewisePolySubspace n r hn hw⟩)

/-- Uniform operator norm bound $\|Q_n\| \le \Lambda_{2r}$ independent of $n$. -/
theorem norm_interpProjLInf_le (n r : ℕ) (hn : 1 ≤ n) :
    ‖interpProjLInf n r hn‖ ≤ Lagrange.lebesgueConstant 0 1 (refNode r) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Lagrange.lebesgueConstant_nonneg 0 1 (refNode r))
    fun u ↦ Lp.norm_top_le_of_ae_bound
      (mul_nonneg (Lagrange.lebesgueConstant_nonneg 0 1 (refNode r)) (norm_nonneg u)) ?_
  filter_upwards [interpProjLInf_ae_eq_sum n r hn u,
    ae_restrict_mem measurableSet_Icc] with t ht_sum ht_mem
  rw [Real.norm_eq_abs, ht_sum]
  obtain ⟨j, hj, -⟩ := exists_unique_mem_subIntervalPart hn ht_mem
  rw [sum_subIntervalPart_eq_single hn j hj
    (fun k ↦ ∑ i : Fin (2 * r + 1), hahnBanachNodeEval n r hn k i (restrictSubIntervalCLM n k u) *
      piecewiseLagrangeBasis n r hn k i t)
    (fun k hnot ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [piecewiseLagrangeBasis, Set.indicator_of_notMem hnot, mul_zero])]
  have hs_mem : affineToUnit n j t ∈ Set.Icc (0 : ℝ) 1 :=
    (affineToUnit_mem_Icc_iff hn j).mpr (subIntervalPart_subset_subInterval hn j hj)
  have hterm (i : Fin (2 * r + 1)) :
      |hahnBanachNodeEval n r hn j i (restrictSubIntervalCLM n j u) *
        piecewiseLagrangeBasis n r hn j i t| ≤
        ‖u‖ * |(Lagrange.basis Finset.univ (refNode r) i).eval (affineToUnit n j t)| := by
    rw [piecewiseLagrangeBasis, Set.indicator_of_mem hj, abs_mul,
      eval_lagrange_basis_collocNode n r hn j i t]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hc := (hahnBanachNodeEval n r hn j i).le_opNorm (restrictSubIntervalCLM n j u)
    rw [Real.norm_eq_abs] at hc
    exact hc.trans ((mul_le_of_le_one_left (norm_nonneg _)
      (Classical.choose_spec (exists_hahnBanach_node_eval n r hn j i)).1).trans
      (((restrictSubIntervalCLM n j).le_opNorm u).trans
        (mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _))))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
  rw [← Finset.mul_sum]
  let s : Set.Icc (0 : ℝ) 1 := ⟨affineToUnit n j t, hs_mem⟩
  change ‖u‖ * ∑ i, |(Lagrange.basis Finset.univ (refNode r) i).eval (s : ℝ)| ≤ _
  rw [← Lagrange.lebesgueFunction_apply, mul_comm]
  refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg u)
  simpa [Real.norm_eq_abs, Lagrange.lebesgueConstant_def] using
    ContinuousMap.norm_coe_le_norm (Lagrange.lebesgueFunction 0 1 (refNode r)) s

private lemma snoc_collocNode_injective {n r : ℕ} (hn : 1 ≤ n) (j : Fin n) {t : ℝ}
    (ht : ∀ i : Fin (2 * r + 1), t ≠ collocNode n r j i) :
    Function.Injective (Fin.snoc (collocNode n r j) t) := fun a b hab ↦ by
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast k => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab (ht k)
  | cast i =>
    cases b using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (ht i)
    | cast k =>
      simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (collocNode_injective hn j hab)

/-- Divided-difference remainder identity $x(t) - Q_{n,j} x(t) = \Psi_j(t)
[\tau_j^0, \dots, \tau_j^{2r}, t] x$ for the local interpolant on $\Delta_j$ (line 345). -/
theorem sub_eval_subInterpPoly_eq_nodalPoly_mul_dividedDiff (n r : ℕ) (hn : 1 ≤ n)
    (j : Fin n) (x : ℝ → ℝ) (t : ℝ) :
    x t - (subInterpPoly n r j x).eval t =
      (nodalPoly n r j).eval t * Lagrange.dividedDiff (Fin.snoc (collocNode n r j) t) x := by
  classical
  by_cases hmem : ∃ i : Fin (2 * r + 1), t = collocNode n r j i
  · obtain ⟨i, rfl⟩ := hmem
    rw [eval_subInterpPoly_at_collocNode hn j x i, eval_nodalPoly_at_collocNode, sub_self, zero_mul]
  · push Not at hmem
    let y := collocNode n r j; let z : Fin (2 * r + 2) → ℝ := Fin.snoc y t
    have hz : Function.Injective z := snoc_collocNode_injective hn j hmem
    let L := subInterpPoly n r j x; let P := Lagrange.interpolate Finset.univ z (fun k ↦ x (z k))
    let D := P - L; let Q := Polynomial.C (Lagrange.dividedDiff z x) * nodalPoly n r j
    have hL_deg : L.natDegree ≤ 2 * r := natDegree_subInterpPoly_le hn j x
    have hP_deg : P.natDegree ≤ 2 * r + 1 := by
      have hlt : P.degree < (Finset.univ : Finset (Fin (2 * r + 2))).card :=
        Lagrange.degree_interpolate_lt (fun k ↦ x (z k)) hz.injOn
      simp only [Finset.card_univ, Fintype.card_fin] at hlt
      rcases eq_or_ne P 0 with h0 | h0
      · simp [h0]
      · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hlt; omega
    have hcoeff_D : D.coeff (2 * r + 1) = Lagrange.dividedDiff z x := by
      rw [Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hL_deg), sub_zero,
        Lagrange.dividedDiff_eq_coeff_interpolate hz x]; rfl
    have hcoeff_Q : Q.coeff (2 * r + 1) = Lagrange.dividedDiff z x := by
      rw [Polynomial.coeff_C_mul, ← natDegree_nodalPoly n r j,
        Polynomial.coeff_natDegree, (monic_nodalPoly n r j).leadingCoeff, mul_one]
    have hDQ_deg : (D - Q).degree < (Finset.univ : Finset (Fin (2 * r + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      rcases eq_or_ne (D - Q) 0 with h0 | h0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree h0, Nat.cast_lt]
        refine lt_of_le_of_ne ((Polynomial.natDegree_sub_le D Q).trans
          (max_le ((Polynomial.natDegree_sub_le P L).trans (max_le hP_deg (by omega)))
            ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_nodalPoly n r j).le)))
          fun heq ↦ Polynomial.leadingCoeff_ne_zero.mpr h0 ?_
        rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hcoeff_D, hcoeff_Q, sub_self]
    have hP_eval (k : Fin (2 * r + 2)) : P.eval (z k) = x (z k) :=
      Lagrange.eval_interpolate_at_node (fun k ↦ x (z k)) hz.injOn (Finset.mem_univ k)
    have hDQ_eval : ∀ i ∈ (Finset.univ : Finset (Fin (2 * r + 1))), (D - Q).eval (y i) = 0 := by
      intro i _
      have hPi : P.eval (y i) = x (y i) := by simpa [z] using hP_eval i.castSucc
      have hLi : L.eval (y i) = x (y i) := eval_subInterpPoly_at_collocNode hn j x i
      simp [D, Q, hPi, hLi, y]
    have ht_eval := congrArg (Polynomial.eval t) (sub_eq_zero.mp
      (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
        (collocNode_injective hn j).injOn hDQ_deg hDQ_eval))
    have hPt : P.eval t = x t := by simpa [z] using hP_eval (Fin.last (2 * r + 1))
    simp only [D, Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hPt] at ht_eval
    rw [ht_eval, mul_comm]

/-- Divided-difference remainder identity for `interpProjFun` on each partition cell
(line 345). -/
theorem sub_interpProjFun_eq_nodalPoly_mul_dividedDiff (n r : ℕ) (hn : 1 ≤ n)
    (j : Fin n) (x : ℝ → ℝ) {t : ℝ} (ht : t ∈ subIntervalPart n hn j) :
    x t - interpProjFun n r hn x t =
      (nodalPoly n r j).eval t * Lagrange.dividedDiff (Fin.snoc (collocNode n r j) t) x := by
  rw [interpProjFun_eq_eval_subInterpPoly x ht]
  exact sub_eval_subInterpPoly_eq_nodalPoly_mul_dividedDiff n r hn j x t

/-- Smooth Hermite--Genocchi remainder identity $x(t) - Q_n x(t) = \Psi_j(t)\,
\mathcal{I}_{2r+1}(x^{(2r+1)}; \tau_j^0, \dots, \tau_j^{2r}, t)$ on each partition cell. -/
theorem sub_interpProjFun_eq_nodalPoly_mul_hermiteGenocchi (n r : ℕ) (hn : 1 ≤ n)
    (j : Fin n) {x : ℝ → ℝ} (hx : ContDiff ℝ (2 * r + 1) x) {t : ℝ}
    (ht : t ∈ subIntervalPart n hn j) :
    x t - interpProjFun n r hn x t =
      (nodalPoly n r j).eval t *
        Lagrange.hermiteGenocchi (2 * r + 1) x (Fin.snoc (collocNode n r j) t) := by
  rw [sub_interpProjFun_eq_nodalPoly_mul_dividedDiff n r hn j x ht]
  by_cases hmem : ∃ i : Fin (2 * r + 1), t = collocNode n r j i
  · obtain ⟨i, rfl⟩ := hmem; rw [eval_nodalPoly_at_collocNode, zero_mul, zero_mul]
  · push Not at hmem
    rw [Lagrange.dividedDiff_eq_hermiteGenocchi_of_contDiff hx
      (snoc_collocNode_injective hn j hmem)]

/-- Local subinterval interpolation error estimate (12) for $Q_{n,j} x$ on
$\Delta_j$. -/
theorem exists_subInterpPoly_error_const (r β : ℕ) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2 * r + 1) :
    ∃ C₄ > 0, ∀ (n : ℕ) (_hn : 1 ≤ n) (x : ℝ → ℝ),
      ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1) →
      ∀ j : Fin n, ∀ t ∈ subInterval n j,
        |x t - (subInterpPoly n r j x).eval t| ≤
          C₄ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
            subInterval n j) * (meshStep n) ^ β := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := exists_jackson_poly_unit r β hβ1 hβ2
  let K : ℝ := 1 + Lagrange.lebesgueConstant 0 1 (refNode r)
  have hK_pos : 0 < K := by linarith [Lagrange.lebesgueConstant_nonneg 0 1 (refNode r)]
  refine ⟨K * C_J, mul_pos hK_pos hCJ_pos, fun n hn x hx j t ht ↦ ?_⟩
  let y : ℝ → ℝ := fun u ↦ x (affineFromUnit n j u)
  have hy_cd : ContDiffOn ℝ β y (Set.Icc (0 : ℝ) 1) :=
    hx.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
      (fun u hu ↦ affineFromUnit_mem_Icc hn j hu)
  let yC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun u ↦ y u.1, hy_cd.continuousOn.comp_continuous
    continuous_subtype_val (fun u ↦ u.2)⟩
  obtain ⟨p, hp_deg, hp⟩ := hCJ y hy_cd
  have hbest : Polynomial.bestUniformError 0 1 (2 * r) yC ≤
      C_J * sSup ((fun s ↦ |iteratedDerivWithin β y (Set.Icc (0 : ℝ) 1) s|) ''
        Set.Icc (0 : ℝ) 1) :=
    (Polynomial.bestUniformError_le_of_mem_degreeLE yC
      (Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hp_deg))).trans
      ((ContinuousMap.norm_le _ (mul_nonneg hCJ_pos.le
        (sSup_iteratedDerivWithin_nonneg hy_cd))).mpr fun u ↦ by
        simpa [yC, Real.norm_eq_abs] using hp u.1 u.2)
  have hnodal :=
    (Lagrange.norm_sub_nodalProjector_le (refNode_mem_Icc r) (refNode_injective r) yC).trans
      (mul_le_mul_of_nonneg_left hbest hK_pos.le)
  let u₀ : Set.Icc (0 : ℝ) 1 := ⟨affineToUnit n j t, (affineToUnit_mem_Icc_iff hn j).mpr ht⟩
  have hpt := ContinuousMap.norm_coe_le_norm
    (yC - Lagrange.nodalProjector 0 1 (refNode r) (refNode_mem_Icc r) yC) u₀
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, Lagrange.nodalProjector_apply,
    show yC u₀ = x t from affineFromUnit_affineToUnit hn j t ▸ rfl,
    show (∑ i : Fin (2 * r + 1), yC ⟨refNode r i, refNode_mem_Icc r i⟩ *
      (Lagrange.basis Finset.univ (refNode r) i).eval u₀.1) = (subInterpPoly n r j x).eval t by
      simp only [subInterpPoly, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_lagrange_basis_collocNode n r hn j i t]
      rfl] at hpt
  refine hpt.trans (hnodal.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sSup_iteratedDerivWithin_affineFromUnit_le hn j hx) hCJ_pos.le) hK_pos.le).trans_eq
    (by dsimp only [K]; ring)))

/-- Subinterval-cell and global $[0, 1]$ interpolation error estimates (12)
for $Q_n x$. -/
theorem exists_interpProj_error_const (r β : ℕ) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2 * r + 1) :
    ∃ C₄ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ),
      ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1) →
      (∀ j : Fin n, ∀ t ∈ subIntervalPart n hn j,
        |x t - interpProjFun n r hn x t| ≤
          C₄ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
            subInterval n j) * (meshStep n) ^ β) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        |x t - interpProjFun n r hn x t| ≤
          C₄ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
            Set.Icc (0 : ℝ) 1) * (meshStep n) ^ β) := by
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_subInterpPoly_error_const r β hβ1 hβ2
  refine ⟨C₄, hC₄_pos, fun n hn x hx ↦ ?_⟩
  have hpart : ∀ j : Fin n, ∀ t ∈ subIntervalPart n hn j,
      |x t - interpProjFun n r hn x t| ≤
        C₄ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
          subInterval n j) * (meshStep n) ^ β := fun j t ht ↦ by
    rw [interpProjFun_eq_eval_subInterpPoly x ht]
    exact hC₄ n hn x hx j t (subIntervalPart_subset_subInterval hn j ht)
  refine ⟨hpart, fun t ht ↦ ?_⟩
  obtain ⟨j, hj, -⟩ := exists_unique_mem_subIntervalPart hn ht
  exact (hpart j t hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sSup_iteratedDerivWithin_subInterval_le hn j hx) hC₄_pos.le)
    (pow_nonneg (meshStep_nonneg n) β))

/-- Closed-subinterval interpolation error estimate (12) for $Q_n x$ when
$r \ge 1$ (where endpoint nodes $t_j, t_{j+1}$ make $Q_n x$ continuous across interior nodes). -/
theorem exists_interpProj_error_const_of_one_le (r β : ℕ) (hr : 1 ≤ r) (hβ1 : 1 ≤ β)
    (hβ2 : β ≤ 2 * r + 1) :
    ∃ C₄ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ),
      ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1) →
      ∀ j : Fin n, ∀ t ∈ subInterval n j,
        |x t - interpProjFun n r hn x t| ≤
          C₄ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
            subInterval n j) * (meshStep n) ^ β := by
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_subInterpPoly_error_const r β hβ1 hβ2
  refine ⟨C₄, hC₄_pos, fun n hn x hx j t ht ↦ ?_⟩
  rw [interpProjFun_eq_eval_subInterpPoly_of_one_le hr x ht]; exact hC₄ n hn x hx j t ht

/-- Global $L^\infty[0, 1]$ operator-space interpolation error bound (12)
for $Q_n$. -/
theorem exists_interpProjLInf_error_const (r β : ℕ) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2 * r + 1) :
    ∃ C₄ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ)
      (_hx : ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1))
      (hx_mem : MeasureTheory.MemLp x ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
      ‖hx_mem.toLp x - interpProjLInf n r hn (hx_mem.toLp x)‖ ≤
        C₄ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
          Set.Icc (0 : ℝ) 1) * (meshStep n) ^ β := by
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_interpProj_error_const r β hβ1 hβ2
  refine ⟨C₄, hC₄_pos, fun n hn x hx hx_mem ↦
    Lp.norm_top_le_of_ae_bound (mul_nonneg (mul_nonneg hC₄_pos.le
      (sSup_iteratedDerivWithin_nonneg hx)) (pow_nonneg (meshStep_nonneg n) β)) ?_⟩
  filter_upwards [Lp.coeFn_sub (hx_mem.toLp x) (interpProjLInf n r hn (hx_mem.toLp x)),
    hx_mem.coeFn_toLp, interpProjLInf_eq_of_continuousOn n r hn hx.continuousOn hx_mem,
    ae_restrict_mem measurableSet_Icc] with t hsub hx_coe hq_coe ht_mem
  rw [Real.norm_eq_abs, hsub, Pi.sub_apply, hx_coe, hq_coe]; exact (hC₄ n hn x hx).2 t ht_mem

end InterpolatoryProjection

end Papers.arxiv_2602_16191

end
