module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, "Generalised hyperbolic
   polynomials: combinatorial interpretation and real-rootedness", arXiv:2610.37931,
   https://arxiv.org/abs/2610.37931. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.StrictULC

import PaperLib.Analysis.Interlacing.LiuWang
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Strict Root Interlacing and Liu–Wang Linear-Combination Criteria

Formalizes strict root interlacing (`HasStrictInterlacingRoots`) for real-rooted univariate
polynomials with simple roots together with the two Liu–Wang linear-combination criteria recalled in
Section 4 of `arXiv:2610.37931v1` for proving real-rootedness and root interlacing of univariate
reduced hyperbolic polynomials.

## Main declarations

- `Papers.arxiv_2610_37931.HasStrictInterlacingRoots`, `hasStrictInterlacingRoots_def`,
  `hasStrictInterlacingRoots_iff`: strict root interlacing for nonzero splitting real polynomials
  with simple roots.
- `Papers.arxiv_2610_37931.HasStrictInterlacingRoots.hasInterlacingRoots`,
  `HasStrictInterlacingRoots.isCoprime`,
  `hasStrictInterlacingRoots_iff_isCoprime_and_hasInterlacingRoots`: equivalence between strict
  interlacing and coprime weak interlacing for nonzero splitting real polynomials.
- `Papers.arxiv_2610_37931.HasStrictInterlacingRoots.eval_sortedRootsDesc_sign_pos`,
  `HasStrictInterlacingRoots.eval_sortedRootsDesc_right_sign_pos`: strict sign alternation of
  strictly interlacing positive-leading polynomials at each other's roots.
- `Papers.arxiv_2610_37931.derivative_hasStrictInterlacingRoots`: Rolle's theorem in strict
  interlacing form (`HasStrictInterlacingRoots p.derivative p`) for polynomials with simple strictly
  negative roots and degree at least `1`.
- `Papers.arxiv_2610_37931.hasStrictInterlacingRoots_X_add_two_mul`,
  `not_hasStrictInterlacingRoots_X_add_one_mul`: positive and negative benchmark witnesses for
  `HasStrictInterlacingRoots`.
- `Papers.arxiv_2610_37931.splits_and_hasInterlacingRoots_of_linearCombination_nonpos`: weak
  interlacing criterion for `F = a * f + b * g` with `deg F ∈ {deg f, deg f + 1}`, same-sign
  leading coefficients on `F` and `g`, and `b(x) ≤ 0` on the real roots of `f`.
- `Papers.arxiv_2610_37931.splits_and_strictInterlacing_of_linearCombination_pos`,
  `liuWang_strict_interlacing_of_pos_natDegree`: strict interlacing criterion for standard
  polynomials `G = a * f + b * g` with `deg G ≤ deg f` and `b(x) > 0` on the real roots of `f`,
  together with its nonzero refinement when `1 ≤ deg f`.
- `Papers.arxiv_2610_37931.liuWang_nonpos_witness`, `liuWang_pos_witness`,
  `liuWang_pos_zero_witness`: concrete non-vacuity and sharpness witnesses.

## Source correspondence

- `Gentrig_realrooted_v2.tex`:
  - `\label{thm.liuwang}`(a)
    (`Papers.arxiv_2610_37931.splits_and_hasInterlacingRoots_of_linearCombination_nonpos`),
    citing L. L. Liu and Y. Wang, *A unified approach to polynomial sequences with only real zeros*,
    Adv. in Appl. Math. 38 (2007), 542–560.
  - `\label{thm.liuwang}`(b)
    (`Papers.arxiv_2610_37931.splits_and_strictInterlacing_of_linearCombination_pos`,
    `Papers.arxiv_2610_37931.liuWang_strict_interlacing_of_pos_natDegree`), citing Liu and Wang
    (2007).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37931

open Polynomial

/-! ### Private algebraic and analytic helpers -/

section Helpers

private lemma isCoprime_of_splits_right_of_eval_ne_zero {f g : ℝ[X]}
    (hg0 : g ≠ 0) (hg : g.Splits) (hdisj : ∀ r : ℝ, g.eval r = 0 → f.eval r ≠ 0) :
    IsCoprime f g := by
  classical
  set d := EuclideanDomain.gcd f g
  have hd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hd_g : d ∣ g := EuclideanDomain.gcd_dvd_right f g
  have hd0 : d ≠ 0 := fun h0 ↦ hg0 (by rcases hd_g with ⟨q, hq⟩; rw [hq, h0, zero_mul])
  have hd_deg : d.natDegree = 0 := by
    by_contra hne
    have hd_sp : d.Splits := hg.of_dvd hg0 hd_g
    have hcard : 0 < d.roots.card := by rw [← hd_sp.natDegree_eq_card_roots]; omega
    rcases Multiset.card_pos_iff_exists_mem.mp hcard with ⟨r, hr⟩
    have hdr : d.eval r = 0 := (mem_roots hd0).mp hr
    have hfr : f.eval r = 0 := by rcases hd_f with ⟨q, hq⟩; rw [hq, eval_mul, hdr, zero_mul]
    have hgr : g.eval r = 0 := by rcases hd_g with ⟨q, hq⟩; rw [hq, eval_mul, hdr, zero_mul]
    exact hdisj r hgr hfr
  have hdu : IsUnit d := by
    rw [eq_C_of_natDegree_eq_zero hd_deg]
    exact isUnit_C.mpr (Ne.isUnit fun hc ↦
      hd0 (by rw [eq_C_of_natDegree_eq_zero hd_deg, hc, C_0]))
  rcases hdu.exists_right_inv with ⟨u, hu⟩
  refine ⟨u * EuclideanDomain.gcdA f g, u * EuclideanDomain.gcdB f g, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
  calc (u * EuclideanDomain.gcdA f g) * f + (u * EuclideanDomain.gcdB f g) * g
      = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * u := by ring
    _ = d * u := by rw [← hbez]
    _ = 1 := hu

private lemma neg_one_pow_mul_succ (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma exists_root_Ioo_of_mul_neg {p : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hneg : p.eval u * p.eval v < 0) : ∃ r, u < r ∧ r < v ∧ p.eval r = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
  · rcases intermediate_value_Ioo huv.le p.continuous.continuousOn ⟨hu, by nlinarith⟩ with
      ⟨r, ⟨hr1, hr2⟩, hpr⟩
    exact ⟨r, hr1, hr2, hpr⟩
  · rcases intermediate_value_Ioo' huv.le p.continuous.continuousOn ⟨by nlinarith, hu⟩ with
      ⟨r, ⟨hr1, hr2⟩, hpr⟩
    exact ⟨r, hr1, hr2, hpr⟩

private lemma sub_one_le_natDegree_of_sortedRootsDesc_sign_pos {G f : ℝ[X]}
    (hG0 : G ≠ 0) (hf_nd : f.roots.Nodup)
    (hsign : ∀ (k : ℕ) (hk : k < f.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * G.eval f.sortedRootsDesc[k]) :
    f.sortedRootsDesc.length - 1 ≤ G.natDegree := by
  classical
  have hmid : ∀ i : Fin (f.sortedRootsDesc.length - 1),
      ∃ r, f.sortedRootsDesc[i.val + 1]'(by omega) < r ∧
        r < f.sortedRootsDesc[i.val]'(by omega) ∧ G.eval r = 0 := fun i ↦
    exists_root_Ioo_of_mul_neg
      (sortedRootsDesc_strictAnti_of_nodup hf_nd (by omega) (by omega) (Nat.lt_succ_self _))
      (by
        have h1 := mul_pos (hsign i.val (by omega)) (hsign (i.val + 1) (by omega))
        have h2 := neg_one_pow_mul_succ i.val
        nlinarith)
  choose r hr_gt hr_lt hr_zero using hmid
  have hanti : ∀ i j : Fin (f.sortedRootsDesc.length - 1), i < j → r j < r i := fun i j hij ↦
    (hr_lt j).trans ((sortedRootsDesc_antitone (by omega) (by omega) (by omega)).trans_lt (hr_gt i))
  have hinj : Function.Injective r := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (ne_of_lt (hanti i j hlt) hij.symm).elim
    · rfl
    · exact (ne_of_lt (hanti j i hgt) hij).elim
  have hsub : Finset.univ.image r ⊆ G.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots hG0).mpr (hr_zero i))
  have hcard : f.sortedRootsDesc.length - 1 ≤ G.roots.toFinset.card := by
    calc f.sortedRootsDesc.length - 1
        = (Finset.univ : Finset (Fin (f.sortedRootsDesc.length - 1))).card := by simp
      _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
  exact hcard.trans ((Multiset.toFinset_card_le G.roots).trans (card_roots' G))

private lemma exists_sign_unit_pos_leadingCoeff {p : ℝ[X]} (hp0 : p ≠ 0) :
    ∃ s : ℝ, s * s = 1 ∧ s ≠ 0 ∧ 0 < (C s * p).leadingCoeff := by
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp0) with hneg | hpos
  · refine ⟨-1, by norm_num, by norm_num, ?_⟩
    rw [leadingCoeff_mul, leadingCoeff_C]
    linarith
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    rw [leadingCoeff_mul, leadingCoeff_C]
    linarith

end Helpers

/-! ### Strict root interlacing -/

section StrictInterlacing

/-- Two nonzero real-rooted polynomials `f` and `g` with simple roots have strictly interlacing
roots (`f.HasStrictInterlacingRoots g`) if `g.sortedRootsDesc.length` equals
`f.sortedRootsDesc.length` or `f.sortedRootsDesc.length + 1` and their descending root lists
satisfy `⋯ < f.sortedRootsDesc[1] < g.sortedRootsDesc[1] < f.sortedRootsDesc[0] <
g.sortedRootsDesc[0]`. -/
def HasStrictInterlacingRoots (f g : ℝ[X]) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
    (g.sortedRootsDesc.length = f.sortedRootsDesc.length ∨
      g.sortedRootsDesc.length = f.sortedRootsDesc.length + 1) ∧
    (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i < g.sortedRootsDesc.length),
      f.sortedRootsDesc[i] < g.sortedRootsDesc[i]) ∧
    (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i + 1 < g.sortedRootsDesc.length),
      g.sortedRootsDesc[i + 1] < f.sortedRootsDesc[i])

/-- Definitional expansion of `HasStrictInterlacingRoots`. -/
lemma hasStrictInterlacingRoots_def (f g : ℝ[X]) :
    HasStrictInterlacingRoots f g =
      (f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
        (g.sortedRootsDesc.length = f.sortedRootsDesc.length ∨
          g.sortedRootsDesc.length = f.sortedRootsDesc.length + 1) ∧
        (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i < g.sortedRootsDesc.length),
          f.sortedRootsDesc[i] < g.sortedRootsDesc[i]) ∧
        (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i + 1 < g.sortedRootsDesc.length),
          g.sortedRootsDesc[i + 1] < f.sortedRootsDesc[i])) := rfl

/-- Characterization of `HasStrictInterlacingRoots` in terms of root simplicity,
splitting, and strict inequalities between descending root lists. -/
@[simp, grind =]
lemma hasStrictInterlacingRoots_iff (f g : ℝ[X]) :
    HasStrictInterlacingRoots f g ↔
      f ≠ 0 ∧ g ≠ 0 ∧ f.Splits ∧ g.Splits ∧ f.roots.Nodup ∧ g.roots.Nodup ∧
        (g.sortedRootsDesc.length = f.sortedRootsDesc.length ∨
          g.sortedRootsDesc.length = f.sortedRootsDesc.length + 1) ∧
        (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i < g.sortedRootsDesc.length),
          f.sortedRootsDesc[i] < g.sortedRootsDesc[i]) ∧
        (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i + 1 < g.sortedRootsDesc.length),
          g.sortedRootsDesc[i + 1] < f.sortedRootsDesc[i]) := Iff.rfl

/-- Strict root interlacing implies weak root interlacing (`HasInterlacingRoots`). -/
theorem HasStrictInterlacingRoots.hasInterlacingRoots {f g : ℝ[X]}
    (h : HasStrictInterlacingRoots f g) : f.HasInterlacingRoots g := by
  rcases h with ⟨_, _, _, _, _, _, hlen, h1, h2⟩
  exact (hasInterlacingRoots_iff f g).mpr
    ⟨hlen, fun i hi hi' ↦ (h1 i hi hi').le, fun i hi hi' ↦ (h2 i hi hi').le⟩

/-- Strictly interlacing real polynomials share no common factors (`IsCoprime f g`). -/
theorem HasStrictInterlacingRoots.isCoprime {f g : ℝ[X]}
    (h : HasStrictInterlacingRoots f g) : IsCoprime f g := by
  rcases h with ⟨hf0, hg0, _, hg, _, _, hlen, h1, h2⟩
  refine isCoprime_of_splits_right_of_eval_ne_zero hg0 hg fun r hgr hfr ↦ ?_
  rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr ((mem_roots hf0).mpr hfr)) with ⟨i, hi, hfi⟩
  rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr ((mem_roots hg0).mpr hgr)) with ⟨j, hj, hgj⟩
  rcases le_or_gt j i with hji | hij
  · have hi_g : i < g.sortedRootsDesc.length := by omega
    have hle := sortedRootsDesc_antitone hj hi_g hji
    have hlt := h1 i hi hi_g
    linarith
  · have hi1_g : i + 1 < g.sortedRootsDesc.length := by omega
    have hle := sortedRootsDesc_antitone hi1_g hj hij
    have hlt := h2 i hi hi1_g
    linarith

/-- Two nonzero splitting real polynomials have strictly interlacing roots if and only if they are
coprime and have weakly interlacing roots. -/
theorem hasStrictInterlacingRoots_iff_isCoprime_and_hasInterlacingRoots {f g : ℝ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : f.Splits) (hg : g.Splits) :
    HasStrictInterlacingRoots f g ↔ IsCoprime f g ∧ f.HasInterlacingRoots g := by
  refine ⟨fun h ↦ ⟨h.isCoprime, h.hasInterlacingRoots⟩, fun ⟨hcop, hint⟩ ↦ ?_⟩
  have hstrict := hint.strict_lt_of_isCoprime hf0 hg0 hcop
  exact ⟨hf0, hg0, hf, hg, hint.nodup_left_of_isCoprime hf0 hg0 hcop,
    hint.nodup_right_of_isCoprime hf0 hg0 hcop, ((hasInterlacingRoots_iff f g).mp hint).1,
    hstrict.1, hstrict.2⟩

/-- If `f` strictly interlaces `g` and both have positive leading coefficients, then
`(-1)^k * f(b_k) > 0` at every descending root `b_k` of `g`. -/
theorem HasStrictInterlacingRoots.eval_sortedRootsDesc_sign_pos {f g : ℝ[X]}
    (h : HasStrictInterlacingRoots f g) (hf_lead : 0 < f.leadingCoeff)
    (hg_lead : 0 < g.leadingCoeff) {k : ℕ} (hk : k < g.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ k * f.eval g.sortedRootsDesc[k] := by
  have hf_pos : f.IsPosLeadRealRooted := (isPosLeadRealRooted_iff f).mpr ⟨h.2.2.1, hf_lead⟩
  have hg_pos : g.IsPosLeadRealRooted := (isPosLeadRealRooted_iff g).mpr ⟨h.2.2.2.1, hg_lead⟩
  exact eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime hf_pos hg_pos h.isCoprime
    (brandenInterlaces_of_hasInterlacingRoots hf_pos hg_pos h.hasInterlacingRoots) hk

/-- If `f` strictly interlaces `g` and both have positive leading coefficients, then
`(-1)^(k+1) * g(a_k) > 0` at every descending root `a_k` of `f`. -/
theorem HasStrictInterlacingRoots.eval_sortedRootsDesc_right_sign_pos {f g : ℝ[X]}
    (h : HasStrictInterlacingRoots f g) (hf_lead : 0 < f.leadingCoeff)
    (hg_lead : 0 < g.leadingCoeff) {k : ℕ} (hk : k < f.sortedRootsDesc.length) :
    0 < (-1 : ℝ) ^ (k + 1) * g.eval f.sortedRootsDesc[k] := by
  have hf_pos : f.IsPosLeadRealRooted := (isPosLeadRealRooted_iff f).mpr ⟨h.2.2.1, hf_lead⟩
  have hg_pos : g.IsPosLeadRealRooted := (isPosLeadRealRooted_iff g).mpr ⟨h.2.2.2.1, hg_lead⟩
  exact eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime hf_pos hg_pos
    h.isCoprime (brandenInterlaces_of_hasInterlacingRoots hf_pos hg_pos h.hasInterlacingRoots) hk

/-- Rolle's theorem in strict-interlacing form: for every polynomial `p` with simple strictly
negative real roots and degree at least `1`, `p.derivative` strictly interlaces `p`. -/
theorem derivative_hasStrictInterlacingRoots {p : ℝ[X]}
    (hp : p.HasSimpleNegRoots) (hdeg : 1 ≤ p.natDegree) :
    HasStrictInterlacingRoots p.derivative p := by
  obtain ⟨hdp, hdp_deg⟩ := hp.derivative hdeg
  obtain ⟨_, hint⟩ := brandenInterlaces_of_eval_sortedRootsDesc_sign hp.isPosLeadRealRooted
    hp.nodup_roots hdp.leadingCoeff_pos (Or.inr (by omega))
    fun k hk ↦ eval_derivative_sortedRootsDesc_sign_pos hp.isPosLeadRealRooted hp.nodup_roots hk
  have hcop : IsCoprime p.derivative p :=
    isCoprime_of_splits_right_of_eval_ne_zero hp.ne_zero hp.splits fun r hpr hdr ↦ by
      rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr ((mem_roots hp.ne_zero).mpr hpr)) with
        ⟨k, hk, hkr⟩
      have hsign :=
        eval_derivative_sortedRootsDesc_sign_pos hp.isPosLeadRealRooted hp.nodup_roots hk
      rw [hkr, hdr, mul_zero] at hsign
      exact lt_irrefl 0 hsign
  exact (hasStrictInterlacingRoots_iff_isCoprime_and_hasInterlacingRoots
    hdp.ne_zero hp.ne_zero hdp.splits hp.splits).mpr
    ⟨hcop, hint.hasInterlacingRoots hdp.ne_zero hp.ne_zero⟩

/-- Positive witness for `HasStrictInterlacingRoots`: `X + 2` strictly interlaces
`(X + 1) * (X + 3)` since `-3 < -2 < -1`. -/
theorem hasStrictInterlacingRoots_X_add_two_mul :
    HasStrictInterlacingRoots (X + C 2 : ℝ[X]) ((X + C 1) * (X + C 3)) := by
  have hf := isPosLeadRealRooted_X_add_C 2
  have hg := isPosLeadRealRooted_mul (isPosLeadRealRooted_X_add_C 1) (isPosLeadRealRooted_X_add_C 3)
  have hcop : IsCoprime (X + C 2 : ℝ[X]) ((X + C 1) * (X + C 3)) :=
    isCoprime_of_splits_right_of_eval_ne_zero hg.ne_zero hg.splits fun r hgr hfr ↦ by
      simp only [eval_mul, eval_add, eval_X, eval_C] at hgr hfr
      rcases mul_eq_zero.mp hgr with h1 | h3 <;> linarith
  exact (hasStrictInterlacingRoots_iff_isCoprime_and_hasInterlacingRoots
    hf.ne_zero hg.ne_zero hf.splits hg.splits).mpr
    ⟨hcop, brandenInterlaces_X_add_two_mul.hasInterlacingRoots hf.ne_zero hg.ne_zero⟩

/-- Negative witness for `HasStrictInterlacingRoots`: `X + 1` does not strictly interlace
`(X + 1) * (X + 3)` because `-1` is a shared root. -/
theorem not_hasStrictInterlacingRoots_X_add_one_mul :
    ¬ HasStrictInterlacingRoots (X + C 1 : ℝ[X]) ((X + C 1) * (X + C 3)) := fun h ↦ by
  rcases h.isCoprime with ⟨u, v, huv⟩
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval (-1)) huv
  simp at hev

end StrictInterlacing

/-! ### Liu–Wang linear-combination criteria -/

section Criteria

/-- Liu–Wang's weak-interlacing criterion for polynomial linear combinations: if `F = a * f + b * g`
with `deg F ∈ {deg f, deg f + 1}`, `f` is nonzero, `f` and `g` split over `ℝ` with `g` weakly
interlacing `f`, `F` and `g` have leading coefficients of the same sign, and `b(x) ≤ 0` at every
real root `x` of `f`, then `F` splits over `ℝ` and `f` weakly interlaces `F`. -/
theorem splits_and_hasInterlacingRoots_of_linearCombination_nonpos {F f g a b : ℝ[X]}
    (hF : F = a * f + b * g)
    (hdeg : F.natDegree = f.natDegree ∨ F.natDegree = f.natDegree + 1)
    (hf0 : f ≠ 0) (hf : f.Splits) (hg : g.Splits) (hgf : g.HasInterlacingRoots f)
    (hlead : 0 < F.leadingCoeff * g.leadingCoeff)
    (hb : ∀ x : ℝ, f.eval x = 0 → b.eval x ≤ 0) :
    F.Splits ∧ f.HasInterlacingRoots F := by
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mp (right_ne_zero_of_mul hlead.ne')
  rcases exists_sign_unit_pos_leadingCoeff hg0 with ⟨s, hss, hs0, hg₁_lead⟩
  rcases exists_sign_unit_pos_leadingCoeff hf0 with ⟨t, htt, ht0, hf₁_lead⟩
  set F₁ : ℝ[X] := C s * F
  set g₁ : ℝ[X] := C s * g
  set f₁ : ℝ[X] := C t * f
  set a₁ : ℝ[X] := C (s * t) * a
  have hF₁_lead : 0 < F₁.leadingCoeff := by
    have hprod : 0 < F₁.leadingCoeff * g₁.leadingCoeff := by
      simp only [F₁, g₁, leadingCoeff_mul, leadingCoeff_C]
      have hid : (s * F.leadingCoeff) * (s * g.leadingCoeff) =
          (s * s) * (F.leadingCoeff * g.leadingCoeff) := by ring
      rw [hid, hss, one_mul]
      exact hlead
    nlinarith
  have hf₁ : f₁.IsPosLeadRealRooted := (isPosLeadRealRooted_iff f₁).mpr ⟨hf.C_mul t, hf₁_lead⟩
  have hg₁ : g₁.IsPosLeadRealRooted := (isPosLeadRealRooted_iff g₁).mpr ⟨hg.C_mul s, hg₁_lead⟩
  have hg₁f₁ : g₁.BrandenInterlaces f₁ := brandenInterlaces_of_hasInterlacingRoots hg₁ hf₁
    ((hasInterlacingRoots_C_mul_right ht0 g₁ f).mpr
      ((hasInterlacingRoots_C_mul_left hs0 g f).mpr hgf))
  have hF₁_lin : F₁ = a₁ * f₁ + b * g₁ := by
    have hst : C (s * t) * C t = C s := by rw [← C_mul, mul_assoc, htt, mul_one]
    calc F₁ = C s * (a * f + b * g) := by rw [← hF]
      _ = (C s * a) * f + b * (C s * g) := by ring
      _ = ((C (s * t) * C t) * a) * f + b * g₁ := by rw [hst]
      _ = a₁ * f₁ + b * g₁ := by simp only [a₁, f₁]; ring
  rcases exists_isCoprime_factor_of_isPosLeadRealRooted hg₁ hf₁ with
    ⟨h, g₀, f₀, hh, hg₀, hf₀, hcop, hg₁_eq, hf₁_eq⟩
  set F₀ : ℝ[X] := a₁ * f₀ + b * g₀
  have hF₁_eq : F₁ = h * F₀ := by rw [hF₁_lin, hf₁_eq, hg₁_eq]; dsimp only [F₀]; ring
  have hF₀_lead : 0 < F₀.leadingCoeff := by
    have hmul : 0 < h.leadingCoeff * F₀.leadingCoeff := by rwa [← leadingCoeff_mul, ← hF₁_eq]
    nlinarith [hh.leadingCoeff_pos]
  have hF₀_ne : F₀ ≠ 0 := leadingCoeff_ne_zero.mp hF₀_lead.ne'
  have hdeg₀ : F₀.natDegree = f₀.natDegree ∨ F₀.natDegree = f₀.natDegree + 1 := by
    have hdF₁ : F₁.natDegree = F.natDegree := natDegree_C_mul hs0
    have hdf₁ : f₁.natDegree = f.natDegree := natDegree_C_mul ht0
    have hdF_mul : F₁.natDegree = h.natDegree + F₀.natDegree := by
      rw [hF₁_eq, natDegree_mul hh.ne_zero hF₀_ne]
    have hdf_mul : f₁.natDegree = h.natDegree + f₀.natDegree := by
      rw [hf₁_eq, natDegree_mul hh.ne_zero hf₀.ne_zero]
    omega
  have hg₀f₀ : g₀.BrandenInterlaces f₀ :=
    (brandenInterlaces_mul_iff_of_isPosLeadRealRooted hh).mp (hg₁_eq ▸ hf₁_eq ▸ hg₁f₁)
  have hf₀_nd : f₀.roots.Nodup :=
    (hg₀f₀.hasInterlacingRoots hg₀.ne_zero hf₀.ne_zero).nodup_right_of_isCoprime
      hg₀.ne_zero hf₀.ne_zero hcop
  have hsign : ∀ (k : ℕ) (hk : k < f₀.sortedRootsDesc.length),
      0 ≤ (-1 : ℝ) ^ (k + 1) * F₀.eval f₀.sortedRootsDesc[k] := fun k hk ↦ by
    set r := f₀.sortedRootsDesc[k]
    have hf₀r : f₀.eval r = 0 :=
      (mem_roots hf₀.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
    have hfr : f.eval r = 0 := by
      have hf₁r : f₁.eval r = 0 := by rw [hf₁_eq, eval_mul, hf₀r, mul_zero]
      simp only [f₁, eval_mul, eval_C, mul_eq_zero] at hf₁r
      exact hf₁r.resolve_left ht0
    have hF₀r : F₀.eval r = b.eval r * g₀.eval r := by simp [F₀, hf₀r]
    have hg₀_pos : 0 < (-1 : ℝ) ^ k * g₀.eval r :=
      eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime hg₀ hf₀ hcop hg₀f₀ hk
    have hbr : 0 ≤ -b.eval r := neg_nonneg.mpr (hb r hfr)
    rw [hF₀r, show (-1 : ℝ) ^ (k + 1) * (b.eval r * g₀.eval r) =
      (-b.eval r) * ((-1 : ℝ) ^ k * g₀.eval r) by rw [pow_succ]; ring]
    exact mul_nonneg hbr hg₀_pos.le
  rcases brandenInterlaces_right_of_eval_sortedRootsDesc_sign_nonneg hf₀ hf₀_nd hF₀_lead hdeg₀
    hsign with ⟨hF₀, hf₀F₀⟩
  have hF₁_pos : F₁.IsPosLeadRealRooted := hF₁_eq ▸ isPosLeadRealRooted_mul hh hF₀
  have hf₁F₁ : f₁.BrandenInterlaces F₁ := hf₁_eq ▸ hF₁_eq ▸ hf₀F₀.mul_common_left hh
  have hF_unscale : F = C s * F₁ := by
    simp [F₁, ← mul_assoc, ← C_mul, hss]
  refine ⟨hF_unscale ▸ hF₁_pos.splits.C_mul s, ?_⟩
  exact (hasInterlacingRoots_C_mul_right hs0 f F).mp
    ((hasInterlacingRoots_C_mul_left ht0 f F₁).mp
      (hf₁F₁.hasInterlacingRoots hf₁.ne_zero hF₁_pos.ne_zero))

/-- Liu–Wang's strict-interlacing criterion for standard polynomial linear combinations: if
`G = a * f + b * g` where `G, f, g` are standard (zero or positive leading coefficient), `f` and
`g` split over `ℝ` with `g` strictly interlacing `f`, `deg G ≤ deg f`, and `b(x) > 0` at every
real root `x` of `f`, then `G` splits over `ℝ` and either `G = 0` or `G` strictly interlaces
`f`. -/
theorem splits_and_strictInterlacing_of_linearCombination_pos {G f g a b : ℝ[X]}
    (hG : G = a * f + b * g)
    (hG_std : G = 0 ∨ 0 < G.leadingCoeff)
    (hf_std : f = 0 ∨ 0 < f.leadingCoeff)
    (hg_std : g = 0 ∨ 0 < g.leadingCoeff)
    (hf : f.Splits) (hg : g.Splits) (hgf : HasStrictInterlacingRoots g f)
    (hdeg : G.natDegree ≤ f.natDegree)
    (hb : ∀ x : ℝ, f.eval x = 0 → 0 < b.eval x) :
    G.Splits ∧ (G = 0 ∨ HasStrictInterlacingRoots G f) := by
  rcases hG_std with rfl | hG_lead
  · exact ⟨Splits.zero, Or.inl rfl⟩
  · have hG0 : G ≠ 0 := leadingCoeff_ne_zero.mp hG_lead.ne'
    have hg0 : g ≠ 0 := ((hasStrictInterlacingRoots_iff g f).mp hgf).1
    have hf0 : f ≠ 0 := ((hasStrictInterlacingRoots_iff g f).mp hgf).2.1
    have hf_nd : f.roots.Nodup := ((hasStrictInterlacingRoots_iff g f).mp hgf).2.2.2.2.2.1
    have hf_lead : 0 < f.leadingCoeff := hf_std.resolve_left hf0
    have hg_lead : 0 < g.leadingCoeff := hg_std.resolve_left hg0
    have hf_pos : f.IsPosLeadRealRooted := (isPosLeadRealRooted_iff f).mpr ⟨hf, hf_lead⟩
    have hg_pos : g.IsPosLeadRealRooted := (isPosLeadRealRooted_iff g).mpr ⟨hg, hg_lead⟩
    have hsign_G : ∀ (k : ℕ) (hk : k < f.sortedRootsDesc.length),
        0 < (-1 : ℝ) ^ k * G.eval f.sortedRootsDesc[k] := fun k hk ↦ by
      set r := f.sortedRootsDesc[k]
      have hfr : f.eval r = 0 :=
        (mem_roots hf0).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
      have hGr : G.eval r = b.eval r * g.eval r := by simp [hG, hfr]
      have hg_sign : 0 < (-1 : ℝ) ^ k * g.eval r :=
        eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime hg_pos hf_pos
          hgf.isCoprime (brandenInterlaces_of_hasInterlacingRoots hg_pos hf_pos
            hgf.hasInterlacingRoots) hk
      rw [hGr, show (-1 : ℝ) ^ k * (b.eval r * g.eval r) =
        b.eval r * ((-1 : ℝ) ^ k * g.eval r) by ring]
      exact mul_pos (hb r hfr) hg_sign
    have hdeg_low : f.natDegree - 1 ≤ G.natDegree := by
      have hle := sub_one_le_natDegree_of_sortedRootsDesc_sign_pos hG0 hf_nd hsign_G
      have hflen := length_sortedRootsDesc_of_splits hf
      omega
    have hdeg_Gf : f.natDegree = G.natDegree ∨ f.natDegree = G.natDegree + 1 := by omega
    rcases brandenInterlaces_of_eval_sortedRootsDesc_sign hf_pos hf_nd hG_lead hdeg_Gf hsign_G with
      ⟨hG_pos, hGf_br⟩
    have hcop_Gf : IsCoprime G f :=
      isCoprime_of_splits_right_of_eval_ne_zero hf0 hf fun r hfr hGr ↦ by
        rcases List.getElem_of_mem (mem_sortedRootsDesc.mpr ((mem_roots hf0).mpr hfr)) with
          ⟨k, hk, hkr⟩
        have hpos := hsign_G k hk
        rw [hkr, hGr, mul_zero] at hpos
        exact lt_irrefl 0 hpos
    exact ⟨hG_pos.splits, Or.inr
      ((hasStrictInterlacingRoots_iff_isCoprime_and_hasInterlacingRoots
        hG_pos.ne_zero hf0 hG_pos.splits hf).mpr
        ⟨hcop_Gf, hGf_br.hasInterlacingRoots hG_pos.ne_zero hf0⟩)⟩

/-- Positive-degree refinement of `splits_and_strictInterlacing_of_linearCombination_pos`: when
`1 ≤ f.natDegree`, `f` has at least one real root where `G` is nonzero, ruling out `G = 0` and
yielding `G ≠ 0`, `0 < G.leadingCoeff`, `G.Splits`, and `HasStrictInterlacingRoots G f`. -/
theorem liuWang_strict_interlacing_of_pos_natDegree {G f g a b : ℝ[X]}
    (hG : G = a * f + b * g)
    (hG_std : G = 0 ∨ 0 < G.leadingCoeff)
    (hf_std : f = 0 ∨ 0 < f.leadingCoeff)
    (hg_std : g = 0 ∨ 0 < g.leadingCoeff)
    (hf : f.Splits) (hg : g.Splits) (hgf : HasStrictInterlacingRoots g f)
    (hdeg : G.natDegree ≤ f.natDegree) (hf_deg : 1 ≤ f.natDegree)
    (hb : ∀ x : ℝ, f.eval x = 0 → 0 < b.eval x) :
    G ≠ 0 ∧ 0 < G.leadingCoeff ∧ G.Splits ∧ HasStrictInterlacingRoots G f := by
  obtain ⟨hG_splits, hG_or⟩ :=
    splits_and_strictInterlacing_of_linearCombination_pos hG hG_std hf_std hg_std hf hg hgf hdeg hb
  have hG_ne : G ≠ 0 := fun hG0 ↦ by
    have hf0 : f ≠ 0 := ((hasStrictInterlacingRoots_iff g f).mp hgf).2.1
    have hlen : 0 < f.sortedRootsDesc.length := by
      rw [length_sortedRootsDesc_of_splits hf]; exact hf_deg
    set r := f.sortedRootsDesc[0]
    have hfr : f.eval r = 0 :=
      (mem_roots hf0).mp (mem_sortedRootsDesc.mp (List.getElem_mem hlen))
    have hgr_ne : g.eval r ≠ 0 := fun hgr ↦ by
      rcases hgf.isCoprime with ⟨u, v, huv⟩
      have hev := congrArg (fun p : ℝ[X] ↦ p.eval r) huv
      simp [hfr, hgr] at hev
    have hGr : G.eval r = b.eval r * g.eval r := by simp [hG, hfr]
    rw [hG0, eval_zero] at hGr
    exact mul_ne_zero (hb r hfr).ne' hgr_ne hGr.symm
  exact ⟨hG_ne, hG_std.resolve_left hG_ne, hG_splits, hG_or.resolve_left hG_ne⟩

end Criteria

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for `splits_and_hasInterlacingRoots_of_linearCombination_nonpos`:
applying `a = X + 1` and `b = X` to `f = (X + 1)(X + 3)` and `g = X + 2` yields the real-rooted
cubic `X^3 + 6 X^2 + 9 X + 3` interlaced by `f`. -/
theorem liuWang_nonpos_witness :
    (X ^ 3 + C 6 * X ^ 2 + C 9 * X + C 3 : ℝ[X]).Splits ∧
      ((X + C 1) * (X + C 3) : ℝ[X]).HasInterlacingRoots
        (X ^ 3 + C 6 * X ^ 2 + C 9 * X + C 3) := by
  set f : ℝ[X] := (X + C 1) * (X + C 3)
  set g : ℝ[X] := X + C 2
  set F : ℝ[X] := X ^ 3 + C 6 * X ^ 2 + C 9 * X + C 3
  have hf_pos :=
    isPosLeadRealRooted_mul (isPosLeadRealRooted_X_add_C 1) (isPosLeadRealRooted_X_add_C 3)
  have hg_pos := isPosLeadRealRooted_X_add_C 2
  have hf_deg : f.natDegree = 2 := by
    rw [natDegree_mul (isPosLeadRealRooted_X_add_C 1).ne_zero
      (isPosLeadRealRooted_X_add_C 3).ne_zero, natDegree_X_add_C, natDegree_X_add_C]
  have hF_deg : F.natDegree = 3 := by
    have h2 : (X ^ 3 + C 6 * X ^ 2 : ℝ[X]).natDegree = 3 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;>
        simp [natDegree_C_mul (by norm_num : (6 : ℝ) ≠ 0)]
    have h1 : (X ^ 3 + C 6 * X ^ 2 + C 9 * X : ℝ[X]).natDegree = 3 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by
        rw [h2, natDegree_C_mul (by norm_num : (9 : ℝ) ≠ 0), natDegree_X]; omega), h2]
    rw [show F = (X ^ 3 + C 6 * X ^ 2 + C 9 * X) + C 3 from rfl,
      natDegree_add_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; omega), h1]
  have hF_lead : 0 < F.leadingCoeff := by
    rw [leadingCoeff, hF_deg]; simp [F]
  have hF_eq : F = (X + C 1) * f + X * g := by
    simp only [F, f, g, map_ofNat, C_1]; ring
  exact splits_and_hasInterlacingRoots_of_linearCombination_nonpos hF_eq (Or.inr (by omega))
    hf_pos.ne_zero hf_pos.splits hg_pos.splits
    hasStrictInterlacingRoots_X_add_two_mul.hasInterlacingRoots
    (mul_pos hF_lead hg_pos.leadingCoeff_pos) fun x hx ↦ by
      simp only [f, eval_mul, eval_add, eval_X, eval_C, mul_eq_zero] at hx
      rcases hx with hx1 | hx3 <;> simp only [eval_X] <;> linarith

/-- Non-vacuity witness for `liuWang_strict_interlacing_of_pos_natDegree` and
`splits_and_strictInterlacing_of_linearCombination_pos`: applying `a = 2` and `b = 1 - X` to
`f = (X + 1)(X + 3)` and `g = X + 2` yields `G = X^2 + 7 X + 8` strictly interlacing `f`. -/
theorem liuWang_pos_witness :
    (X ^ 2 + C 7 * X + C 8 : ℝ[X]) ≠ 0 ∧
      0 < (X ^ 2 + C 7 * X + C 8 : ℝ[X]).leadingCoeff ∧
      (X ^ 2 + C 7 * X + C 8 : ℝ[X]).Splits ∧
      HasStrictInterlacingRoots (X ^ 2 + C 7 * X + C 8 : ℝ[X]) ((X + C 1) * (X + C 3)) := by
  set f : ℝ[X] := (X + C 1) * (X + C 3)
  set g : ℝ[X] := X + C 2
  set G : ℝ[X] := X ^ 2 + C 7 * X + C 8
  have hf_pos :=
    isPosLeadRealRooted_mul (isPosLeadRealRooted_X_add_C 1) (isPosLeadRealRooted_X_add_C 3)
  have hg_pos := isPosLeadRealRooted_X_add_C 2
  have hf_deg : f.natDegree = 2 := by
    rw [natDegree_mul (isPosLeadRealRooted_X_add_C 1).ne_zero
      (isPosLeadRealRooted_X_add_C 3).ne_zero, natDegree_X_add_C, natDegree_X_add_C]
  have hG_deg : G.natDegree = 2 := by
    have h1 : (X ^ 2 + C 7 * X : ℝ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_left_of_natDegree_lt] <;>
        simp [natDegree_C_mul (by norm_num : (7 : ℝ) ≠ 0)]
    rw [show G = (X ^ 2 + C 7 * X) + C 8 from rfl,
      natDegree_add_eq_left_of_natDegree_lt (by rw [h1, natDegree_C]; omega), h1]
  have hG_lead : 0 < G.leadingCoeff := by
    rw [leadingCoeff, hG_deg]; simp [G]
  have hG_eq : G = C 2 * f + (C 1 - X) * g := by
    simp only [G, f, g, map_ofNat, C_1]; ring
  exact liuWang_strict_interlacing_of_pos_natDegree hG_eq (Or.inr hG_lead)
    (Or.inr hf_pos.leadingCoeff_pos) (Or.inr hg_pos.leadingCoeff_pos) hf_pos.splits hg_pos.splits
    hasStrictInterlacingRoots_X_add_two_mul (by omega) (by omega) fun x hx ↦ by
      simp only [f, eval_mul, eval_add, eval_X, eval_C, mul_eq_zero] at hx
      simp only [eval_sub, eval_C, eval_X]
      rcases hx with hx1 | hx3 <;> linarith

/-- Boundary sharpness witness for `splits_and_strictInterlacing_of_linearCombination_pos` at
`deg f = 0`: for `f = 1`, `g = 1`, `a = -1`, `b = 1`, all hypotheses hold and `G = 0` realizes the
left branch of `G = 0 ∨ HasStrictInterlacingRoots G f`. -/
theorem liuWang_pos_zero_witness :
    (0 : ℝ[X]).Splits ∧ ((0 : ℝ[X]) = 0 ∨ HasStrictInterlacingRoots (0 : ℝ[X]) 1) := by
  have h1 := isPosLeadRealRooted_one
  have hstrict : HasStrictInterlacingRoots (1 : ℝ[X]) 1 :=
    (hasStrictInterlacingRoots_iff_isCoprime_and_hasInterlacingRoots
      h1.ne_zero h1.ne_zero h1.splits h1.splits).mpr
      ⟨isCoprime_one_left, hasInterlacingRoots_self 1⟩
  exact splits_and_strictInterlacing_of_linearCombination_pos
    (a := -1) (b := 1) (by ring) (Or.inl rfl) (Or.inr h1.leadingCoeff_pos)
    (Or.inr h1.leadingCoeff_pos) h1.splits h1.splits hstrict (by simp)
    fun x hx ↦ by simp at hx

end Witnesses

end Papers.arxiv_2610_37931
