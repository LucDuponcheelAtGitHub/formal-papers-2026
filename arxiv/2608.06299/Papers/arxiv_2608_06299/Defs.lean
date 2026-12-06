module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanghoon Kwon, "Exact renewal laws for
   minimal common-denominator profiles in simultaneous Laurent-series approximation",
   arXiv:2608.06299 (v1), https://arxiv.org/abs/2608.06299. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.ContinuedFraction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Nth
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Polynomial.DegreeLT

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Deterministic Stacked Hankel Kernels and Minimal Common-Denominator Profiles

This module develops the deterministic algebraic and combinatorial foundations for simultaneous
Laurent-series approximation over an arbitrary field `F`, adapted from Sanghoon Kwon,
*Exact Renewal Laws for Minimal Common-Denominator Profiles in Simultaneous Laurent-Series
Approximation* (`arXiv:2608.06299v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Cancellation length and common cancellation depth**: `negCoeff`, `cancelLen`, `denomLen`,
  `commonCancelDepth`, together with ultrametric characterization via `LaurentSeries.infFracAbs`.
- **Stacked Hankel matrices and kernels**: `hankelBlock`, `stackedHankel`, `hankelKernel`,
  `hankelKernelEquivKer`, rank-nullity lower bounds, and `mem_hankelKernel_iff_commonCancelDepth`.
- **Minimal denominator profiles and unique monic generators**: `minDenomLen`, `bestDepth`,
  `finrank_hankelKernel_minDenomLen`, `minDenomPoly`, `attainedLen`, and `attainedCount`.
- **Stopping horizons, fresh residuals, renewal epochs, and jump clocks**: `stopHorizon`,
  `residualVec`, `jumpInd`, `profileCount`, `renewalEpoch`, `plateauLen`, `profileJump`,
  `dimSlack`, `shiftedNullity`, `kernelGrowthEpoch`, and `jumpClockIndex`.
- **Joint linear complexity and record slack**: `jointLinComplexity`, `denomSlack`, and
  `recordSlack`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 2 (`\label{sec:local-hankel}`): Definition 2.1 (`cancelLen`), common cancellation depth
  (`commonCancelDepth`), Hankel blocks and stacked kernels (`hankelBlock`, `stackedHankel`,
  `hankelKernel`), Lemma 2.2 (`mem_hankelKernel_iff_commonCancelDepth`,
  `mem_hankelKernel_iff_commonCancelDepth_of_ne_zero`).
- Section 3.1–3.3 (`\label{sec:denominator-profile}`): Definition 3.1 (`minDenomLen`,
  `bestDepth`), Lemma 3.2 (`finrank_hankelKernel_minDenomLen`,
  `existsUnique_monic_mem_hankelKernel_minDenomLen`, `minDenomPoly`), Definition 3.3
  (`attainedLen`, `attainedCount`).
- Section 4 (`\label{sec:renewal}`): stopping horizons (`stopHorizon`), residual vectors
  (`residualVec`), deterministic renewal dichotomy (`hankelKernel_succ_minDenomLen`,
  `minDenomLen_lt_succ_iff`, `jumpInd_eq_ite_residualVec_ne_zero`), renewal epochs and plateaux
  (`renewalEpoch`, `plateauLen`), shifted nullities and kernel-growth epochs (`profileJump`,
  `dimSlack`, `shiftedNullity`, `kernelGrowthEpoch`), deterministic jump-clock uniqueness
  (`existsUnique_jumpClock`, `jumpClockIndex`, `profileJump_le_dimSlack_add`), and profile counts
  (`profileCount`, `profileCount_eq_card_image`).
- Section 5 (`\label{sec:density}`): identity `attainedCount_eq_profileCount_bestDepth`.
- Section 6 (`\label{sec:joint}`): joint linear complexity (`jointLinComplexity`), denominator
  slack (`denomSlack`), and record slack (`recordSlack`).
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2608_06299

section CancellationAndHankel

variable {F : Type*} [Field F] {r : ℕ}

/-- Negative-power coefficient extraction $[t^{-a}] x$ for $x \in F(\!(t^{-1})\!)$. -/
def negCoeff (x : LaurentSeries F) (a : ℕ) : F := x.coeff (a : ℤ)
/-- Unapplied definitional equation for `negCoeff`. -/
theorem negCoeff_def (x : LaurentSeries F) : negCoeff x = fun a : ℕ ↦ x.coeff (a : ℤ) := by rfl
/-- Evaluation formula for `negCoeff`. -/
@[simp, grind =] theorem negCoeff_apply (x : LaurentSeries F) (a : ℕ) :
    negCoeff x a = x.coeff (a : ℤ) := by rfl
private theorem poly_eq_sum_fin_of_mem_degreeLT {d : ℕ} {Q : Polynomial F}
    (hQ : Q ∈ Polynomial.degreeLT F d) :
    Q = ∑ k : Fin d, Polynomial.monomial k.1 (Q.coeff k.1) := by
  ext m
  have hsum : (∑ k : Fin d, Polynomial.monomial k.1 (Q.coeff k.1)).coeff m =
      ∑ k : Fin d, (Polynomial.monomial k.1 (Q.coeff k.1)).coeff m := by simp
  rw [hsum]
  by_cases hm : m < d
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb; exact Polynomial.coeff_monomial_of_ne _ (fun h ↦ hb (Fin.ext h.symm))
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  · rw [Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hQ) (Nat.cast_le.mpr (not_lt.mp hm)))]
    exact (Finset.sum_eq_zero fun k _ ↦ Polynomial.coeff_monomial_of_ne _ (by omega)).symm
/-- Convolution formula for the negative-power coefficients of $Q \cdot y$ when $\deg Q < d$. -/
theorem negCoeff_polyAtInf_mul {d : ℕ} {Q : Polynomial F} (hQ : Q ∈ Polynomial.degreeLT F d)
    (y : LaurentSeries F) (a : ℕ) :
    (LaurentSeries.polyAtInf Q * y).coeff (a : ℤ) =
      ∑ k : Fin d, Q.coeff k.1 * y.coeff (((a + k.1 : ℕ) : ℤ)) := by
  conv_lhs => rw [poly_eq_sum_fin_of_mem_degreeLT hQ]
  rw [map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LaurentSeries.polyAtInf_monomial, HahnSeries.coeff_single_mul]; congr 2; omega
/-- Cancellation length $c(x) \in \mathbb{N}_\infty$ of the fractional part of $x$. -/
noncomputable def cancelLen (x : LaurentSeries F) : ℕ∞ :=
  sSup {(n : ℕ∞) | ∃ m : ℕ, n = m ∧ ∀ a : ℕ, 1 ≤ a → a ≤ m → x.coeff (a : ℤ) = 0}
/-- Definitional formula for `cancelLen`. -/
theorem cancelLen_def (x : LaurentSeries F) :
    cancelLen x =
      sSup {(n : ℕ∞) | ∃ m : ℕ, n = m ∧ ∀ a : ℕ, 1 ≤ a → a ≤ m → x.coeff (a : ℤ) = 0} := by rfl
/-- Lower-bound characterization $n \le c(x)$ via vanishing of $[t^{-1}] x, \dots, [t^{-n}] x$. -/
@[simp, grind =] theorem coe_le_cancelLen_iff {x : LaurentSeries F} {n : ℕ} :
    ((n : ℕ) : ℕ∞) ≤ cancelLen x ↔ ∀ a : ℕ, 1 ≤ a → a ≤ n → x.coeff (a : ℤ) = 0 := by
  rw [cancelLen_def]
  refine ⟨fun hle a ha1 han ↦ ?_, fun h ↦ le_sSup ⟨n, rfl, h⟩⟩
  by_contra hne
  have hub : sSup {(n : ℕ∞) | ∃ m : ℕ, n = m ∧ ∀ a : ℕ, 1 ≤ a → a ≤ m → x.coeff (a : ℤ) = 0} ≤
      ((a - 1 : ℕ) : ℕ∞) := by
    refine sSup_le ?_; rintro _ ⟨m, rfl, hm⟩
    exact Nat.cast_le.mpr (by by_contra hlt; exact hne (hm a ha1 (by omega)))
  have hnat : n ≤ a - 1 := Nat.cast_le.mp (hle.trans hub); omega
/-- Strict upper-bound characterization $c(x) < n$ via nonvanishing among the first $n$ terms. -/
theorem cancelLen_lt_coe_iff {x : LaurentSeries F} {n : ℕ} :
    cancelLen x < ((n : ℕ) : ℕ∞) ↔ ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ x.coeff (a : ℤ) ≠ 0 := by
  rw [← not_le, coe_le_cancelLen_iff]; push Not; rfl
/-- Exact finite-value characterization $c(x) = n$. -/
theorem cancelLen_eq_coe_iff {x : LaurentSeries F} {n : ℕ} :
    cancelLen x = ((n : ℕ) : ℕ∞) ↔
      (∀ a : ℕ, 1 ≤ a → a ≤ n → x.coeff (a : ℤ) = 0) ∧ x.coeff ((n : ℤ) + 1) ≠ 0 := by
  have hle_lt : cancelLen x = ((n : ℕ) : ℕ∞) ↔
      ((n : ℕ) : ℕ∞) ≤ cancelLen x ∧ cancelLen x < ((n + 1 : ℕ) : ℕ∞) := by
    cases cancelLen x with
    | top => simp
    | coe m => simp only [Nat.cast_inj, Nat.cast_le, Nat.cast_lt]; omega
  rw [hle_lt, coe_le_cancelLen_iff, cancelLen_lt_coe_iff]
  constructor
  · rintro ⟨h0, a, ha1, han1, hne⟩
    have haeq : a = n + 1 := by by_contra hne_a; exact hne (h0 a ha1 (by omega))
    subst haeq; exact ⟨h0, by simpa [Nat.cast_add, Nat.cast_one] using hne⟩
  · rintro ⟨h0, hne⟩
    exact ⟨h0, n + 1, by omega, le_rfl, by simpa [Nat.cast_add, Nat.cast_one] using hne⟩
/-- Infinite cancellation length occurs precisely when the fractional part vanishes. -/
@[simp, grind =] theorem cancelLen_eq_top_iff {x : LaurentSeries F} :
    cancelLen x = ⊤ ↔ LaurentSeries.tailCutoffProj F 1 x = 0 := by
  have htop : cancelLen x = ⊤ ↔ ∀ n : ℕ, ((n : ℕ) : ℕ∞) ≤ cancelLen x := by
    refine ⟨fun h n ↦ h ▸ le_top, fun h ↦ ?_⟩
    cases hc : cancelLen x with
    | top => rfl
    | coe m => have hm := h (m + 1); rw [hc, Nat.cast_le] at hm; omega
  rw [htop]; simp_rw [coe_le_cancelLen_iff]
  constructor
  · intro h; ext k
    rw [LaurentSeries.coeff_tailCutoffProj, HahnSeries.coeff_zero]
    split_ifs with hk
    · lift k to ℕ using (by omega); exact h k k (by omega) le_rfl
    · rfl
  · intro h n a ha1 _
    have hc := congrArg (fun f : LaurentSeries F ↦ f.coeff (a : ℤ)) h
    rwa [LaurentSeries.coeff_tailCutoffProj, ite_eq_left_iff.mpr (fun hlt ↦ by omega),
      HahnSeries.coeff_zero] at hc
/-- Zero Laurent series has infinite cancellation length. -/
@[simp, grind =] theorem cancelLen_zero : cancelLen (0 : LaurentSeries F) = ⊤ := by simp
private theorem eq_of_forall_coe_le_iff {u v : ℕ∞}
    (h : ∀ n : ℕ, ((n : ℕ) : ℕ∞) ≤ u ↔ ((n : ℕ) : ℕ∞) ≤ v) : u = v := by
  cases u with
  | top =>
    cases v with
    | top => rfl
    | coe m => exact absurd (Nat.cast_le.mp ((h (m + 1)).mp le_top)) (by omega)
  | coe m =>
    cases v with
    | top => exact absurd (Nat.cast_le.mp ((h (m + 1)).mpr le_top)) (by omega)
    | coe k =>
      exact congrArg Nat.cast (le_antisymm (Nat.cast_le.mp ((h m).mp le_rfl))
        (Nat.cast_le.mp ((h k).mpr le_rfl)))
/-- Adding an embedded polynomial leaves the cancellation length unchanged. -/
@[simp, grind =] theorem cancelLen_add_polyAtInf (x : LaurentSeries F) (P : Polynomial F) :
    cancelLen (x + LaurentSeries.polyAtInf P) = cancelLen x := by
  refine eq_of_forall_coe_le_iff fun n ↦ ?_
  simp only [coe_le_cancelLen_iff, HahnSeries.coeff_add]
  refine forall₃_congr fun a ha1 _ ↦ ?_
  rw [LaurentSeries.coeff_polyAtInf_of_pos P (by omega), add_zero]
/-- Scaling by a nonzero field element leaves the cancellation length unchanged. -/
theorem cancelLen_smul {c : F} (hc : c ≠ 0) (x : LaurentSeries F) :
    cancelLen (c • x) = cancelLen x := by
  refine eq_of_forall_coe_le_iff fun n ↦ ?_
  simp only [coe_le_cancelLen_iff, HahnSeries.coeff_smul, smul_eq_mul, mul_eq_zero, hc, false_or]
/-- Ultrametric characterization $c(x) \ge n \iff \|x\|_q \le q^{-(n+1)}$ for real $q > 1$. -/
theorem coe_le_cancelLen_iff_infFracAbs {q : ℝ} (hq : 1 < q) (x : LaurentSeries F) (n : ℕ) :
    ((n : ℕ) : ℕ∞) ≤ cancelLen x ↔ LaurentSeries.infFracAbs q x ≤ q ^ (-((n : ℤ) + 1)) := by
  rw [coe_le_cancelLen_iff, LaurentSeries.infFracAbs_def, LaurentSeries.infAbs_le_zpow_iff hq,
    neg_neg]
  constructor
  · intro h k hk
    rw [LaurentSeries.coeff_tailCutoffProj]
    split_ifs with h1
    · lift k to ℕ using (by omega); exact h k (by omega) (by omega)
    · rfl
  · intro h a ha1 han
    have hk := h (a : ℤ) (by omega)
    rwa [LaurentSeries.coeff_tailCutoffProj, ite_eq_left_iff.mpr (fun hlt ↦ by omega)] at hk
/-- Denominator coefficient length $d(Q) = \deg Q + 1$ of a polynomial $Q \in F[t]$. -/
def denomLen (Q : Polynomial F) : ℕ := Q.natDegree + 1
/-- Unapplied definitional formula for `denomLen`. -/
theorem denomLen_def : (denomLen (F := F)) = fun Q ↦ Q.natDegree + 1 := by rfl
/-- Evaluation formula for `denomLen`. -/
@[simp, grind =] theorem denomLen_apply (Q : Polynomial F) :
    denomLen Q = Q.natDegree + 1 := by rfl
/-- Every polynomial has `denomLen` at least $1$. -/
theorem one_le_denomLen (Q : Polynomial F) : 1 ≤ denomLen Q := by simp [denomLen_apply]
/-- A nonzero polynomial belongs to $V_d$ if and only if its coefficient length is at most $d$. -/
theorem mem_degreeLT_iff_denomLen_le {Q : Polynomial F} {d : ℕ} (hQ : Q ≠ 0) :
    Q ∈ Polynomial.degreeLT F d ↔ denomLen Q ≤ d := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hQ, denomLen_apply, Nat.cast_lt]
  omega
/-- Common cancellation depth $m_r(Q) = \min_{1 \le i \le r} c(Q \alpha_i) \in \mathbb{N}_\infty$.
-/
noncomputable def commonCancelDepth (α : Fin r → LaurentSeries F) (Q : Polynomial F) : ℕ∞ :=
  Finset.univ.inf fun i : Fin r ↦ cancelLen (LaurentSeries.polyAtInf Q * α i)
/-- Definitional formula for `commonCancelDepth`. -/
theorem commonCancelDepth_def (α : Fin r → LaurentSeries F) (Q : Polynomial F) :
    commonCancelDepth α Q =
      Finset.univ.inf fun i : Fin r ↦ cancelLen (LaurentSeries.polyAtInf Q * α i) := by rfl
/-- The zero polynomial has infinite common cancellation depth. -/
@[simp, grind =] theorem commonCancelDepth_zero (α : Fin r → LaurentSeries F) :
    commonCancelDepth α 0 = ⊤ := by simp [commonCancelDepth_def]
/-- Lower-bound characterization $n \le m_r(Q)$ via coordinatewise cancellation lengths. -/
@[simp, grind =] theorem coe_le_commonCancelDepth_iff {α : Fin r → LaurentSeries F}
    {Q : Polynomial F} {n : ℕ} :
    ((n : ℕ) : ℕ∞) ≤ commonCancelDepth α Q ↔
      ∀ i : Fin r, ((n : ℕ) : ℕ∞) ≤ cancelLen (LaurentSeries.polyAtInf Q * α i) := by
  simp [commonCancelDepth_def]
private theorem polyAtInf_smul_mul (c : F) (Q : Polynomial F) (y : LaurentSeries F) :
    LaurentSeries.polyAtInf (c • Q) * y = c • (LaurentSeries.polyAtInf Q * y) := by
  rw [Polynomial.smul_eq_C_mul, map_mul, LaurentSeries.polyAtInf_C]
  ext m; simp [HahnSeries.C_apply, smul_mul_assoc]
/-- Scaling a polynomial denominator by a nonzero scalar preserves `commonCancelDepth`. -/
theorem commonCancelDepth_smul (α : Fin r → LaurentSeries F) {c : F} (hc : c ≠ 0)
    (Q : Polynomial F) : commonCancelDepth α (c • Q) = commonCancelDepth α Q := by
  rw [commonCancelDepth_def, commonCancelDepth_def]
  exact Finset.inf_congr rfl fun i _ ↦ by rw [polyAtInf_smul_mul, cancelLen_smul hc]
/-- Single-coordinate $n \times d$ Hankel block with $(j, k)$-entry $[t^{-(j+1+k)}] x$. -/
def hankelBlock (x : LaurentSeries F) (n d : ℕ) : Matrix (Fin n) (Fin d) F :=
  Matrix.of fun j k ↦ x.coeff (((j.1 + 1 + k.1 : ℕ) : ℤ))
/-- Definitional formula for `hankelBlock`. -/
theorem hankelBlock_def (x : LaurentSeries F) (n d : ℕ) :
    hankelBlock x n d = Matrix.of fun j k ↦ x.coeff (((j.1 + 1 + k.1 : ℕ) : ℤ)) := by rfl
/-- Entrywise evaluation of `hankelBlock`. -/
@[simp, grind =] theorem hankelBlock_apply (x : LaurentSeries F) (n d : ℕ) (j : Fin n)
    (k : Fin d) : hankelBlock x n d j k = x.coeff (((j.1 + 1 + k.1 : ℕ) : ℤ)) := by rfl
/-- Stacked $rn \times d$ Hankel matrix $H_\alpha^{(r)}(n; d)$ indexed by `Fin r × Fin n` rows. -/
def stackedHankel (α : Fin r → LaurentSeries F) (n d : ℕ) : Matrix (Fin r × Fin n) (Fin d) F :=
  Matrix.of fun ij k ↦ (α ij.1).coeff (((ij.2.1 + 1 + k.1 : ℕ) : ℤ))
/-- Definitional formula for `stackedHankel`. -/
theorem stackedHankel_def (α : Fin r → LaurentSeries F) (n d : ℕ) :
    stackedHankel α n d = Matrix.of fun ij k ↦ (α ij.1).coeff (((ij.2.1 + 1 + k.1 : ℕ) : ℤ)) := by
  rfl
/-- Entrywise evaluation of `stackedHankel`. -/
@[simp, grind =] theorem stackedHankel_apply (α : Fin r → LaurentSeries F) (n d : ℕ)
    (ij : Fin r × Fin n) (k : Fin d) :
    stackedHankel α n d ij k = (α ij.1).coeff (((ij.2.1 + 1 + k.1 : ℕ) : ℤ)) := by rfl
/-- Each coordinate slice of `stackedHankel` coincides with `hankelBlock`. -/
theorem stackedHankel_mk_eq_hankelBlock (α : Fin r → LaurentSeries F) (n d : ℕ) (i : Fin r)
    (j : Fin n) (k : Fin d) : stackedHankel α n d (i, j) k = hankelBlock (α i) n d j k := by rfl
/-- Stacked Hankel kernel $\mathcal{K}_d^{(r)}(n) \subseteq V_d \subseteq F[t]$. -/
noncomputable def hankelKernel (α : Fin r → LaurentSeries F) (n d : ℕ) :
    Submodule F (Polynomial F) :=
  Submodule.map (Polynomial.degreeLT F d).subtype
    (Submodule.comap (Polynomial.degreeLTEquiv F d).toLinearMap
      (LinearMap.ker (Matrix.mulVecLin (stackedHankel α n d))))
/-- Definitional formula for `hankelKernel`. -/
theorem hankelKernel_def (α : Fin r → LaurentSeries F) (n d : ℕ) :
    hankelKernel α n d =
      Submodule.map (Polynomial.degreeLT F d).subtype
        (Submodule.comap (Polynomial.degreeLTEquiv F d).toLinearMap
          (LinearMap.ker (Matrix.mulVecLin (stackedHankel α n d)))) := by rfl
/-- Every stacked Hankel kernel at length $d$ lies inside $V_d$. -/
theorem hankelKernel_le_degreeLT (α : Fin r → LaurentSeries F) (n d : ℕ) :
    hankelKernel α n d ≤ Polynomial.degreeLT F d := by rintro _ ⟨⟨Q, hQ⟩, _, rfl⟩; exact hQ
/-- Membership characterization of `hankelKernel` via `Polynomial.degreeLT` and `mulVec`. -/
theorem mem_hankelKernel_iff {α : Fin r → LaurentSeries F} {n d : ℕ} {Q : Polynomial F} :
    Q ∈ hankelKernel α n d ↔
      Q ∈ Polynomial.degreeLT F d ∧
        stackedHankel α n d *ᵥ (fun k : Fin d ↦ Q.coeff k.1) = 0 := by
  rw [hankelKernel_def, Submodule.mem_map]
  constructor
  · rintro ⟨⟨P, hP⟩, hker, rfl⟩
    exact ⟨hP, by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Polynomial.degreeLTEquiv]
      using hker⟩
  · rintro ⟨hQ, hmul⟩
    exact ⟨⟨Q, hQ⟩, by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Polynomial.degreeLTEquiv]
      using hmul, rfl⟩
/-- At length $d = 0$, the stacked Hankel kernel is trivial. -/
@[simp, grind =] theorem hankelKernel_zero_right (α : Fin r → LaurentSeries F) (n : ℕ) :
    hankelKernel α n 0 = ⊥ := by
  rw [eq_bot_iff]
  refine (hankelKernel_le_degreeLT α n 0).trans fun Q hQ ↦ ?_
  by_contra hne
  exact absurd ((mem_degreeLT_iff_denomLen_le hne).mp hQ) (by have := one_le_denomLen Q; omega)
/-- At depth $n = 0$, the stacked Hankel kernel is the full polynomial space $V_d$. -/
@[simp, grind =] theorem hankelKernel_zero_left (α : Fin r → LaurentSeries F) (d : ℕ) :
    hankelKernel α 0 d = Polynomial.degreeLT F d := by
  ext Q; rw [mem_hankelKernel_iff, and_iff_left_iff_imp]; intro _; ext ⟨_, j⟩; exact Fin.elim0 j
/-- Linear equivalence between `hankelKernel` and `ker (mulVecLin (stackedHankel α n d))`. -/
noncomputable def hankelKernelEquivKer (α : Fin r → LaurentSeries F) (n d : ℕ) :
    ↥(hankelKernel α n d) ≃ₗ[F] ↥(LinearMap.ker (Matrix.mulVecLin (stackedHankel α n d))) where
  toFun Q := ⟨fun k : Fin d ↦ Q.1.coeff k.1, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact (mem_hankelKernel_iff.mp Q.2).2⟩
  map_add' P Q := by ext k; simp
  map_smul' c P := by ext k; simp
  invFun v := ⟨((Polynomial.degreeLTEquiv F d).symm v.1 : Polynomial F), by
    rw [mem_hankelKernel_iff]; refine ⟨Subtype.prop _, ?_⟩
    have hv : stackedHankel α n d *ᵥ v.1 = 0 := LinearMap.mem_ker.mp v.2
    have hfun : (fun k : Fin d ↦ (((Polynomial.degreeLTEquiv F d).symm v.1 :
        ↥(Polynomial.degreeLT F d)) : Polynomial F).coeff k.1) = v.1 := by
      simpa [Polynomial.degreeLTEquiv] using (Polynomial.degreeLTEquiv F d).apply_symm_apply v.1
    rwa [hfun]⟩
  left_inv Q := by
    ext m; have hQ : Q.1 ∈ Polynomial.degreeLT F d := (mem_hankelKernel_iff.mp Q.2).1
    have hsymm := (Polynomial.degreeLTEquiv F d).symm_apply_eq.mpr (rfl :
      Polynomial.degreeLTEquiv F d ⟨Q.1, hQ⟩ = fun k : Fin d ↦ Q.1.coeff k.1)
    exact congrArg (fun p : ↥(Polynomial.degreeLT F d) ↦ p.1.coeff m) hsymm
  right_inv v := by
    ext k; simpa [Polynomial.degreeLTEquiv] using
      congrFun ((Polynomial.degreeLTEquiv F d).apply_symm_apply v.1) k
/-- Coordinate evaluation of `hankelKernelEquivKer`. -/
@[simp, grind =] theorem hankelKernelEquivKer_apply (α : Fin r → LaurentSeries F) (n d : ℕ)
    (Q : ↥(hankelKernel α n d)) (k : Fin d) :
    (hankelKernelEquivKer α n d Q).1 k = Q.1.coeff k.1 := by rfl
/-- Every stacked Hankel kernel is finite-dimensional over `F`. -/
instance instFiniteDimensionalHankelKernel (α : Fin r → LaurentSeries F) (n d : ℕ) :
    FiniteDimensional F ↥(hankelKernel α n d) :=
  Module.Finite.equiv (hankelKernelEquivKer α n d).symm
/-- The dimension of `hankelKernel α n d` equals the nullity of `stackedHankel α n d`. -/
theorem finrank_hankelKernel_eq_finrank_ker (α : Fin r → LaurentSeries F) (n d : ℕ) :
    Module.finrank F ↥(hankelKernel α n d) =
      Module.finrank F ↥(LinearMap.ker (Matrix.mulVecLin (stackedHankel α n d))) := by
  exact LinearEquiv.finrank_eq (hankelKernelEquivKer α n d)
/-- Rank-nullity lower bound $\dim_F \mathcal{K}_d^{(r)}(n) \ge d - rn$. -/
theorem finrank_hankelKernel_ge (α : Fin r → LaurentSeries F) (n d : ℕ) :
    d - r * n ≤ Module.finrank F ↥(hankelKernel α n d) := by
  rw [finrank_hankelKernel_eq_finrank_ker]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stackedHankel α n d))
  have hdom : Module.finrank F (Fin d → F) = d := by simp
  have hran : Module.finrank F ↥(LinearMap.range (Matrix.mulVecLin (stackedHankel α n d))) ≤
      r * n := (Submodule.finrank_le _).trans_eq (by simp)
  omega
/-- Combined criterion: $Q \in \mathcal{K}_d^{(r)}(n) \iff Q \in V_d \wedge m_r(Q) \ge n$. -/
theorem mem_hankelKernel_iff_degreeLT_and_commonCancelDepth {α : Fin r → LaurentSeries F}
    {n d : ℕ} {Q : Polynomial F} :
    Q ∈ hankelKernel α n d ↔
      Q ∈ Polynomial.degreeLT F d ∧ ((n : ℕ) : ℕ∞) ≤ commonCancelDepth α Q := by
  rw [mem_hankelKernel_iff]; refine and_congr_right fun hQ ↦ ?_
  rw [coe_le_commonCancelDepth_iff]; simp_rw [coe_le_cancelLen_iff]
  constructor
  · intro hmul i a ha1 han
    have hrow := congrFun hmul (i, ⟨a - 1, by omega⟩)
    simp only [Matrix.mulVec, dotProduct, stackedHankel_apply, Pi.zero_apply] at hrow
    rw [negCoeff_polyAtInf_mul hQ (α i) a]
    convert hrow using 2 with k; rw [mul_comm]; congr 3; omega
  · intro h; ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, stackedHankel_apply, Pi.zero_apply]
    have hj := h i (j.1 + 1) (by omega) (by omega)
    rw [negCoeff_polyAtInf_mul hQ (α i) (j.1 + 1)] at hj
    convert hj using 2 with k; rw [mul_comm]
/-- Kernel criterion on $V_d$: for $Q \in V_d$, $Q \in \mathcal{K}_d^{(r)}(n) \iff m_r(Q) \ge n$.
-/
theorem mem_hankelKernel_iff_commonCancelDepth {α : Fin r → LaurentSeries F} {n d : ℕ}
    {Q : Polynomial F} (hQ : Q ∈ Polynomial.degreeLT F d) :
    Q ∈ hankelKernel α n d ↔ ((n : ℕ) : ℕ∞) ≤ commonCancelDepth α Q := by
  rw [mem_hankelKernel_iff_degreeLT_and_commonCancelDepth, and_iff_right hQ]
/-- Nonzero kernel criterion: for $0 \neq Q \in F[t]$ with $d(Q) \le d$,
$Q \in \mathcal{K}_d^{(r)}(n) \iff m_r(Q) \ge n$. -/
theorem mem_hankelKernel_iff_commonCancelDepth_of_ne_zero {α : Fin r → LaurentSeries F}
    {n d : ℕ} {Q : Polynomial F} (hQ0 : Q ≠ 0) (hQ : denomLen Q ≤ d) :
    Q ∈ hankelKernel α n d ↔ ((n : ℕ) : ℕ∞) ≤ commonCancelDepth α Q :=
  mem_hankelKernel_iff_commonCancelDepth ((mem_degreeLT_iff_denomLen_le hQ0).mpr hQ)
/-- Antitonicity of stacked Hankel kernels in the cancellation depth $n$. -/
theorem hankelKernel_anti_depth (α : Fin r → LaurentSeries F) (n d : ℕ) :
    hankelKernel α (n + 1) d ≤ hankelKernel α n d := fun _ hQ ↦ by
  rw [mem_hankelKernel_iff_degreeLT_and_commonCancelDepth] at hQ ⊢
  exact ⟨hQ.1, le_trans (Nat.cast_le.mpr (Nat.le_succ n)) hQ.2⟩
/-- Monotonicity of stacked Hankel kernels in the denominator length $d$. -/
theorem hankelKernel_mono_len (α : Fin r → LaurentSeries F) (n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    hankelKernel α n d₁ ≤ hankelKernel α n d₂ := fun _ hQ ↦ by
  rw [mem_hankelKernel_iff_degreeLT_and_commonCancelDepth] at hQ ⊢
  exact ⟨Polynomial.mem_degreeLT.mpr
    (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hQ.1) (Nat.cast_le.mpr hd)), hQ.2⟩
private theorem mem_degreeLT_of_mem_succ_of_coeff_eq_zero {d : ℕ} {Q : Polynomial F}
    (hQ : Q ∈ Polynomial.degreeLT F (d + 1)) (hc : Q.coeff d = 0) :
    Q ∈ Polynomial.degreeLT F d := by
  by_cases hQ0 : Q = 0
  · subst hQ0; exact Submodule.zero_mem _
  · rw [mem_degreeLT_iff_denomLen_le hQ0, denomLen_apply] at hQ ⊢
    have hnd : Q.natDegree ≠ d := fun heq ↦ Polynomial.leadingCoeff_ne_zero.mpr hQ0
      (by rw [Polynomial.leadingCoeff, heq, hc])
    omega
/-- One-column nullity increment bound $\dim_F \mathcal{K}_{d+1}^{(r)}(n) \le
\dim_F \mathcal{K}_d^{(r)}(n) + 1$. -/
theorem finrank_hankelKernel_succ_le (α : Fin r → LaurentSeries F) (n d : ℕ) :
    Module.finrank F ↥(hankelKernel α n (d + 1)) ≤
      Module.finrank F ↥(hankelKernel α n d) + 1 := by
  let φ : ↥(hankelKernel α n (d + 1)) →ₗ[F] F :=
    (Polynomial.lcoeff F d).comp (hankelKernel α n (d + 1)).subtype
  let e : ↥(LinearMap.ker φ) ≃ₗ[F] ↥(hankelKernel α n d) :=
    { toFun := fun P ↦ ⟨P.1.1, by
        have hP := mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp P.1.2
        exact mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mpr
          ⟨mem_degreeLT_of_mem_succ_of_coeff_eq_zero hP.1 (LinearMap.mem_ker.mp P.2), hP.2⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun Q ↦ ⟨⟨Q.1, hankelKernel_mono_len α n (Nat.le_succ d) Q.2⟩,
        LinearMap.mem_ker.mpr (Polynomial.coeff_eq_zero_of_degree_lt
          (Polynomial.mem_degreeLT.mp (hankelKernel_le_degreeLT α n d Q.2)))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfin_ker := LinearEquiv.finrank_eq e
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hran := (Submodule.finrank_le (LinearMap.range φ)).trans_eq (Module.finrank_self F)
  omega

end CancellationAndHankel

section MinimalProfile

variable {F : Type*} [Field F] {r : ℕ}

/-- Pigeonhole nonvanishing of the stacked Hankel kernel at length $rn + 1$. -/
theorem hankelKernel_rn_add_one_ne_bot (α : Fin r → LaurentSeries F) (n : ℕ) :
    hankelKernel α n (r * n + 1) ≠ ⊥ := fun hbot ↦ by
  have hge := finrank_hankelKernel_ge α n (r * n + 1); rw [hbot, finrank_bot] at hge; omega
/-- Minimal common-denominator length profile $L_r(n) = \min \{d \ge 1 : \mathcal{K}_d^{(r)}(n)
\neq 0\}$. -/
noncomputable def minDenomLen (α : Fin r → LaurentSeries F) (n : ℕ) : ℕ :=
  Nat.find (⟨r * n + 1, by omega, hankelKernel_rn_add_one_ne_bot α n⟩ :
    ∃ d : ℕ, 1 ≤ d ∧ hankelKernel α n d ≠ ⊥)
/-- Definitional formula for `minDenomLen`. -/
theorem minDenomLen_def (α : Fin r → LaurentSeries F) (n : ℕ) :
    minDenomLen α n = Nat.find (⟨r * n + 1, by omega, hankelKernel_rn_add_one_ne_bot α n⟩ :
      ∃ d : ℕ, 1 ≤ d ∧ hankelKernel α n d ≠ ⊥) := by rfl
/-- The minimal denominator length is always at least $1$. -/
theorem one_le_minDenomLen (α : Fin r → LaurentSeries F) (n : ℕ) : 1 ≤ minDenomLen α n := by
  rw [minDenomLen_def]
  exact (Nat.find_spec (⟨r * n + 1, by omega, hankelKernel_rn_add_one_ne_bot α n⟩ :
    ∃ d : ℕ, 1 ≤ d ∧ hankelKernel α n d ≠ ⊥)).1
/-- Positivity of `minDenomLen`. -/
theorem minDenomLen_pos (α : Fin r → LaurentSeries F) (n : ℕ) : 0 < minDenomLen α n :=
  one_le_minDenomLen α n
/-- Linear dimension upper bound $L_r(n) \le rn + 1$. -/
theorem minDenomLen_le_rn_add_one (α : Fin r → LaurentSeries F) (n : ℕ) :
    minDenomLen α n ≤ r * n + 1 := by
  rw [minDenomLen_def]; exact Nat.find_min' _ ⟨by omega, hankelKernel_rn_add_one_ne_bot α n⟩
/-- Nonvanishing of the stacked Hankel kernel at the minimal length $L_r(n)$. -/
theorem hankelKernel_minDenomLen_ne_bot (α : Fin r → LaurentSeries F) (n : ℕ) :
    hankelKernel α n (minDenomLen α n) ≠ ⊥ := by
  rw [minDenomLen_def]
  exact (Nat.find_spec (⟨r * n + 1, by omega, hankelKernel_rn_add_one_ne_bot α n⟩ :
    ∃ d : ℕ, 1 ≤ d ∧ hankelKernel α n d ≠ ⊥)).2
/-- Every stacked Hankel kernel strictly below $L_r(n)$ is trivial. -/
theorem hankelKernel_eq_bot_of_lt_minDenomLen (α : Fin r → LaurentSeries F) {n d : ℕ}
    (hd : d < minDenomLen α n) : hankelKernel α n d = ⊥ := by
  cases d with
  | zero => exact hankelKernel_zero_right α n
  | succ m => rw [minDenomLen_def] at hd; by_contra hne; exact Nat.find_min _ hd ⟨by omega, hne⟩
/-- Feasibility threshold characterization: $L_r(n) \le d \iff \mathcal{K}_d^{(r)}(n) \neq 0$. -/
theorem minDenomLen_le_iff {α : Fin r → LaurentSeries F} {n d : ℕ} :
    minDenomLen α n ≤ d ↔ hankelKernel α n d ≠ ⊥ := by
  refine ⟨fun hle hbot ↦ hankelKernel_minDenomLen_ne_bot α n ?_, fun hne ↦ ?_⟩
  · rw [eq_bot_iff, ← hbot]; exact hankelKernel_mono_len α n hle
  · by_contra hlt; exact hne (hankelKernel_eq_bot_of_lt_minDenomLen α (not_le.mp hlt))
/-- At depth $n = 0$, the minimal denominator length is $1$. -/
@[simp, grind =] theorem minDenomLen_zero (α : Fin r → LaurentSeries F) : minDenomLen α 0 = 1 :=
  le_antisymm (by simpa using minDenomLen_le_rn_add_one α 0) (one_le_minDenomLen α 0)
/-- The minimal denominator profile $n \mapsto L_r(n)$ is nondecreasing. -/
theorem minDenomLen_mono (α : Fin r → LaurentSeries F) : Monotone (minDenomLen α) := by
  refine monotone_nat_of_le_succ fun n ↦ minDenomLen_le_iff.mpr fun hbot ↦ ?_
  apply hankelKernel_minDenomLen_ne_bot α (n + 1)
  rw [eq_bot_iff, ← hbot]; exact hankelKernel_anti_depth α n _
/-- Best common cancellation depth $M_D^{(r)} = \sup \{m_r(Q) : 0 \neq Q \in V_D\} \in
\mathbb{N}_\infty$. -/
noncomputable def bestDepth (α : Fin r → LaurentSeries F) (D : ℕ) : ℕ∞ :=
  ⨆ (Q : Polynomial F) (_ : Q ∈ Polynomial.degreeLT F D) (_ : Q ≠ 0), commonCancelDepth α Q
/-- Definitional formula for `bestDepth`. -/
theorem bestDepth_def (α : Fin r → LaurentSeries F) (D : ℕ) :
    bestDepth α D =
      ⨆ (Q : Polynomial F) (_ : Q ∈ Polynomial.degreeLT F D) (_ : Q ≠ 0),
        commonCancelDepth α Q := by rfl
/-- At length $D = 0$, the supremum over the empty set of nonzero polynomials in $V_0$ is $0$. -/
@[simp, grind =] theorem bestDepth_zero (α : Fin r → LaurentSeries F) : bestDepth α 0 = 0 := by
  refine nonpos_iff_eq_zero.mp ?_; rw [bestDepth_def]
  refine iSup_le fun Q ↦ iSup_le fun hQ ↦ iSup_le fun hQ0 ↦ ?_
  exact absurd ((mem_degreeLT_iff_denomLen_le hQ0).mp hQ) (by have := one_le_denomLen Q; omega)
/-- Generalized inverse duality: for $D \ge 1$, $n \le M_D^{(r)} \iff L_r(n) \le D$. -/
theorem coe_le_bestDepth_iff {α : Fin r → LaurentSeries F} {n D : ℕ} (hD : 1 ≤ D) :
    ((n : ℕ) : ℕ∞) ≤ bestDepth α D ↔ minDenomLen α n ≤ D := by
  rw [minDenomLen_le_iff]; constructor
  · intro hle
    cases n with
    | zero =>
      rw [hankelKernel_zero_left]; intro hbot
      have h1 : (1 : Polynomial F) ∈ Polynomial.degreeLT F D := by
        rw [mem_degreeLT_iff_denomLen_le one_ne_zero, denomLen_apply, Polynomial.natDegree_one]
        exact hD
      rw [hbot, Submodule.mem_bot] at h1; exact one_ne_zero h1
    | succ m =>
      by_contra hbot
      have hub : bestDepth α D ≤ ((m : ℕ) : ℕ∞) := by
        rw [bestDepth_def]
        refine iSup_le fun Q ↦ iSup_le fun hQ ↦ iSup_le fun hQ0 ↦ ?_
        by_contra hnotle
        have hge : ((m + 1 : ℕ) : ℕ∞) ≤ commonCancelDepth α Q := by
          cases hcc : commonCancelDepth α Q with
          | top => exact le_top
          | coe k => rw [hcc, Nat.cast_le] at hnotle; exact Nat.cast_le.mpr (by omega)
        have hmem := (mem_hankelKernel_iff_commonCancelDepth hQ).mpr hge
        rw [hbot, Submodule.mem_bot] at hmem; exact hQ0 hmem
      exact absurd (Nat.cast_le.mp (hle.trans hub)) (by omega)
  · intro hne
    obtain ⟨Q, hQmem, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [mem_hankelKernel_iff_degreeLT_and_commonCancelDepth] at hQmem; rw [bestDepth_def]
    exact hQmem.2.trans (le_iSup₂_of_le Q hQmem.1 (le_iSup_of_le hQ0 le_rfl))
/-- Monotonicity of $D \mapsto M_D^{(r)}$. -/
theorem bestDepth_mono (α : Fin r → LaurentSeries F) : Monotone (bestDepth α) := by
  intro D₁ D₂ hle; rw [bestDepth_def, bestDepth_def]
  refine iSup_le fun Q ↦ iSup_le fun hQ ↦ iSup_le fun hQ0 ↦ ?_
  have hQ₂ : Q ∈ Polynomial.degreeLT F D₂ := Polynomial.mem_degreeLT.mpr
    (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hQ) (Nat.cast_le.mpr hle))
  exact le_iSup₂_of_le Q hQ₂ (le_iSup_of_le hQ0 le_rfl)
/-- Deterministic pigeonhole lower bound $M_D^{(r)} \ge \lfloor (D - 1) / r \rfloor$ for
$r \ge 1$ and $D \ge 1$. -/
theorem bestDepth_ge_div {D : ℕ} (α : Fin r → LaurentSeries F) (hr : 1 ≤ r) (hD : 1 ≤ D) :
    (((D - 1) / r : ℕ) : ℕ∞) ≤ bestDepth α D := by
  rw [coe_le_bestDepth_iff hD]
  have hle := minDenomLen_le_rn_add_one α ((D - 1) / r)
  have hmod : (D - 1) % r < r := Nat.mod_lt (D - 1) hr
  have hdiv := Nat.div_add_mod (D - 1) r
  omega
/-- Whenever $M_D^{(r)} < \infty$ and $D \ge 1$, $M_D^{(r)} = \max \{n : L_r(n) \le D\}$. -/
theorem toNat_bestDepth_eq_sSup (α : Fin r → LaurentSeries F) {D : ℕ} (hD : 1 ≤ D)
    (hfin : bestDepth α D ≠ ⊤) :
    (bestDepth α D).toNat = sSup {n : ℕ | minDenomLen α n ≤ D} := by
  set m := (bestDepth α D).toNat
  have hcoe : (m : ℕ∞) = bestDepth α D := ENat.natCast_toNat hfin
  have hset : {n : ℕ | minDenomLen α n ≤ D} = Set.Iic m := by
    ext n; change minDenomLen α n ≤ D ↔ n ≤ m
    rw [← coe_le_bestDepth_iff (α := α) hD, ← hcoe, Nat.cast_le]
  rw [hset, csSup_Iic]
/-- Jump characterization: for $D \ge 2$, $D \in \mathrm{range}(L_r) \iff
M_{D-1}^{(r)} < M_D^{(r)}$. -/
theorem exists_minDenomLen_eq_iff_bestDepth_lt (α : Fin r → LaurentSeries F) {D : ℕ}
    (hD : 2 ≤ D) : (∃ n : ℕ, minDenomLen α n = D) ↔ bestDepth α (D - 1) < bestDepth α D := by
  have hD1 : 1 ≤ D := by omega
  have hDm1 : 1 ≤ D - 1 := by omega
  constructor
  · rintro ⟨n, rfl⟩
    have hle := (coe_le_bestDepth_iff (α := α) (n := n) hD1).mpr le_rfl
    have hnotle : ¬ (((n : ℕ) : ℕ∞) ≤ bestDepth α (minDenomLen α n - 1)) := by
      rw [coe_le_bestDepth_iff hDm1]; omega
    exact lt_of_lt_of_le (not_le.mp hnotle) hle
  · intro hlt
    let m : ℕ := (bestDepth α (D - 1)).toNat
    have hm_eq : ((m : ℕ) : ℕ∞) = bestDepth α (D - 1) := ENat.natCast_toNat (ne_top_of_lt hlt)
    have hm1_le : ((m + 1 : ℕ) : ℕ∞) ≤ bestDepth α D := by
      rw [← hm_eq] at hlt
      cases hbd : bestDepth α D with
      | top => exact le_top
      | coe k => rw [hbd, Nat.cast_lt] at hlt; exact Nat.cast_le.mpr (by omega)
    have hle_D : minDenomLen α (m + 1) ≤ D := (coe_le_bestDepth_iff hD1).mp hm1_le
    have hnot_le_Dm1 : ¬ (minDenomLen α (m + 1) ≤ D - 1) := by
      rw [← coe_le_bestDepth_iff hDm1, ← hm_eq, Nat.cast_le]; omega
    exact ⟨m + 1, by omega⟩
/-- The minimal stacked Hankel kernel $\mathcal{K}_{L_r(n)}^{(r)}(n)$ is one-dimensional over `F`.
-/
theorem finrank_hankelKernel_minDenomLen (α : Fin r → LaurentSeries F) (n : ℕ) :
    Module.finrank F ↥(hankelKernel α n (minDenomLen α n)) = 1 := by
  have hpos := one_le_minDenomLen α n
  have hbot := hankelKernel_eq_bot_of_lt_minDenomLen α (n := n) (d := minDenomLen α n - 1)
    (by omega)
  have hstep := finrank_hankelKernel_succ_le α n (minDenomLen α n - 1)
  rw [Nat.sub_add_cancel hpos, hbot, finrank_bot, zero_add] at hstep
  have hge := Submodule.one_le_finrank_iff.mpr (hankelKernel_minDenomLen_ne_bot α n)
  omega
private theorem coeff_pred_ne_zero_of_mem_hankelKernel_minDenomLen (α : Fin r → LaurentSeries F)
    {n : ℕ} {P : Polynomial F} (hP : P ∈ hankelKernel α n (minDenomLen α n)) (hP0 : P ≠ 0) :
    P.coeff (minDenomLen α n - 1) ≠ 0 := fun hc ↦ by
  have hpos := one_le_minDenomLen α n
  rw [mem_hankelKernel_iff_degreeLT_and_commonCancelDepth] at hP
  have hdeg : P ∈ Polynomial.degreeLT F (minDenomLen α n - 1 + 1) := by
    rw [Nat.sub_add_cancel hpos]; exact hP.1
  have hmem' := (mem_hankelKernel_iff_commonCancelDepth
    (mem_degreeLT_of_mem_succ_of_coeff_eq_zero hdeg hc)).mpr hP.2
  rw [hankelKernel_eq_bot_of_lt_minDenomLen α (by omega), Submodule.mem_bot] at hmem'
  exact hP0 hmem'
private theorem natDegree_eq_of_mem_hankelKernel_minDenomLen (α : Fin r → LaurentSeries F)
    {n : ℕ} {P : Polynomial F} (hP : P ∈ hankelKernel α n (minDenomLen α n)) (hP0 : P ≠ 0) :
    P.natDegree = minDenomLen α n - 1 := by
  have hge := Polynomial.le_natDegree_of_ne_zero
    (coeff_pred_ne_zero_of_mem_hankelKernel_minDenomLen α hP hP0)
  have hle := (mem_degreeLT_iff_denomLen_le hP0).mp (hankelKernel_le_degreeLT α n _ hP)
  rw [denomLen_apply] at hle; omega
/-- Existence and uniqueness of a monic polynomial in $\mathcal{K}_{L_r(n)}^{(r)}(n)$. -/
theorem existsUnique_monic_mem_hankelKernel_minDenomLen (α : Fin r → LaurentSeries F) (n : ℕ) :
    ∃! Q : Polynomial F, Q.Monic ∧ Q ∈ hankelKernel α n (minDenomLen α n) := by
  obtain ⟨P, hPmem, hP0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hankelKernel_minDenomLen_ne_bot α n)
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hRmon : (P.leadingCoeff⁻¹ • P).Monic := by
    rw [Polynomial.Monic.def, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc]
  refine ⟨P.leadingCoeff⁻¹ • P, ⟨hRmon, Submodule.smul_mem _ _ hPmem⟩, ?_⟩
  rintro Q ⟨hQmon, hQmem⟩
  set R := P.leadingCoeff⁻¹ • P
  have hRmem : R ∈ hankelKernel α n (minDenomLen α n) := Submodule.smul_mem _ _ hPmem
  have hQdeg := natDegree_eq_of_mem_hankelKernel_minDenomLen α hQmem hQmon.ne_zero
  have hRdeg := natDegree_eq_of_mem_hankelKernel_minDenomLen α hRmem hRmon.ne_zero
  by_contra hne
  apply coeff_pred_ne_zero_of_mem_hankelKernel_minDenomLen α
    (Submodule.sub_mem _ hQmem hRmem) (sub_ne_zero.mpr hne)
  rw [Polynomial.coeff_sub, ← hQdeg, hQmon.coeff_natDegree, hQdeg, ← hRdeg,
    hRmon.coeff_natDegree, sub_self]
/-- The unique monic minimal common denominator $Q_n \in \mathcal{K}_{L_r(n)}^{(r)}(n)$. -/
noncomputable def minDenomPoly (α : Fin r → LaurentSeries F) (n : ℕ) : Polynomial F :=
  (existsUnique_monic_mem_hankelKernel_minDenomLen α n).choose
/-- Definitional formula for `minDenomPoly`. -/
theorem minDenomPoly_def (α : Fin r → LaurentSeries F) (n : ℕ) :
    minDenomPoly α n = (existsUnique_monic_mem_hankelKernel_minDenomLen α n).choose := by rfl
/-- The minimal denominator polynomial $Q_n$ is monic. -/
theorem minDenomPoly_monic (α : Fin r → LaurentSeries F) (n : ℕ) : (minDenomPoly α n).Monic := by
  exact (existsUnique_monic_mem_hankelKernel_minDenomLen α n).choose_spec.1.1
/-- The minimal denominator polynomial $Q_n$ belongs to $\mathcal{K}_{L_r(n)}^{(r)}(n)$. -/
theorem minDenomPoly_mem_hankelKernel (α : Fin r → LaurentSeries F) (n : ℕ) :
    minDenomPoly α n ∈ hankelKernel α n (minDenomLen α n) := by
  exact (existsUnique_monic_mem_hankelKernel_minDenomLen α n).choose_spec.1.2
/-- The minimal denominator polynomial $Q_n$ lies in $V_{L_r(n)}$. -/
theorem minDenomPoly_mem_degreeLT (α : Fin r → LaurentSeries F) (n : ℕ) :
    minDenomPoly α n ∈ Polynomial.degreeLT F (minDenomLen α n) :=
  hankelKernel_le_degreeLT α n _ (minDenomPoly_mem_hankelKernel α n)
/-- The minimal denominator polynomial $Q_n$ is nonzero. -/
theorem minDenomPoly_ne_zero (α : Fin r → LaurentSeries F) (n : ℕ) : minDenomPoly α n ≠ 0 :=
  (minDenomPoly_monic α n).ne_zero
/-- The minimal denominator polynomial $Q_n$ achieves common cancellation depth at least $n$. -/
theorem coe_le_commonCancelDepth_minDenomPoly (α : Fin r → LaurentSeries F) (n : ℕ) :
    ((n : ℕ) : ℕ∞) ≤ commonCancelDepth α (minDenomPoly α n) :=
  (mem_hankelKernel_iff_commonCancelDepth (minDenomPoly_mem_degreeLT α n)).mp
    (minDenomPoly_mem_hankelKernel α n)
/-- Exact degree $\deg Q_n = L_r(n) - 1$. -/
theorem natDegree_minDenomPoly (α : Fin r → LaurentSeries F) (n : ℕ) :
    (minDenomPoly α n).natDegree = minDenomLen α n - 1 :=
  natDegree_eq_of_mem_hankelKernel_minDenomLen α (minDenomPoly_mem_hankelKernel α n)
    (minDenomPoly_ne_zero α n)
/-- Denominator coefficient length $d(Q_n) = L_r(n)$. -/
theorem denomLen_minDenomPoly (α : Fin r → LaurentSeries F) (n : ℕ) :
    denomLen (minDenomPoly α n) = minDenomLen α n := by
  have := one_le_minDenomLen α n; rw [denomLen_apply, natDegree_minDenomPoly]; omega
/-- Leading-coefficient identity $[t^{L_r(n) - 1}] Q_n = 1$. -/
theorem coeff_minDenomPoly_pred (α : Fin r → LaurentSeries F) (n : ℕ) :
    (minDenomPoly α n).coeff (minDenomLen α n - 1) = 1 := by
  rw [← natDegree_minDenomPoly α n]; exact (minDenomPoly_monic α n).coeff_natDegree
/-- Uniqueness characterization of `minDenomPoly`. -/
theorem minDenomPoly_unique (α : Fin r → LaurentSeries F) (n : ℕ) {Q : Polynomial F}
    (hmon : Q.Monic) (hmem : Q ∈ hankelKernel α n (minDenomLen α n)) : Q = minDenomPoly α n := by
  exact (existsUnique_monic_mem_hankelKernel_minDenomLen α n).choose_spec.2 Q ⟨hmon, hmem⟩
/-- The minimal kernel $\mathcal{K}_{L_r(n)}^{(r)}(n)$ is spanned over `F` by $Q_n$. -/
theorem hankelKernel_minDenomLen_eq_span (α : Fin r → LaurentSeries F) (n : ℕ) :
    hankelKernel α n (minDenomLen α n) = Submodule.span F {minDenomPoly α n} := by
  refine le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (minDenomPoly_mem_hankelKernel α n))
  intro P hP; rw [Submodule.mem_span_singleton]; refine ⟨P.coeff (minDenomLen α n - 1), ?_⟩
  by_contra hne
  apply coeff_pred_ne_zero_of_mem_hankelKernel_minDenomLen α
    (Submodule.sub_mem _ hP (Submodule.smul_mem _ _ (minDenomPoly_mem_hankelKernel α n)))
    (sub_ne_zero.mpr (Ne.symm hne))
  rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, coeff_minDenomPoly_pred,
    smul_eq_mul, mul_one, sub_self]
/-- At depth $n = 0$, the unique monic minimal denominator is $Q_0 = 1$. -/
@[simp, grind =] theorem minDenomPoly_zero (α : Fin r → LaurentSeries F) :
    minDenomPoly α 0 = 1 := by
  symm; refine minDenomPoly_unique α 0 Polynomial.monic_one ?_
  rw [minDenomLen_zero, hankelKernel_zero_left, mem_degreeLT_iff_denomLen_le one_ne_zero,
    denomLen_apply, Polynomial.natDegree_one]
/-- The $j$-th attained minimal denominator length $d_j^{(r)}$ (for $j \ge 1$) via `Nat.nth`. -/
noncomputable def attainedLen (α : Fin r → LaurentSeries F) (j : ℕ) : ℕ :=
  Nat.nth (· ∈ Set.range (minDenomLen α)) (j - 1)
/-- Definitional formula for `attainedLen`. -/
theorem attainedLen_def (α : Fin r → LaurentSeries F) (j : ℕ) :
    attainedLen α j = Nat.nth (· ∈ Set.range (minDenomLen α)) (j - 1) := by rfl
/-- Counting function $\mathcal{A}_r(D)$ of distinct minimal denominator lengths in $[1, D]$. -/
noncomputable def attainedCount (α : Fin r → LaurentSeries F) (D : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 D).filter (· ∈ Set.range (minDenomLen α))).card
/-- Definitional formula for `attainedCount`. -/
theorem attainedCount_def (α : Fin r → LaurentSeries F) (D : ℕ) :
    attainedCount α D =
      (by classical exact ((Finset.Icc 1 D).filter (· ∈ Set.range (minDenomLen α))).card) := by rfl
private theorem zero_notMem_range_minDenomLen (α : Fin r → LaurentSeries F) :
    0 ∉ Set.range (minDenomLen α) := by
  rintro ⟨n, hn⟩; exact absurd hn (by have := one_le_minDenomLen α n; omega)
private theorem one_mem_range_minDenomLen (α : Fin r → LaurentSeries F) :
    1 ∈ Set.range (minDenomLen α) := ⟨0, minDenomLen_zero α⟩
/-- The first attained minimal denominator length is always $d_1^{(r)} = 1$. -/
@[simp, grind =] theorem attainedLen_one (α : Fin r → LaurentSeries F) : attainedLen α 1 = 1 := by
  rw [attainedLen_def, Nat.sub_self, Nat.nth_zero]
  refine le_antisymm (csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ (one_mem_range_minDenomLen α)) ?_
  refine le_csInf ⟨1, one_mem_range_minDenomLen α⟩ ?_
  rintro d ⟨n, rfl⟩; exact one_le_minDenomLen α n
/-- Under infinitely many attained lengths, $j \mapsto d_j^{(r)}$ is strictly increasing on
$[1, \infty)$. -/
theorem strictMonoOn_attainedLen {α : Fin r → LaurentSeries F}
    (hinf : (Set.range (minDenomLen α)).Infinite) : StrictMonoOn (attainedLen α) (Set.Ici 1) := by
  have hinf' : (Set.ofPred (· ∈ Set.range (minDenomLen α))).Infinite := hinf
  intro j₁ hj₁ j₂ hj₂ hlt; rw [Set.mem_Ici] at hj₁ hj₂; rw [attainedLen_def, attainedLen_def]
  exact Nat.nth_strictMono hinf' (by omega)
/-- Under infinitely many attained lengths, each $d_j^{(r)}$ ($j \ge 1$) lies in
$\mathrm{range}(L_r)$. -/
theorem attainedLen_mem_range {α : Fin r → LaurentSeries F}
    (hinf : (Set.range (minDenomLen α)).Infinite) {j : ℕ} (hj : 1 ≤ j) :
    attainedLen α j ∈ Set.range (minDenomLen α) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hinf' : (Set.ofPred (· ∈ Set.range (minDenomLen α))).Infinite := hinf
  rw [attainedLen_def, Nat.add_sub_cancel]; exact Nat.nth_mem_of_infinite hinf' k
private theorem attainedCount_eq_natCount (α : Fin r → LaurentSeries F) (D : ℕ) :
    attainedCount α D =
      (by classical exact Nat.count (· ∈ Set.range (minDenomLen α)) (D + 1)) := by
  classical
  rw [attainedCount_def, Nat.count_eq_card_filter_range]; congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hdD⟩, hmem⟩ ↦ ⟨by omega, hmem⟩, fun ⟨hd, hmem⟩ ↦ ?_⟩
  have hd0 : d ≠ 0 := fun h0 ↦ zero_notMem_range_minDenomLen α (h0 ▸ hmem)
  exact ⟨⟨by omega, by omega⟩, hmem⟩
/-- Under infinitely many attained lengths, $\mathcal{A}_r(d_j^{(r)}) = j$ for every $j \ge 1$. -/
theorem attainedCount_attainedLen {α : Fin r → LaurentSeries F}
    (hinf : (Set.range (minDenomLen α)).Infinite) {j : ℕ} (hj : 1 ≤ j) :
    attainedCount α (attainedLen α j) = j := by
  classical
  have hinf' : (Set.ofPred (· ∈ Set.range (minDenomLen α))).Infinite := hinf
  rw [attainedCount_eq_natCount, attainedLen_def, Nat.count_nth_succ_of_infinite hinf']; omega
/-- Under infinitely many attained lengths, $\mathcal{A}_r(D) = \#\{1 \le j \le D : d_j^{(r)} \le
D\}$. -/
theorem attainedCount_eq_card_attainedLen_le {α : Fin r → LaurentSeries F}
    (hinf : (Set.range (minDenomLen α)).Infinite) (D : ℕ) :
    attainedCount α D = ((Finset.Icc 1 D).filter (fun j ↦ attainedLen α j ≤ D)).card := by
  classical
  have hinf' : (Set.ofPred (· ∈ Set.range (minDenomLen α))).Infinite := hinf
  rw [attainedCount_eq_natCount]
  set c := Nat.count (· ∈ Set.range (minDenomLen α)) (D + 1)
  have hstep : ∀ k : ℕ, k + 1 ≤ Nat.nth (· ∈ Set.range (minDenomLen α)) k := by
    intro k; induction k with
    | zero => have h1 := attainedLen_one α; rw [attainedLen_def, Nat.sub_self] at h1; omega
    | succ k ih => have hk := Nat.nth_strictMono hinf' (Nat.lt_add_one k); omega
  have hfilter : (Finset.Icc 1 D).filter (fun j ↦ attainedLen α j ≤ D) = Finset.Icc 1 c := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, _⟩, hle⟩
      have hlt : Nat.nth (· ∈ Set.range (minDenomLen α)) (j - 1) < D + 1 := by
        rw [← attainedLen_def]; omega
      have hc : j - 1 < c := (Nat.lt_nth_iff_count_lt hinf').mpr hlt; exact ⟨hj1, by omega⟩
    · rintro ⟨hj1, hjc⟩
      have hnth : attainedLen α j < D + 1 := by
        rw [attainedLen_def]; exact (Nat.lt_nth_iff_count_lt hinf').mp (by omega)
      have hj_le : j ≤ attainedLen α j := by
        rw [attainedLen_def]; simpa [Nat.sub_add_cancel hj1] using hstep (j - 1)
      exact ⟨⟨hj1, by omega⟩, by omega⟩
  rw [hfilter, Nat.card_Icc]; omega

end MinimalProfile

section RenewalAndJumpClock

variable {F : Type*} [Field F] {r : ℕ}

/-- Stopping horizon $T_n = n + L_r(n) - 1$ at cancellation depth $n$. -/
noncomputable def stopHorizon (α : Fin r → LaurentSeries F) (n : ℕ) : ℕ := n + minDenomLen α n - 1
/-- Unapplied definitional formula for `stopHorizon`. -/
theorem stopHorizon_def (α : Fin r → LaurentSeries F) :
    stopHorizon α = fun n ↦ n + minDenomLen α n - 1 := by rfl
/-- Explicit formula for `stopHorizon α n`. -/
theorem stopHorizon_eq (α : Fin r → LaurentSeries F) (n : ℕ) :
    stopHorizon α n = n + minDenomLen α n - 1 := by rfl
/-- At depth $n = 0$, the stopping horizon is $T_0 = 0$. -/
@[simp, grind =] theorem stopHorizon_zero (α : Fin r → LaurentSeries F) :
    stopHorizon α 0 = 0 := by simp [stopHorizon_eq]
/-- Identity $T_n + 1 = n + L_r(n)$. -/
theorem stopHorizon_add_one_eq (α : Fin r → LaurentSeries F) (n : ℕ) :
    stopHorizon α n + 1 = n + minDenomLen α n := by
  have := one_le_minDenomLen α n; rw [stopHorizon_eq]; omega
/-- Lower bound $n \le T_n$. -/
theorem le_stopHorizon (α : Fin r → LaurentSeries F) (n : ℕ) : n ≤ stopHorizon α n := by
  have := one_le_minDenomLen α n; rw [stopHorizon_eq]; omega
/-- Strict separation of stopping horizons: for $k < n$, $T_k + 1 \le T_n$. -/
theorem stopHorizon_add_one_le_of_lt (α : Fin r → LaurentSeries F) {k n : ℕ} (hkn : k < n) :
    stopHorizon α k + 1 ≤ stopHorizon α n := by
  have := minDenomLen_mono α hkn.le; have := one_le_minDenomLen α n
  rw [stopHorizon_add_one_eq, stopHorizon_eq]; omega
/-- Strict monotonicity of $n \mapsto T_n$. -/
theorem strictMono_stopHorizon (α : Fin r → LaurentSeries F) : StrictMono (stopHorizon α) :=
  fun _ _ hkn ↦ Nat.lt_of_succ_le (stopHorizon_add_one_le_of_lt α hkn)
/-- Next-step residual vector $\rho_n^{(r)} \in F^r$ with entry $[t^{-(n+1)}](Q_n \alpha_i)$. -/
noncomputable def residualVec (α : Fin r → LaurentSeries F) (n : ℕ) : Fin r → F :=
  fun i ↦ (LaurentSeries.polyAtInf (minDenomPoly α n) * α i).coeff ((n : ℤ) + 1)
/-- Definitional formula for `residualVec`. -/
theorem residualVec_def (α : Fin r → LaurentSeries F) (n : ℕ) :
    residualVec α n =
      fun i ↦ (LaurentSeries.polyAtInf (minDenomPoly α n) * α i).coeff ((n : ℤ) + 1) := by rfl
/-- Coordinatewise evaluation of `residualVec`. -/
theorem residualVec_apply (α : Fin r → LaurentSeries F) (n : ℕ) (i : Fin r) :
    residualVec α n i =
      (LaurentSeries.polyAtInf (minDenomPoly α n) * α i).coeff ((n : ℤ) + 1) := by rfl
/-- Monic fresh-entry decomposition of $\rho_n^{(r)}$ on $\{L_r(n) = d\}$. -/
theorem residualVec_apply_eq_add_sum (α : Fin r → LaurentSeries F) (n : ℕ) {d : ℕ}
    (hd : minDenomLen α n = d) (i : Fin r) :
    residualVec α n i = (α i).coeff (((n + d : ℕ) : ℤ)) +
      ∑ k ∈ Finset.range (d - 1),
        (minDenomPoly α n).coeff k * (α i).coeff (((n + 1 + k : ℕ) : ℤ)) := by
  subst hd; have hpos := one_le_minDenomLen α n
  rw [residualVec_apply, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega,
    negCoeff_polyAtInf_mul (minDenomPoly_mem_degreeLT α n) (α i) (n + 1),
    Fin.sum_univ_eq_sum_range (fun k ↦
      (minDenomPoly α n).coeff k * (α i).coeff (((n + 1 + k : ℕ) : ℤ)))]
  conv_lhs =>
    rw [show minDenomLen α n = minDenomLen α n - 1 + 1 by omega, Finset.sum_range_succ]
  rw [coeff_minDenomPoly_pred, one_mul, add_comm]; congr 2; omega
/-- Jump indicator $J_n^{(r)} = \mathbf{1}_{\{L_r(n+1) > L_r(n)\}} \in \{0, 1\}$. -/
noncomputable def jumpInd (α : Fin r → LaurentSeries F) (n : ℕ) : ℕ :=
  if minDenomLen α n < minDenomLen α (n + 1) then 1 else 0
/-- Definitional formula for `jumpInd`. -/
theorem jumpInd_def (α : Fin r → LaurentSeries F) (n : ℕ) :
    jumpInd α n = if minDenomLen α n < minDenomLen α (n + 1) then 1 else 0 := by rfl
private theorem minDenomPoly_mem_hankelKernel_succ_iff (α : Fin r → LaurentSeries F) (n : ℕ) :
    minDenomPoly α n ∈ hankelKernel α (n + 1) (minDenomLen α n) ↔ residualVec α n = 0 := by
  rw [mem_hankelKernel_iff_commonCancelDepth (minDenomPoly_mem_degreeLT α n),
    coe_le_commonCancelDepth_iff, funext_iff]
  have hprev := coe_le_commonCancelDepth_iff.mp (coe_le_commonCancelDepth_minDenomPoly α n)
  refine forall_congr' fun i ↦ ?_; rw [coe_le_cancelLen_iff, Pi.zero_apply, residualVec_apply]
  constructor
  · intro h; simpa [Nat.cast_add, Nat.cast_one] using h (n + 1) (by omega) le_rfl
  · intro h0 a ha1 han1
    by_cases han : a ≤ n
    · exact coe_le_cancelLen_iff.mp (hprev i) a ha1 han
    · obtain rfl : a = n + 1 := by omega
      simpa [Nat.cast_add, Nat.cast_one] using h0
/-- Deterministic kernel persistence/annihilation dichotomy at depth $n + 1$. -/
theorem hankelKernel_succ_minDenomLen [DecidableEq F] (α : Fin r → LaurentSeries F) (n : ℕ) :
    hankelKernel α (n + 1) (minDenomLen α n) =
      if residualVec α n = 0 then Submodule.span F {minDenomPoly α n} else ⊥ := by
  split_ifs with hres
  · refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((minDenomPoly_mem_hankelKernel_succ_iff α n).mpr hres))
    rw [← hankelKernel_minDenomLen_eq_span α n]; exact hankelKernel_anti_depth α n _
  · rw [eq_bot_iff]; intro P hP
    have hP_prev := hankelKernel_anti_depth α n _ hP
    rw [hankelKernel_minDenomLen_eq_span, Submodule.mem_span_singleton] at hP_prev
    rcases hP_prev with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hres; rw [← minDenomPoly_mem_hankelKernel_succ_iff α n]
      simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hP
/-- The minimal denominator length jumps at step $n$ if and only if $\rho_n^{(r)} \neq 0$. -/
theorem minDenomLen_lt_succ_iff {α : Fin r → LaurentSeries F} {n : ℕ} :
    minDenomLen α n < minDenomLen α (n + 1) ↔ residualVec α n ≠ 0 := by
  classical
  have hle := minDenomLen_mono α (Nat.le_add_right n 1)
  rw [lt_iff_le_and_ne, and_iff_right hle]
  have heq_iff : minDenomLen α n = minDenomLen α (n + 1) ↔
      minDenomLen α (n + 1) ≤ minDenomLen α n := ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hle h⟩
  rw [not_iff_comm, heq_iff, minDenomLen_le_iff, hankelKernel_succ_minDenomLen]
  split_ifs with hres <;> simp [hres, minDenomPoly_ne_zero]
/-- The minimal denominator length is constant at step $n$ iff $\rho_n^{(r)} = 0$. -/
theorem minDenomLen_succ_eq_iff {α : Fin r → LaurentSeries F} {n : ℕ} :
    minDenomLen α (n + 1) = minDenomLen α n ↔ residualVec α n = 0 := by
  have hle := minDenomLen_mono α (Nat.le_add_right n 1)
  have heq : minDenomLen α (n + 1) = minDenomLen α n ↔
      ¬ (minDenomLen α n < minDenomLen α (n + 1)) := by omega
  rw [heq, minDenomLen_lt_succ_iff, not_not]
/-- When $\rho_n^{(r)} = 0$, the unique monic minimal denominator persists: $Q_{n+1} = Q_n$. -/
theorem minDenomPoly_succ_of_residualVec_eq_zero {α : Fin r → LaurentSeries F} {n : ℕ}
    (h : residualVec α n = 0) : minDenomPoly α (n + 1) = minDenomPoly α n := by
  symm; refine minDenomPoly_unique α (n + 1) (minDenomPoly_monic α n) ?_
  rw [minDenomLen_succ_eq_iff.mpr h]; exact (minDenomPoly_mem_hankelKernel_succ_iff α n).mpr h
/-- Jump-indicator identity $J_n^{(r)} = \mathbf{1}_{\{\rho_n^{(r)} \neq 0\}}$. -/
theorem jumpInd_eq_ite_residualVec_ne_zero [DecidableEq F] (α : Fin r → LaurentSeries F) (n : ℕ) :
    jumpInd α n = if residualVec α n ≠ 0 then 1 else 0 := by
  rw [jumpInd_def]; simp only [minDenomLen_lt_succ_iff]
/-- Characterization of $J_n^{(r)} = 1$. -/
theorem jumpInd_eq_one_iff {α : Fin r → LaurentSeries F} {n : ℕ} :
    jumpInd α n = 1 ↔ residualVec α n ≠ 0 := by
  classical rw [jumpInd_eq_ite_residualVec_ne_zero]; split_ifs with h <;> simp [h]
/-- Characterization of $J_n^{(r)} = 0$. -/
theorem jumpInd_eq_zero_iff {α : Fin r → LaurentSeries F} {n : ℕ} :
    jumpInd α n = 0 ↔ residualVec α n = 0 := by
  classical
  rw [jumpInd_eq_ite_residualVec_ne_zero]; split_ifs with h
  · simp [h]
  · push Not at h; simp [h]
/-- Every jump indicator lies in $\{0, 1\}$. -/
theorem jumpInd_le_one (α : Fin r → LaurentSeries F) (n : ℕ) : jumpInd α n ≤ 1 := by
  rw [jumpInd_def]; split_ifs <;> omega
/-- Depth-indexed distinct-length count $C_N^{(r)} = 1 + \sum_{n=0}^{N-1} J_n^{(r)}$. -/
noncomputable def profileCount (α : Fin r → LaurentSeries F) (N : ℕ) : ℕ :=
  1 + ∑ n ∈ Finset.range N, jumpInd α n
/-- Definitional formula for `profileCount`. -/
theorem profileCount_def (α : Fin r → LaurentSeries F) (N : ℕ) :
    profileCount α N = 1 + ∑ n ∈ Finset.range N, jumpInd α n := by rfl
/-- Initial value $C_0^{(r)} = 1$. -/
@[simp, grind =] theorem profileCount_zero (α : Fin r → LaurentSeries F) :
    profileCount α 0 = 1 := by simp [profileCount_def]
/-- One-step recursion $C_{N+1}^{(r)} = C_N^{(r)} + J_N^{(r)}$. -/
theorem profileCount_succ (α : Fin r → LaurentSeries F) (N : ℕ) :
    profileCount α (N + 1) = profileCount α N + jumpInd α N := by
  rw [profileCount_def, profileCount_def, Finset.sum_range_succ, add_assoc]
/-- $C_N^{(r)}$ equals the cardinality of $\{L_r(0), L_r(1), \dots, L_r(N)\}$. -/
theorem profileCount_eq_card_image (α : Fin r → LaurentSeries F) (N : ℕ) :
    profileCount α N = ((Finset.range (N + 1)).image (minDenomLen α)).card := by
  induction N with
  | zero => simp [profileCount_zero]
  | succ N ih =>
    rw [profileCount_succ, ih, jumpInd_def]
    conv_rhs => rw [Finset.range_add_one, Finset.image_insert]
    split_ifs with hlt
    · symm; apply Finset.card_insert_of_notMem
      intro hmem; rw [Finset.mem_image] at hmem; rcases hmem with ⟨k, hk, heq⟩
      have hmono := minDenomLen_mono α (Nat.le_of_lt_succ (Finset.mem_range.mp hk)); omega
    · have heq : minDenomLen α (N + 1) = minDenomLen α N :=
        le_antisymm (not_lt.mp hlt) (minDenomLen_mono α (Nat.le_add_right N 1))
      rw [heq, Finset.insert_eq_of_mem, add_zero]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self N))
/-- Exact random time-change identity $\mathcal{A}_r(D) = C_{M_D^{(r)}}^{(r)}$ for $D \ge 1$ and
$M_D^{(r)} < \infty$. -/
theorem attainedCount_eq_profileCount_bestDepth (α : Fin r → LaurentSeries F) {D : ℕ}
    (hD : 1 ≤ D) (hfin : bestDepth α D ≠ ⊤) :
    attainedCount α D = profileCount α (bestDepth α D).toNat := by
  classical
  rw [attainedCount_def, profileCount_eq_card_image]; congr 1
  have hm_eq : (((bestDepth α D).toNat : ℕ) : ℕ∞) = bestDepth α D := ENat.natCast_toNat hfin
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_range, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hdD⟩, n, rfl⟩
    have hle : ((n : ℕ) : ℕ∞) ≤ bestDepth α D := (coe_le_bestDepth_iff hD).mpr hdD
    rw [← hm_eq, Nat.cast_le] at hle; exact ⟨n, by omega, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨⟨one_le_minDenomLen α n, ?_⟩, n, rfl⟩
    rw [← coe_le_bestDepth_iff (α := α) hD, ← hm_eq, Nat.cast_le]; omega
/-- Renewal epochs $S_j \in \mathbb{N}_\infty$: $S_0 = 0$ and
$S_{j+1} = \inf \{N > S_j : J_{N-1}^{(r)} = 1\}$. -/
noncomputable def renewalEpoch (α : Fin r → LaurentSeries F) : ℕ → ℕ∞
  | 0 => 0
  | j + 1 => sInf {x : ℕ∞ | renewalEpoch α j < x ∧
      ∃ m : ℕ, x = ((m + 1 : ℕ) : ℕ∞) ∧ jumpInd α m = 1}
/-- Initial renewal epoch $S_0 = 0$. -/
@[simp, grind =] theorem renewalEpoch_zero (α : Fin r → LaurentSeries F) :
    renewalEpoch α 0 = 0 := by rfl
/-- Recursive formula for $S_{j+1}$. -/
theorem renewalEpoch_succ (α : Fin r → LaurentSeries F) (j : ℕ) :
    renewalEpoch α (j + 1) =
      sInf {x : ℕ∞ | renewalEpoch α j < x ∧
        ∃ m : ℕ, x = ((m + 1 : ℕ) : ℕ∞) ∧ jumpInd α m = 1} := by rfl
/-- Successive renewal epochs satisfy $S_j + 1 \le S_{j+1}$ in $\mathbb{N}_\infty$. -/
theorem renewalEpoch_add_one_le_succ (α : Fin r → LaurentSeries F) (j : ℕ) :
    renewalEpoch α j + 1 ≤ renewalEpoch α (j + 1) := by
  rw [renewalEpoch_succ]; refine le_sInf ?_; rintro _ ⟨hlt, m, rfl, _⟩
  cases hs : renewalEpoch α j with
  | top => rw [hs] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | coe s => rw [hs, Nat.cast_lt] at hlt; exact mod_cast (show s + 1 ≤ m + 1 by omega)
/-- Monotonicity of the renewal epochs $j \mapsto S_j$. -/
theorem renewalEpoch_mono (α : Fin r → LaurentSeries F) : Monotone (renewalEpoch α) :=
  monotone_nat_of_le_succ fun j ↦ le_self_add.trans (renewalEpoch_add_one_le_succ α j)
/-- Exact characterization of $S_{j+1} = N$ when $S_j = s$. -/
theorem renewalEpoch_succ_eq_coe_iff {α : Fin r → LaurentSeries F} {j s N : ℕ}
    (hs : renewalEpoch α j = (s : ℕ∞)) :
    renewalEpoch α (j + 1) = (N : ℕ∞) ↔
      s < N ∧ jumpInd α (N - 1) = 1 ∧ ∀ m : ℕ, s ≤ m → m < N - 1 → jumpInd α m = 0 := by
  constructor
  · intro hN
    have hsN : s < N := by
      have h := renewalEpoch_add_one_le_succ α j; rw [hs, hN] at h; exact_mod_cast h
    rw [renewalEpoch_succ, hs] at hN
    have hmem : (N : ℕ∞) ∈ {x : ℕ∞ | (s : ℕ∞) < x ∧
        ∃ m : ℕ, x = ((m + 1 : ℕ) : ℕ∞) ∧ jumpInd α m = 1} := by
      rw [← hN]; refine csInf_mem ?_; by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty; rw [hempty, sInf_empty] at hN
      exact ENat.natCast_ne_top N hN.symm
    rcases hmem with ⟨_, m, hm_eq, hjump⟩
    have hmN : m = N - 1 := by have : N = m + 1 := Nat.cast_injective hm_eq; omega
    subst hmN; refine ⟨hsN, hjump, fun k hsk hkN ↦ ?_⟩
    by_contra hk0
    have hk1 : jumpInd α k = 1 := by have := jumpInd_le_one α k; omega
    have hle : sInf {x : ℕ∞ | (s : ℕ∞) < x ∧
        ∃ m : ℕ, x = ((m + 1 : ℕ) : ℕ∞) ∧ jumpInd α m = 1} ≤ ((k + 1 : ℕ) : ℕ∞) :=
      sInf_le ⟨Nat.cast_lt.mpr (by omega), k, rfl, hk1⟩
    rw [hN, Nat.cast_le] at hle; omega
  · rintro ⟨hsN, hjump, hzero⟩; rw [renewalEpoch_succ, hs]
    refine le_antisymm (sInf_le ⟨Nat.cast_lt.mpr hsN, N - 1, by congr 1; omega, hjump⟩) ?_
    refine le_sInf ?_; rintro _ ⟨hlt, m, rfl, hm1⟩
    rw [Nat.cast_lt] at hlt; rw [Nat.cast_le]; by_contra hltN
    have h0 := hzero m (by omega) (by omega); omega
/-- At any finite renewal epoch $S_j$ ($j \ge 1$), $S_j \ge 1$ and $J_{S_j - 1}^{(r)} = 1$. -/
theorem jumpInd_pred_renewalEpoch {α : Fin r → LaurentSeries F} {j : ℕ} (hj : 1 ≤ j)
    (hfin : renewalEpoch α j ≠ ⊤) :
    1 ≤ (renewalEpoch α j).toNat ∧ jumpInd α ((renewalEpoch α j).toNat - 1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hfin_prev := ne_top_of_le_ne_top hfin (renewalEpoch_mono α (Nat.le_succ k))
  have hs := (ENat.natCast_toNat hfin_prev).symm
  have hN := (ENat.natCast_toNat hfin).symm
  obtain ⟨hlt, hjump, _⟩ := (renewalEpoch_succ_eq_coe_iff hs).mp hN; exact ⟨by omega, hjump⟩
/-- At any finite renewal epoch $S_j$ ($j \ge 1$), $\rho_{S_j - 1}^{(r)} \neq 0$. -/
theorem residualVec_pred_renewalEpoch_ne_zero {α : Fin r → LaurentSeries F} {j : ℕ} (hj : 1 ≤ j)
    (hfin : renewalEpoch α j ≠ ⊤) : residualVec α ((renewalEpoch α j).toNat - 1) ≠ 0 :=
  jumpInd_eq_one_iff.mp (jumpInd_pred_renewalEpoch hj hfin).2
/-- Inter-renewal plateau length $H_j = \mathrm{toNat}(S_j - S_{j-1})$ for $j \ge 1$. -/
noncomputable def plateauLen (α : Fin r → LaurentSeries F) (j : ℕ) : ℕ :=
  (renewalEpoch α j - renewalEpoch α (j - 1)).toNat
/-- Definitional formula for `plateauLen`. -/
theorem plateauLen_def (α : Fin r → LaurentSeries F) (j : ℕ) :
    plateauLen α j = (renewalEpoch α j - renewalEpoch α (j - 1)).toNat := by rfl
/-- Plateau constancy: for $j \ge 1$ and $S_{j-1} \le n < S_j$, $L_r(n) = L_r(S_{j-1})$. -/
theorem minDenomLen_eq_on_plateau (α : Fin r → LaurentSeries F) {j n : ℕ} (hj : 1 ≤ j)
    (hlo : renewalEpoch α (j - 1) ≤ (n : ℕ∞)) (hhi : (n : ℕ∞) < renewalEpoch α j) :
    minDenomLen α n = minDenomLen α (renewalEpoch α (j - 1)).toNat := by
  have hfin_prev := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hlo
  set s := (renewalEpoch α (j - 1)).toNat
  have hs : renewalEpoch α (j - 1) = (s : ℕ∞) := (ENat.natCast_toNat hfin_prev).symm
  have hsn : s ≤ n := Nat.cast_le.mp (hs ▸ hlo)
  have hj_eq : j = (j - 1) + 1 := by omega
  clear hlo; induction n, hsn using Nat.le_induction with
  | base => rfl
  | succ m hsm ih =>
    have hm_lt := lt_trans (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hhi
    have hjump0 : jumpInd α m = 0 := by
      by_contra hm_ne
      have hm1 : jumpInd α m = 1 := by have := jumpInd_le_one α m; omega
      have hle : renewalEpoch α j ≤ ((m + 1 : ℕ) : ℕ∞) := by
        rw [hj_eq, renewalEpoch_succ]
        exact sInf_le ⟨by rw [hs]; exact Nat.cast_lt.mpr (by omega), m, rfl, hm1⟩
      exact not_lt_of_ge hle hhi
    rw [minDenomLen_succ_eq_iff.mpr (jumpInd_eq_zero_iff.mp hjump0), ih hm_lt]
/-- Profile jump size $\Delta_n^{(r)} = L_r(n+1) - L_r(n)$. -/
noncomputable def profileJump (α : Fin r → LaurentSeries F) (n : ℕ) : ℕ :=
  minDenomLen α (n + 1) - minDenomLen α n
/-- Unapplied definitional formula for `profileJump`. -/
theorem profileJump_def (α : Fin r → LaurentSeries F) :
    profileJump α = fun n ↦ minDenomLen α (n + 1) - minDenomLen α n := by rfl
/-- Explicit formula for `profileJump α n`. -/
theorem profileJump_eq (α : Fin r → LaurentSeries F) (n : ℕ) :
    profileJump α n = minDenomLen α (n + 1) - minDenomLen α n := by rfl
/-- Identity $L_r(n) + \Delta_n^{(r)} = L_r(n+1)$. -/
theorem minDenomLen_add_profileJump (α : Fin r → LaurentSeries F) (n : ℕ) :
    minDenomLen α n + profileJump α n = minDenomLen α (n + 1) := by
  have := minDenomLen_mono α (Nat.le_add_right n 1); rw [profileJump_eq]; omega
/-- Positivity of $\Delta_n^{(r)}$ is equivalent to $J_n^{(r)} = 1$. -/
theorem profileJump_pos_iff {α : Fin r → LaurentSeries F} {n : ℕ} :
    0 < profileJump α n ↔ jumpInd α n = 1 := by
  rw [profileJump_eq, jumpInd_def]; split_ifs with h
  · exact iff_of_true (Nat.sub_pos_of_lt h) rfl
  · exact iff_of_false (by omega) (by decide)
/-- Vanishing of $\Delta_n^{(r)}$ is equivalent to $J_n^{(r)} = 0$. -/
theorem profileJump_eq_zero_iff {α : Fin r → LaurentSeries F} {n : ℕ} :
    profileJump α n = 0 ↔ jumpInd α n = 0 := by
  have hle := minDenomLen_mono α (Nat.le_add_right n 1)
  rw [profileJump_eq, jumpInd_def]; split_ifs with h
  · exact iff_of_false (by omega) (by decide)
  · exact iff_of_true (by omega) rfl
/-- Dimension slack $\mathcal{S}_n^{(r)} = rn + 1 - L_r(n) \ge 0$. -/
noncomputable def dimSlack (α : Fin r → LaurentSeries F) (n : ℕ) : ℕ :=
  r * n + 1 - minDenomLen α n
/-- Unapplied definitional formula for `dimSlack`. -/
theorem dimSlack_def (α : Fin r → LaurentSeries F) :
    dimSlack α = fun n ↦ r * n + 1 - minDenomLen α n := by rfl
/-- Explicit formula for `dimSlack α n`. -/
theorem dimSlack_eq (α : Fin r → LaurentSeries F) (n : ℕ) :
    dimSlack α n = r * n + 1 - minDenomLen α n := by rfl
/-- Identity $L_r(n) + \mathcal{S}_n^{(r)} = rn + 1$. -/
theorem minDenomLen_add_dimSlack (α : Fin r → LaurentSeries F) (n : ℕ) :
    minDenomLen α n + dimSlack α n = r * n + 1 := by
  have := minDenomLen_le_rn_add_one α n; rw [dimSlack_eq]; omega
/-- Shifted kernel nullity $\nu_{n, k} = \dim_F \mathcal{K}_{L_r(n) + k}^{(r)}(n)$. -/
noncomputable def shiftedNullity (α : Fin r → LaurentSeries F) (n k : ℕ) : ℕ :=
  Module.finrank F ↥(hankelKernel α n (minDenomLen α n + k))
/-- Definitional formula for `shiftedNullity`. -/
theorem shiftedNullity_def (α : Fin r → LaurentSeries F) (n k : ℕ) :
    shiftedNullity α n k = Module.finrank F ↥(hankelKernel α n (minDenomLen α n + k)) := by rfl
/-- Initial value $\nu_{n, 0} = 1$ from minimal-line uniqueness. -/
@[simp, grind =] theorem shiftedNullity_zero (α : Fin r → LaurentSeries F) (n : ℕ) :
    shiftedNullity α n 0 = 1 := by
  rw [shiftedNullity_def, add_zero, finrank_hankelKernel_minDenomLen]
/-- Appending one column increases `shiftedNullity` by at most $1$. -/
theorem shiftedNullity_succ_le (α : Fin r → LaurentSeries F) (n k : ℕ) :
    shiftedNullity α n (k + 1) ≤ shiftedNullity α n k + 1 := by
  rw [shiftedNullity_def, shiftedNullity_def, ← add_assoc]
  exact finrank_hankelKernel_succ_le α n (minDenomLen α n + k)
/-- Monotonicity of $k \mapsto \nu_{n, k}$. -/
theorem shiftedNullity_mono (α : Fin r → LaurentSeries F) (n : ℕ) :
    Monotone (shiftedNullity α n) :=
  fun _ _ hle ↦ Submodule.finrank_mono (hankelKernel_mono_len α n (Nat.add_le_add_left hle _))
/-- Rank-nullity lower bound $\nu_{n, k} \ge L_r(n) + k - rn$. -/
theorem shiftedNullity_ge (α : Fin r → LaurentSeries F) (n k : ℕ) :
    minDenomLen α n + k - r * n ≤ shiftedNullity α n k :=
  finrank_hankelKernel_ge α n (minDenomLen α n + k)
private theorem exists_le_shiftedNullity_eq (α : Fin r → LaurentSeries F) (n : ℕ) {k j : ℕ}
    (hj : 1 ≤ j) (hge : j + 1 ≤ shiftedNullity α n k) :
    ∃ m ≤ k, 1 ≤ m ∧ shiftedNullity α n m = j + 1 := by
  let hex : ∃ m : ℕ, j + 1 ≤ shiftedNullity α n m := ⟨k, hge⟩
  let m₀ := Nat.find hex
  have hm₀_spec : j + 1 ≤ shiftedNullity α n m₀ := Nat.find_spec hex
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra h0; have hm0 : m₀ = 0 := by omega
    rw [hm0, shiftedNullity_zero] at hm₀_spec; omega
  have hm₀_pred := not_le.mp (Nat.find_min hex (by omega : m₀ - 1 < m₀))
  have hstep := shiftedNullity_succ_le α n (m₀ - 1)
  rw [Nat.sub_add_cancel hm₀_pos] at hstep
  exact ⟨m₀, Nat.find_min' hex hge, hm₀_pos, by omega⟩
private theorem exists_shiftedNullity_eq (α : Fin r → LaurentSeries F) (n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) : ∃ k : ℕ, 1 ≤ k ∧ shiftedNullity α n k = j + 1 := by
  have hge : j + 1 ≤ shiftedNullity α n (r * n + j + 1 - minDenomLen α n) := by
    have := minDenomLen_le_rn_add_one α n
    have := shiftedNullity_ge α n (r * n + j + 1 - minDenomLen α n); omega
  obtain ⟨m, _, hm1, hmeq⟩ := exists_le_shiftedNullity_eq α n hj hge; exact ⟨m, hm1, hmeq⟩
/-- Kernel-growth epoch $\tau_{n, j} = \inf \{k \ge 1 : \nu_{n, k} = j + 1\}$ for $j \ge 1$
(and $0$ for $j = 0$). -/
noncomputable def kernelGrowthEpoch (α : Fin r → LaurentSeries F) (n j : ℕ) : ℕ :=
  if hj : 1 ≤ j then Nat.find (exists_shiftedNullity_eq α n hj) else 0
/-- Definitional formula for `kernelGrowthEpoch` at $j = 0$. -/
@[simp, grind =] theorem kernelGrowthEpoch_zero (α : Fin r → LaurentSeries F) (n : ℕ) :
    kernelGrowthEpoch α n 0 = 0 := by simp [kernelGrowthEpoch]
/-- For $j \ge 1$, the kernel-growth epoch $\tau_{n, j}$ is at least $1$. -/
theorem one_le_kernelGrowthEpoch (α : Fin r → LaurentSeries F) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ kernelGrowthEpoch α n j := by
  rw [kernelGrowthEpoch]; split_ifs; exact (Nat.find_spec (exists_shiftedNullity_eq α n hj)).1
/-- At $k = \tau_{n, j}$ ($j \ge 1$), the shifted nullity equals $j + 1$. -/
theorem shiftedNullity_kernelGrowthEpoch (α : Fin r → LaurentSeries F) (n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) : shiftedNullity α n (kernelGrowthEpoch α n j) = j + 1 := by
  rw [kernelGrowthEpoch]; split_ifs; exact (Nat.find_spec (exists_shiftedNullity_eq α n hj)).2
/-- Stopping-event equivalence: for $j \ge 1$, $\tau_{n, j} \le k \iff \nu_{n, k} \ge j + 1$. -/
theorem kernelGrowthEpoch_le_iff (α : Fin r → LaurentSeries F) (n : ℕ) {j k : ℕ} (hj : 1 ≤ j) :
    kernelGrowthEpoch α n j ≤ k ↔ j + 1 ≤ shiftedNullity α n k := by
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · rw [← shiftedNullity_kernelGrowthEpoch α n hj]; exact shiftedNullity_mono α n hle
  · by_contra hlt
    have hlt' : k < kernelGrowthEpoch α n j := not_le.mp hlt
    obtain ⟨m, hmk, hm1, hmeq⟩ := exists_le_shiftedNullity_eq α n hj hge
    rw [kernelGrowthEpoch] at hlt'; split_ifs at hlt'
    exact Nat.find_min (exists_shiftedNullity_eq α n hj) (lt_of_le_of_lt hmk hlt') ⟨hm1, hmeq⟩
/-- Immediately before $\tau_{n, j}$ ($j \ge 1$), the shifted nullity equals $j$. -/
theorem shiftedNullity_kernelGrowthEpoch_pred (α : Fin r → LaurentSeries F) (n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) : shiftedNullity α n (kernelGrowthEpoch α n j - 1) = j := by
  have hpos := one_le_kernelGrowthEpoch α n hj
  have hlt : shiftedNullity α n (kernelGrowthEpoch α n j - 1) < j + 1 := by
    rw [← not_le, ← kernelGrowthEpoch_le_iff α n hj]; omega
  have hstep := shiftedNullity_succ_le α n (kernelGrowthEpoch α n j - 1)
  rw [Nat.sub_add_cancel hpos, shiftedNullity_kernelGrowthEpoch α n hj] at hstep; omega
/-- Strict monotonicity of $j \mapsto \tau_{n, j}$ on $\{j : j \ge 1\}$. -/
theorem strictMonoOn_kernelGrowthEpoch (α : Fin r → LaurentSeries F) (n : ℕ) :
    StrictMonoOn (kernelGrowthEpoch α n) (Set.Ici 1) := by
  intro j₁ hj₁ j₂ hj₂ hlt; rw [Set.mem_Ici] at hj₁ hj₂; by_contra hnotlt
  have hmono := shiftedNullity_mono α n (not_lt.mp hnotlt)
  rw [shiftedNullity_kernelGrowthEpoch α n hj₂, shiftedNullity_kernelGrowthEpoch α n hj₁] at hmono
  omega
/-- Deterministic dimension upper bound $\tau_{n, j} \le rn + j + 1 - L_r(n)$ for $j \ge 1$. -/
theorem kernelGrowthEpoch_le (α : Fin r → LaurentSeries F) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    kernelGrowthEpoch α n j ≤ r * n + j + 1 - minDenomLen α n := by
  rw [kernelGrowthEpoch_le_iff α n hj]
  have := minDenomLen_le_rn_add_one α n
  have := shiftedNullity_ge α n (r * n + j + 1 - minDenomLen α n); omega
/-- Slack-form upper bound $\tau_{n, j} \le \mathcal{S}_n^{(r)} + j$ for $j \ge 1$. -/
theorem kernelGrowthEpoch_le_dimSlack_add (α : Fin r → LaurentSeries F) (n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) : kernelGrowthEpoch α n j ≤ dimSlack α n + j := by
  have := minDenomLen_le_rn_add_one α n; have := kernelGrowthEpoch_le α n hj
  rw [dimSlack_eq]; omega
private theorem finrank_hankelKernel_le_succ_depth_add (α : Fin r → LaurentSeries F) (n d : ℕ) :
    Module.finrank F ↥(hankelKernel α n d) ≤
      Module.finrank F ↥(hankelKernel α (n + 1) d) + r := by
  let ψ : ↥(hankelKernel α n d) →ₗ[F] (Fin r → F) :=
    { toFun := fun Q i ↦ (LaurentSeries.polyAtInf Q.1 * α i).coeff ((n : ℤ) + 1)
      map_add' := fun P Q ↦ by ext i; simp [add_mul]
      map_smul' := fun c P ↦ by
        ext i; simp only [Submodule.coe_smul, polyAtInf_smul_mul, HahnSeries.coeff_smul,
          RingHom.id_apply, Pi.smul_apply] }
  let e : ↥(LinearMap.ker ψ) ≃ₗ[F] ↥(hankelKernel α (n + 1) d) :=
    { toFun := fun P ↦ ⟨P.1.1, by
        have hP := mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp P.1.2
        have h0 : ∀ i : Fin r, (LaurentSeries.polyAtInf P.1.1 * α i).coeff ((n : ℤ) + 1) = 0 :=
          funext_iff.mp (LinearMap.mem_ker.mp P.2)
        refine mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mpr ⟨hP.1,
          coe_le_commonCancelDepth_iff.mpr fun i ↦ coe_le_cancelLen_iff.mpr fun a ha1 han1 ↦ ?_⟩
        by_cases han : a ≤ n
        · exact coe_le_cancelLen_iff.mp (coe_le_commonCancelDepth_iff.mp hP.2 i) a ha1 han
        · obtain rfl : a = n + 1 := by omega
          rw [Nat.cast_add, Nat.cast_one]; exact h0 i⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun Q ↦ ⟨⟨Q.1, hankelKernel_anti_depth α n d Q.2⟩, LinearMap.mem_ker.mpr (by
        ext i; have hcc := (mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp Q.2).2
        have hi := coe_le_cancelLen_iff.mp (coe_le_commonCancelDepth_iff.mp hcc i)
          (n + 1) (by omega) le_rfl
        simpa [ψ, Nat.cast_add, Nat.cast_one] using hi)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hfin_ker := LinearEquiv.finrank_eq e
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hran : Module.finrank F ↥(LinearMap.range ψ) ≤ r :=
    (Submodule.finrank_le _).trans_eq (by simp)
  omega
/-- Deterministic jump-clock uniqueness: on $\{J_n^{(r)} = 1\}$, there is a unique
$j \in \{1, \dots, r\}$ with $\Delta_n^{(r)} = \tau_{n, j}$. -/
theorem existsUnique_jumpClock (α : Fin r → LaurentSeries F) {n : ℕ} (hjump : jumpInd α n = 1) :
    ∃! j : ℕ, j ∈ Finset.Icc 1 r ∧ profileJump α n = kernelGrowthEpoch α n j := by
  have hpos : 1 ≤ profileJump α n := profileJump_pos_iff.mpr hjump
  set Δ := profileJump α n; set D := minDenomLen α n
  have hDΔ : D + Δ = minDenomLen α (n + 1) := minDenomLen_add_profileJump α n
  have hbot_prev : hankelKernel α (n + 1) (D + (Δ - 1)) = ⊥ :=
    hankelKernel_eq_bot_of_lt_minDenomLen α (by omega)
  have hne_curr : hankelKernel α (n + 1) (D + Δ) ≠ ⊥ :=
    hDΔ ▸ hankelKernel_minDenomLen_ne_bot α (n + 1)
  obtain ⟨Q, hQmem_succ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_curr
  have hQmem_n : Q ∈ hankelKernel α n (D + Δ) := hankelKernel_anti_depth α n _ hQmem_succ
  have hQnot_prev : Q ∉ hankelKernel α n (D + (Δ - 1)) := fun hprev ↦ hQ0 <| by
    have hsucc_prev := (mem_hankelKernel_iff_commonCancelDepth
      (hankelKernel_le_degreeLT α n _ hprev)).mpr
      (mem_hankelKernel_iff_degreeLT_and_commonCancelDepth.mp hQmem_succ).2
    rwa [hbot_prev, Submodule.mem_bot] at hsucc_prev
  have hlt_sub : hankelKernel α n (D + (Δ - 1)) < hankelKernel α n (D + Δ) :=
    lt_of_le_of_ne (hankelKernel_mono_len α n (by omega)) (fun heq ↦ hQnot_prev (heq ▸ hQmem_n))
  have hlt_null : shiftedNullity α n (Δ - 1) < shiftedNullity α n Δ :=
    Submodule.finrank_lt_finrank_of_lt hlt_sub
  have hstep_null : shiftedNullity α n Δ ≤ shiftedNullity α n (Δ - 1) + 1 := by
    simpa [Nat.sub_add_cancel hpos] using shiftedNullity_succ_le α n (Δ - 1)
  set j := shiftedNullity α n (Δ - 1)
  have hj_curr : shiftedNullity α n Δ = j + 1 := by omega
  have hj_ge_one : 1 ≤ j := by
    have := shiftedNullity_mono α n (Nat.zero_le (Δ - 1)); rwa [shiftedNullity_zero] at this
  have hj_le_r : j ≤ r := by
    have hle := finrank_hankelKernel_le_succ_depth_add α n (D + (Δ - 1))
    rwa [hbot_prev, finrank_bot, zero_add] at hle
  have hΔ_eq : Δ = kernelGrowthEpoch α n j := by
    refine le_antisymm ?_ ((kernelGrowthEpoch_le_iff α n hj_ge_one).mpr (by omega))
    have hnotle : ¬ (kernelGrowthEpoch α n j ≤ Δ - 1) := by
      rw [kernelGrowthEpoch_le_iff α n hj_ge_one]; omega
    omega
  refine ⟨j, ⟨Finset.mem_Icc.mpr ⟨hj_ge_one, hj_le_r⟩, hΔ_eq⟩, ?_⟩
  rintro j' ⟨hj'mem, hΔ_eq'⟩
  have h1 := shiftedNullity_kernelGrowthEpoch α n (Finset.mem_Icc.mp hj'mem).1
  rw [← hΔ_eq', hj_curr] at h1; omega
/-- Positive-jump clock index $I_n \in \{0, 1, \dots, r\}$ ($0$ on $\{J_n^{(r)} = 0\}$). -/
noncomputable def jumpClockIndex (α : Fin r → LaurentSeries F) (n : ℕ) : ℕ :=
  if h : jumpInd α n = 1 then (existsUnique_jumpClock α h).choose else 0
/-- Definitional formula for `jumpClockIndex`. -/
theorem jumpClockIndex_def (α : Fin r → LaurentSeries F) (n : ℕ) :
    jumpClockIndex α n =
      if h : jumpInd α n = 1 then (existsUnique_jumpClock α h).choose else 0 := by rfl
/-- On $\{J_n^{(r)} = 0\}$, the jump clock index equals $0$. -/
theorem jumpClockIndex_of_jumpInd_eq_zero {α : Fin r → LaurentSeries F} {n : ℕ}
    (h : jumpInd α n = 0) : jumpClockIndex α n = 0 := by
  rw [jumpClockIndex_def]; split_ifs with h1
  · omega
  · rfl
/-- On $\{J_n^{(r)} = 1\}$, the jump clock index lies in $\{1, \dots, r\}$. -/
theorem jumpClockIndex_mem_Icc_of_jumpInd_eq_one {α : Fin r → LaurentSeries F} {n : ℕ}
    (h : jumpInd α n = 1) : jumpClockIndex α n ∈ Finset.Icc 1 r := by
  rw [jumpClockIndex_def]; split_ifs; exact (existsUnique_jumpClock α h).choose_spec.1.1
/-- Unconditional clock identity $\Delta_n^{(r)} = \tau_{n, I_n}$ for every $n \ge 0$. -/
theorem profileJump_eq_kernelGrowthEpoch_jumpClockIndex (α : Fin r → LaurentSeries F) (n : ℕ) :
    profileJump α n = kernelGrowthEpoch α n (jumpClockIndex α n) := by
  rw [jumpClockIndex_def]; split_ifs with h
  · exact (existsUnique_jumpClock α h).choose_spec.1.2
  · have h0 : jumpInd α n = 0 := by have := jumpInd_le_one α n; omega
    rw [kernelGrowthEpoch_zero, profileJump_eq_zero_iff.mpr h0]
/-- Vanishing characterization $I_n = 0 \iff J_n^{(r)} = 0$. -/
theorem jumpClockIndex_eq_zero_iff {α : Fin r → LaurentSeries F} {n : ℕ} :
    jumpClockIndex α n = 0 ↔ jumpInd α n = 0 := by
  refine ⟨fun h0 ↦ ?_, jumpClockIndex_of_jumpInd_eq_zero⟩; by_contra hne
  have h1 : jumpInd α n = 1 := by have := jumpInd_le_one α n; omega
  have hmem := jumpClockIndex_mem_Icc_of_jumpInd_eq_one h1; rw [h0, Finset.mem_Icc] at hmem; omega
/-- Positive-index characterization: for $1 \le j \le r$, $I_n = j \iff
J_n^{(r)} = 1 \wedge \Delta_n^{(r)} = \tau_{n, j}$. -/
theorem jumpClockIndex_eq_iff_of_mem_Icc {α : Fin r → LaurentSeries F} {n j : ℕ}
    (hj : j ∈ Finset.Icc 1 r) :
    jumpClockIndex α n = j ↔ jumpInd α n = 1 ∧ profileJump α n = kernelGrowthEpoch α n j := by
  constructor
  · intro heq; have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjump : jumpInd α n = 1 := by
      by_contra hne; have h0 : jumpInd α n = 0 := by have := jumpInd_le_one α n; omega
      rw [jumpClockIndex_of_jumpInd_eq_zero h0] at heq; omega
    exact ⟨hjump, heq ▸ profileJump_eq_kernelGrowthEpoch_jumpClockIndex α n⟩
  · rintro ⟨hjump, hΔ⟩; rw [jumpClockIndex_def]; split_ifs
    exact ((existsUnique_jumpClock α hjump).choose_spec.2 j ⟨hj, hΔ⟩).symm
/-- Deterministic jump bound $\Delta_n^{(r)} \le \mathcal{S}_n^{(r)} + r$. -/
theorem profileJump_le_dimSlack_add (α : Fin r → LaurentSeries F) (n : ℕ) :
    profileJump α n ≤ dimSlack α n + r := by
  have := minDenomLen_le_rn_add_one α n; have := minDenomLen_le_rn_add_one α (n + 1)
  have := Nat.mul_add_one r n; rw [profileJump_eq, dimSlack_eq]; omega

end RenewalAndJumpClock

section JointComplexityAndSlack

variable {F : Type*} [Field F] {r : ℕ}

/-- Existence of a recurrence polynomial of degree at most $N$ (witnessed by $t^N$). -/
theorem exists_jointLinComplexity_witness (α : Fin r → LaurentSeries F) (N : ℕ) :
    ∃ ℓ : ℕ, ℓ ≤ N ∧ ∃ Q : Polynomial F,
      Q ≠ 0 ∧ Q.natDegree = ℓ ∧ ((N - ℓ : ℕ) : ℕ∞) ≤ commonCancelDepth α Q :=
  ⟨N, le_rfl, Polynomial.X ^ N, pow_ne_zero N Polynomial.X_ne_zero,
    Polynomial.natDegree_X_pow N, by simp⟩
/-- Joint linear complexity $\mathcal{L}_r(N)$ of the first $N$ coefficient vectors. -/
noncomputable def jointLinComplexity (α : Fin r → LaurentSeries F) (N : ℕ) : ℕ := by
  classical exact Nat.find (exists_jointLinComplexity_witness α N)
/-- Definitional formula for `jointLinComplexity`. -/
theorem jointLinComplexity_def (α : Fin r → LaurentSeries F) (N : ℕ) :
    jointLinComplexity α N =
      (by classical exact Nat.find (exists_jointLinComplexity_witness α N)) := by rfl
/-- Upper bound $\mathcal{L}_r(N) \le N$. -/
theorem jointLinComplexity_le (α : Fin r → LaurentSeries F) (N : ℕ) :
    jointLinComplexity α N ≤ N := by
  classical exact (Nat.find_spec (exists_jointLinComplexity_witness α N)).1
/-- Initial value $\mathcal{L}_r(0) = 0$. -/
@[simp, grind =] theorem jointLinComplexity_zero (α : Fin r → LaurentSeries F) :
    jointLinComplexity α 0 = 0 := Nat.eq_zero_of_le_zero (jointLinComplexity_le α 0)
/-- Existence of a minimal recurrence polynomial achieving degree $\mathcal{L}_r(N)$. -/
theorem exists_mem_jointLinComplexity (α : Fin r → LaurentSeries F) (N : ℕ) :
    ∃ Q : Polynomial F, Q ≠ 0 ∧ Q.natDegree = jointLinComplexity α N ∧
      ((N - jointLinComplexity α N : ℕ) : ℕ∞) ≤ commonCancelDepth α Q := by
  classical exact (Nat.find_spec (exists_jointLinComplexity_witness α N)).2
/-- Minimality characterization of $\mathcal{L}_r(N) \le \ell$. -/
theorem jointLinComplexity_le_iff {α : Fin r → LaurentSeries F} {N ℓ : ℕ} :
    jointLinComplexity α N ≤ ℓ ↔
      ∃ k ≤ min ℓ N, ∃ Q : Polynomial F,
        Q ≠ 0 ∧ Q.natDegree = k ∧ ((N - k : ℕ) : ℕ∞) ≤ commonCancelDepth α Q := by
  classical
  refine ⟨fun hle ↦ ⟨jointLinComplexity α N, le_min hle (jointLinComplexity_le α N),
    exists_mem_jointLinComplexity α N⟩, ?_⟩
  rintro ⟨k, hk, Q, hQ0, hdeg, hcc⟩; rw [jointLinComplexity_def]
  exact le_trans (Nat.find_min' (exists_jointLinComplexity_witness α N)
    ⟨le_trans hk (min_le_right _ _), Q, hQ0, hdeg, hcc⟩) (le_trans hk (min_le_left _ _))
/-- Upper bound on $\mathcal{L}_r(N)$ from a recurrence polynomial of degree $\ell \le N$. -/
theorem jointLinComplexity_le_of_exists {α : Fin r → LaurentSeries F} {N ℓ : ℕ} (hℓ : ℓ ≤ N)
    {Q : Polynomial F} (hQ0 : Q ≠ 0) (hdeg : Q.natDegree = ℓ)
    (hcc : ((N - ℓ : ℕ) : ℕ∞) ≤ commonCancelDepth α Q) : jointLinComplexity α N ≤ ℓ := by
  classical
  rw [jointLinComplexity_def]
  exact Nat.find_min' (exists_jointLinComplexity_witness α N) ⟨hℓ, Q, hQ0, hdeg, hcc⟩
/-- Denominator slack $\tau_r(Q) = r \, \mathrm{toNat}(m_r(Q)) - d(Q) \in \mathbb{Z}$. -/
noncomputable def denomSlack (α : Fin r → LaurentSeries F) (Q : Polynomial F) : ℤ :=
  (r : ℤ) * ((commonCancelDepth α Q).toNat : ℤ) - (denomLen Q : ℤ)
/-- Definitional formula for `denomSlack`. -/
theorem denomSlack_def (α : Fin r → LaurentSeries F) (Q : Polynomial F) :
    denomSlack α Q = (r : ℤ) * ((commonCancelDepth α Q).toNat : ℤ) - (denomLen Q : ℤ) := by rfl
private noncomputable def nonzeroDegreeLTFinset [Fintype F] (D : ℕ) : Finset (Polynomial F) := by
  classical
  exact ((Finset.univ : Finset (Fin D → F)).image
    (fun v ↦ ((Polynomial.degreeLTEquiv F D).symm v : Polynomial F))) \ {0}
private theorem mem_nonzeroDegreeLTFinset_iff [Fintype F] {D : ℕ} {Q : Polynomial F} :
    Q ∈ nonzeroDegreeLTFinset (F := F) D ↔ Q ∈ Polynomial.degreeLT F D ∧ Q ≠ 0 := by
  classical
  simp only [nonzeroDegreeLTFinset, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  refine and_congr_left fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h ▸ Subtype.prop _, fun hQ ↦ ?_⟩
  exact ⟨Polynomial.degreeLTEquiv F D ⟨Q, hQ⟩,
    congrArg Subtype.val ((Polynomial.degreeLTEquiv F D).symm_apply_apply ⟨Q, hQ⟩)⟩
private theorem nonzeroDegreeLTFinset_nonempty [Fintype F] {D : ℕ} (hD : 1 ≤ D) :
    (nonzeroDegreeLTFinset (F := F) D).Nonempty := by
  refine ⟨1, mem_nonzeroDegreeLTFinset_iff.mpr ⟨?_, one_ne_zero⟩⟩
  rw [mem_degreeLT_iff_denomLen_le one_ne_zero, denomLen_apply, Polynomial.natDegree_one]
  exact hD
/-- Record slack $R_D^{(r)} = \max \{\tau_r(Q) : 0 \neq Q \in V_D\} \in \mathbb{Z}$ for $D \ge 1$
over a finite field `F` (and $0$ for $D = 0$). -/
noncomputable def recordSlack [Fintype F] (α : Fin r → LaurentSeries F) (D : ℕ) : ℤ :=
  if hD : 1 ≤ D then
    (nonzeroDegreeLTFinset (F := F) D).sup' (nonzeroDegreeLTFinset_nonempty hD) (denomSlack α)
  else 0
/-- At $D = 0$, `recordSlack` takes the default value $0$. -/
@[simp, grind =] theorem recordSlack_zero [Fintype F] (α : Fin r → LaurentSeries F) :
    recordSlack α 0 = 0 := by simp [recordSlack]
/-- Every nonzero polynomial in $V_D$ has slack at most $R_D^{(r)}$. -/
theorem le_recordSlack [Fintype F] (α : Fin r → LaurentSeries F) {D : ℕ} {Q : Polynomial F}
    (hQ : Q ∈ Polynomial.degreeLT F D) (hQ0 : Q ≠ 0) : denomSlack α Q ≤ recordSlack α D := by
  have hD : 1 ≤ D := by
    have := one_le_denomLen Q; have := (mem_degreeLT_iff_denomLen_le hQ0).mp hQ; omega
  rw [recordSlack]; split_ifs
  exact Finset.le_sup' (denomSlack α) (mem_nonzeroDegreeLTFinset_iff.mpr ⟨hQ, hQ0⟩)
/-- Attainment of the record slack $R_D^{(r)}$ by a nonzero polynomial in $V_D$ ($D \ge 1$). -/
theorem exists_denomSlack_eq_recordSlack [Fintype F] (α : Fin r → LaurentSeries F) {D : ℕ}
    (hD : 1 ≤ D) : ∃ Q ∈ Polynomial.degreeLT F D, Q ≠ 0 ∧ denomSlack α Q = recordSlack α D := by
  rw [recordSlack]; split_ifs
  obtain ⟨Q, hQmem, heq⟩ :=
    Finset.exists_mem_eq_sup' (nonzeroDegreeLTFinset_nonempty (F := F) hD) (denomSlack α)
  rw [mem_nonzeroDegreeLTFinset_iff] at hQmem; exact ⟨Q, hQmem.1, hQmem.2, heq.symm⟩
/-- Least-upper-bound characterization of $R_D^{(r)}$ for $D \ge 1$. -/
theorem recordSlack_le_iff [Fintype F] {α : Fin r → LaurentSeries F} {D : ℕ} (hD : 1 ≤ D)
    {z : ℤ} :
    recordSlack α D ≤ z ↔ ∀ Q ∈ Polynomial.degreeLT F D, Q ≠ 0 → denomSlack α Q ≤ z := by
  rw [recordSlack]; split_ifs
  simp only [Finset.sup'_le_iff, mem_nonzeroDegreeLTFinset_iff, and_imp]

end JointComplexityAndSlack

end Papers.arxiv_2608_06299
