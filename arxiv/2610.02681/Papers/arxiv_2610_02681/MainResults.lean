module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Positive discrepancy of
   graphs far from Turán graphs", arXiv:2610.02681 (v1), https://arxiv.org/abs/2610.02681v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PositiveDiscrepancy
public import Papers.arxiv_2610_02681.GraphDefs
public import Papers.arxiv_2610_02681.MatrixDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_02681.BalancedCliques
import Papers.arxiv_2610_02681.DiscrepancyCertificate
import Papers.arxiv_2610_02681.MatrixPreliminaries
import Papers.arxiv_2610_02681.RegularGraphSpectral
import Papers.arxiv_2610_02681.StructureTheorem

/-!
# Main Discrepancy and Eigenvalue Theorems for Graphs Far from Turán Graphs

This module formalizes the main theorems and the affirmative resolution of both motivating
conjectures in Leyou Xu and Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*
(`arXiv:2610.02681v1`), proved **entirely under standard Lean axioms**
(`[propext, Classical.choice, Quot.sound]`):

* **`exists_pos_positiveDiscrepancy_ge_of_isEpsFarFromEveryTuran`** (Theorem 1.2): for every
  `ε > 0`, there exists `c > 0` such that every finite simple graph `G` on `n = Fintype.card V`
  vertices that is `ε`-far from every Turán graph satisfies
  `c * n ^ (5 / 4 : ℝ) ≤ G.positiveDiscrepancy`.
* **`exists_pos_graphSecondEigenvalue_ge_of_isEpsFarFromEveryTuran`** (Corollary 1.3): for every
  `ε > 0`, there exists `c' > 0` such that every regular `n`-vertex graph `G` that is `ε`-far from
  every Turán graph satisfies `c' * n ^ (1 / 4 : ℝ) ≤ graphSecondEigenvalue G`.
* **`RatySudakovTomonPositiveDiscrepancyFarFromTuranConjecture`** &
  **`raty_sudakov_tomon_conjecture_one`** (Conjecture 1, citing Conjecture 8.1 of
  Räty–Sudakov–Tomon 2026): formal statement and proof.
* **`RatySudakovTomonSecondEigenvalueFarFromTuranConjecture`** &
  **`raty_sudakov_tomon_conjecture_two`** (Conjecture 2, citing Conjecture 8.2 of
  Räty–Sudakov–Tomon 2026): formal statement and proof.
* **Non-vacuity check** (`joint_hypotheses_witness_cycle5`): explicit verification that the joint
  hypotheses of Theorem 1.2 and Corollary 1.3 hold on the 5-cycle (`SimpleGraph.cycleGraph 5`),
  which is `2`-regular and `(1 / 25)`-far from every Turán graph.
-/

public section

namespace Papers.arxiv_2610_02681

open Finset
open scoped Matrix Real

/-! ### 1. Auxiliary Real-Power and Submatrix Bounds for Theorem 1.2 -/

private lemma rpow_inv_nat_le {x y : ℝ} {k : ℕ} (hx : 0 ≤ x) (hk : k ≠ 0)
    (h : x ^ k ≤ y) : x ≤ y ^ ((1 : ℝ) / k) := by
  have hr : (x ^ k) ^ ((1 : ℝ) / k) = x := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    rw [one_div, mul_inv_cancel₀ hk_ne, Real.rpow_one]
  calc x = (x ^ k) ^ ((1 : ℝ) / k) := hr.symm
    _ ≤ y ^ ((1 : ℝ) / k) := Real.rpow_le_rpow (pow_nonneg hx k) h (by positivity)

private theorem small_order_positiveDiscrepancy_ge
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {N_ε : ℕ} (hN_pos : 1 ≤ N_ε) (hn_ge : 2 ≤ Fintype.card V) (hn_lt : Fintype.card V < N_ε)
    (hed_pos : 0 < #G.edgeFinset) (hed_lt : #G.edgeFinset < (Fintype.card V).choose 2) :
    (N_ε : ℝ) ^ (-13 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (5 / 4 : ℝ) ≤ G.positiveDiscrepancy := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.mp hed_pos
  rcases e with ⟨u, v⟩
  have hadj : G.Adj u v := G.mem_edgeFinset.mp he
  have hdisc := G.one_sub_globalEdgeDensity_le_positiveDiscrepancy_of_adj hadj
  have hp_eq : G.globalEdgeDensity =
      (#G.edgeFinset : ℝ) / ((Fintype.card V).choose 2 : ℝ) :=
    G.globalEdgeDensity_def
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have h1 : 1 ≤ n.choose 2 := by
      have hmul_ge : 2 ≤ n * (n - 1) := by
        have h1' : 1 ≤ n - 1 := by omega
        calc 2 = 2 * 1 := by norm_num
          _ ≤ n * (n - 1) := Nat.mul_le_mul hn_ge h1'
      rw [Nat.choose_two_right]
      exact Nat.div_pos hmul_ge (by decide)
    exact_mod_cast h1
  have h1_sub : (2 : ℝ) / (n : ℝ) ^ 2 ≤ 1 - G.globalEdgeDensity := by
    have hed_le : #G.edgeFinset + 1 ≤ n.choose 2 := hed_lt
    have hed_real : (n.choose 2 : ℝ) - (#G.edgeFinset : ℝ) ≥ 1 := by
      have : (#G.edgeFinset : ℝ) + 1 ≤ (n.choose 2 : ℝ) := by exact_mod_cast hed_le
      linarith
    have hch_le : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right]
        have hsub : n - 1 ≤ n := Nat.sub_le n 1
        calc 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
          _ ≤ n * n := Nat.mul_le_mul_left n hsub
          _ = n ^ 2 := (sq n).symm
      exact_mod_cast hnat
    calc (2 : ℝ) / (n : ℝ) ^ 2
        ≤ 1 / (n.choose 2 : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hch_pos]
          linarith
      _ ≤ ((n.choose 2 : ℝ) - (#G.edgeFinset : ℝ)) / (n.choose 2 : ℝ) :=
          div_le_div_of_nonneg_right hed_real hch_pos.le
      _ = 1 - G.globalEdgeDensity := by
          rw [hp_eq, sub_div, div_self hch_pos.ne']
  have hn_le_N : (n : ℝ) ≤ N_ε := by exact_mod_cast hn_lt.le
  have hN_posR : (0 : ℝ) < N_ε := Nat.cast_pos.mpr hN_pos
  have hpow134 : (N_ε : ℝ) ^ (-13 / 4 : ℝ) ≤ (n : ℝ) ^ (-13 / 4 : ℝ) := by
    rw [show (-13 / 4 : ℝ) = -(13 / 4 : ℝ) by norm_num, Real.rpow_neg hN_posR.le,
      Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
      (Real.rpow_le_rpow hn_pos.le hn_le_N (by norm_num))
  have hmul_pow : (n : ℝ) ^ (-13 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hinv_sq : (n : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) / (n : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
      Real.rpow_natCast, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  calc (N_ε : ℝ) ^ (-13 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ)
      ≤ (n : ℝ) ^ (-13 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hpow134 (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-2 : ℝ) := hmul_pow
    _ ≤ (2 : ℝ) / (n : ℝ) ^ 2 := hinv_sq
    _ ≤ 1 - G.globalEdgeDensity := h1_sub
    _ ≤ G.positiveDiscrepancy := hdisc

/-! ### 2. Modular Helper Lemmas and Main Discrepancy Theorem (Theorem 1.2) -/

private theorem frobNorm_submatrix_le_two_thirds
    {V : Type*} [Fintype V] (R : Matrix V V ℝ) (U : Finset V)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hn_pos : 0 < (Fintype.card V : ℝ))
    (hR_sq :
      PaperLib.Matrix.frobNorm R ^ 2 ≤ 16 * Real.pi * (c₀ * (Fintype.card V : ℝ) ^ (5 / 4 : ℝ)))
    (hth4 : (4 * (2 : ℝ) ^ (2 / 3 : ℝ) * √(Real.pi * c₀)) ^ 24 ≤ (Fintype.card V : ℝ))
    (hU_ge_half : (Fintype.card V : ℝ) / 2 ≤ (#U : ℝ)) :
    PaperLib.Matrix.frobNorm (R.submatrix Subtype.val Subtype.val :
        Matrix ↥(U : Set V) ↥(U : Set V) ℝ) ≤
      (Fintype.card ↥(U : Set V) : ℝ) ^ (2 / 3 : ℝ) := by
  set n : ℕ := Fintype.card V
  have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
  have hc0_nn : 0 ≤ c₀ := hc₀_pos.le
  have hR_sq2 :
      PaperLib.Matrix.frobNorm R ^ 2 ≤
        (4 * √(Real.pi * c₀) * (n : ℝ) ^ (5 / 8 : ℝ)) ^ 2 := by
    have hsq58 : ((n : ℝ) ^ (5 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hmul_eq : (4 * √(Real.pi * c₀) * (n : ℝ) ^ (5 / 8 : ℝ)) ^ 2 =
        16 * Real.pi * (c₀ * (n : ℝ) ^ (5 / 4 : ℝ)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hpi_nn hc0_nn), hsq58]
      ring
    exact hR_sq.trans_eq hmul_eq.symm
  have hR_le_58 : PaperLib.Matrix.frobNorm R ≤ 4 * √(Real.pi * c₀) * (n : ℝ) ^ (5 / 8 : ℝ) := by
    have hrhs_nn : 0 ≤ 4 * √(Real.pi * c₀) * (n : ℝ) ^ (5 / 8 : ℝ) := by positivity
    calc PaperLib.Matrix.frobNorm R
        = √(PaperLib.Matrix.frobNorm R ^ 2) :=
            (Real.sqrt_sq (PaperLib.Matrix.frobNorm_nonneg R)).symm
      _ ≤ √((4 * √(Real.pi * c₀) * (n : ℝ) ^ (5 / 8 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hR_sq2
      _ = 4 * √(Real.pi * c₀) * (n : ℝ) ^ (5 / 8 : ℝ) := Real.sqrt_sq hrhs_nn
  have hn124 : 4 * (2 : ℝ) ^ (2 / 3 : ℝ) * √(Real.pi * c₀) ≤ (n : ℝ) ^ (1 / 24 : ℝ) :=
    rpow_inv_nat_le (by positivity) (by decide) hth4
  have hn_split : (n : ℝ) ^ (1 / 24 : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    norm_num
  have h223_pos : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hR_le_half23 :
      PaperLib.Matrix.frobNorm R ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) := by
    calc PaperLib.Matrix.frobNorm R ≤ 4 * √(Real.pi * c₀) * (n : ℝ) ^ (5 / 8 : ℝ) := hR_le_58
      _ ≤ ((n : ℝ) ^ (1 / 24 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) ^ (5 / 8 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
          rw [le_div_iff₀ h223_pos]
          linarith [hn124]
      _ = (n : ℝ) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) := by
          rw [div_mul_eq_mul_div, hn_split]
  have hdiv_eq : ((n : ℝ) / 2) ^ (2 / 3 : ℝ) =
      (n : ℝ) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) :=
    Real.div_rpow hn_pos.le (by norm_num) _
  have hsub_le :
      PaperLib.Matrix.frobNorm (R.submatrix Subtype.val Subtype.val :
          Matrix ↥(U : Set V) ↥(U : Set V) ℝ) ≤
        PaperLib.Matrix.frobNorm R :=
    frobNorm_submatrix_le R Subtype.val_injective
  have hm_eq : Fintype.card ↥(U : Set V) = #U := Fintype.card_coe U
  rw [hm_eq]
  calc PaperLib.Matrix.frobNorm (R.submatrix Subtype.val Subtype.val :
          Matrix ↥(U : Set V) ↥(U : Set V) ℝ)
      ≤ PaperLib.Matrix.frobNorm R := hsub_le
    _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ (2 / 3 : ℝ) := hR_le_half23
    _ = ((n : ℝ) / 2) ^ (2 / 3 : ℝ) := hdiv_eq.symm
    _ ≤ (#U : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hU_ge_half (by norm_num)

private theorem induce_compl_leastEigenvalue_ge
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {y : V → ℝ} {R : Matrix V V ℝ} (hR_psd : R.PosSemidef)
    (hARY_psd :
      (Gᶜ.adjMatrix ℝ + R + Matrix.diagonal y +
        (1 - G.globalEdgeDensity) • (1 : Matrix V V ℝ)).PosSemidef)
    {a_η : ℝ} (ha_pos : 0 < a_η)
    (U : Finset V) (hU_spec : ∀ v : V, v ∈ U → y v ≤ a_η * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) / 4)
    (hn_pos : 0 < (Fintype.card V : ℝ))
    (hU_ge_half : (Fintype.card V : ℝ) / 2 ≤ (#U : ℝ))
    (hU_nonempty : Nonempty ↥(U : Set V))
    (hth3 : (4 / a_η) ^ 4 ≤ (Fintype.card V : ℝ)) :
    -a_η * (Fintype.card ↥(U : Set V) : ℝ) ^ (1 / 4 : ℝ) ≤
      leastEigenvalue ((Gᶜ.induce (U : Set V)).adjMatrix ℝ +
        R.submatrix (Subtype.val : ↥(U : Set V) → V) Subtype.val) := by
  classical
  let A : Matrix V V ℝ := Gᶜ.adjMatrix ℝ
  let p : ℝ := G.globalEdgeDensity
  set n : ℕ := Fintype.card V
  let t₀ : ℝ := a_η * (n : ℝ) ^ (1 / 4 : ℝ) / 4
  let GU : SimpleGraph ↥(U : Set V) := Gᶜ.induce (U : Set V)
  let RU : Matrix ↥(U : Set V) ↥(U : Set V) ℝ :=
    R.submatrix (Subtype.val : ↥(U : Set V) → V) Subtype.val
  have hm_eq : Fintype.card ↥(U : Set V) = #U := Fintype.card_coe U
  have hU_pos : (0 : ℝ) < (#U : ℝ) := by
    have : 0 < Fintype.card ↥(U : Set V) := Fintype.card_pos_iff.mpr hU_nonempty
    exact_mod_cast (hm_eq ▸ this)
  have hGU_eq : GU.adjMatrix ℝ = A.submatrix (Subtype.val : ↥(U : Set V) → V) Subtype.val := by
    ext x y'
    simp [GU, A, SimpleGraph.adjMatrix_apply]
  rw [hGU_eq, hm_eq]
  have hsum_sub :
      ((A + R + Matrix.diagonal y + (1 - p) • (1 : Matrix V V ℝ)).submatrix
        (Subtype.val : ↥(U : Set V) → V) Subtype.val) =
      (A.submatrix (Subtype.val : ↥(U : Set V) → V) Subtype.val + RU) +
        (Matrix.diagonal (fun u : ↥(U : Set V) ↦ y u.1 + (1 - p))) := by
    ext x y'
    by_cases hxy : x = y'
    · subst hxy
      simp [RU]
      ring
    · have hval : x.1 ≠ y'.1 := fun h ↦ hxy (Subtype.ext h)
      simp [RU, Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hval,
        Matrix.one_apply_ne hval]
  have hU_psd : Matrix.PosSemidef
      ((A + R + Matrix.diagonal y + (1 - p) • (1 : Matrix V V ℝ)).submatrix
        (Subtype.val : ↥(U : Set V) → V) Subtype.val) :=
    hARY_psd.submatrix (Subtype.val : ↥(U : Set V) → V)
  have hdiag_le : ∀ u : ↥(U : Set V), y u.1 + (1 - p) ≤ t₀ + 1 := by
    intro u
    have hu_inU : u.1 ∈ U := Finset.mem_coe.mp u.2
    have hyu : y u.1 ≤ t₀ := hU_spec u.1 hu_inU
    have hp0 : 0 ≤ p := G.globalEdgeDensity_nonneg
    linarith
  have hpsd_shift : ((A.submatrix (Subtype.val : ↥(U : Set V) → V) Subtype.val + RU) +
      (t₀ + 1) • (1 : Matrix ↥(U : Set V) ↥(U : Set V) ℝ)).PosSemidef := by
    have hid : (A.submatrix (Subtype.val : ↥(U : Set V) → V) Subtype.val + RU) +
          (t₀ + 1) • (1 : Matrix ↥(U : Set V) ↥(U : Set V) ℝ) =
        ((A + R + Matrix.diagonal y + (1 - p) • (1 : Matrix V V ℝ)).submatrix
          (Subtype.val : ↥(U : Set V) → V) Subtype.val) +
          Matrix.diagonal (fun u : ↥(U : Set V) ↦ (t₀ + 1) - (y u.1 + (1 - p))) := by
      rw [hsum_sub]
      ext x y'
      by_cases hxy : x = y'
      · subst hxy
        simp
      · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
    rw [hid]
    exact hU_psd.add (Matrix.PosSemidef.diagonal fun u ↦ sub_nonneg.mpr (hdiag_le u))
  have hsymm_AR : (A.submatrix (Subtype.val : ↥(U : Set V) → V) Subtype.val + RU).IsSymm := by
    have hA_sym : A.IsSymm := Gᶜ.isSymm_adjMatrix
    have hR_sym : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_psd.isHermitian
    exact (hA_sym.submatrix Subtype.val).add (hR_sym.submatrix Subtype.val)
  have hlam_sub := leastEigenvalue_ge_of_posSemidef_add_smul_one hsymm_AR hpsd_shift
  have ha4_le : 4 / a_η ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    rpow_inv_nat_le (by positivity) (by decide) hth3
  have h1_le : 1 ≤ (a_η / 4) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have := (div_le_iff₀ ha_pos).mp ha4_le
    linarith
  have ht₀1_le : t₀ + 1 ≤ (a_η / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp only [t₀]
    linarith
  have hn14_le_U : (n : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (#U : ℝ) ^ (1 / 4 : ℝ) := by
    have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hdiv : ((n : ℝ) / 2) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.div_rpow hn_pos.le (by norm_num) _
    have hleU : (n : ℝ) ^ (1 / 4 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (#U : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← hdiv]
      exact Real.rpow_le_rpow (by positivity) hU_ge_half (by norm_num)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hmul := (div_le_iff₀ h2pos).mp hleU
    calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (#U : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := hmul
      _ ≤ (#U : ℝ) ^ (1 / 4 : ℝ) * 2 :=
          mul_le_mul_of_nonneg_left h214 (Real.rpow_nonneg hU_pos.le _)
      _ = 2 * (#U : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hU_bound : t₀ + 1 ≤ a_η * (#U : ℝ) ^ (1 / 4 : ℝ) := by
    calc t₀ + 1 ≤ (a_η / 2) * (n : ℝ) ^ (1 / 4 : ℝ) := ht₀1_le
      _ ≤ (a_η / 2) * (2 * (#U : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hn14_le_U (by positivity)
      _ = a_η * (#U : ℝ) ^ (1 / 4 : ℝ) := by ring
  linarith

private theorem compl_degree_dev_and_balance_contradiction
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε c₀ : ℝ} (hε : 0 < ε) (hε_ge : ε < 1 / 4) (hc₀_pos : 0 < c₀)
    (hfar : IsEpsFarFromEveryTuran G ε) (hcard3 : 3 ≤ Fintype.card V)
    (hD_lt : G.positiveDiscrepancy < c₀ * (Fintype.card V : ℝ) ^ (5 / 4 : ℝ))
    (hth2 : (ε ^ 2 / 100)⁻¹ ≤ (Fintype.card V : ℝ))
    (hth5 : (2 * √(2 * c₀) / (ε ^ 2 / 100)) ^ (8 / 3 : ℝ) ≤ (Fintype.card V : ℝ))
    (hed_Gc : (clusterEditDist Gᶜ : ℝ) ≤ ((ε ^ 2 / 100) / 2) * (Fintype.card V : ℝ) ^ 2) :
    False := by
  classical
  let ρ : ℝ := ε ^ 2 / 100
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := by positivity
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg_compl_eq : ∀ v : V,
      (Gᶜ.degree v : ℝ) - Gᶜ.averageDegree = -((G.degree v : ℝ) - G.averageDegree) := by
    intro v
    have hsum_deg : G.degree v + Gᶜ.degree v = n - 1 := by
      have hdc := SimpleGraph.degree_compl (G := G) (v := v)
      have hle : G.degree v ≤ n - 1 := by
        have := G.degree_lt_card_verts v
        omega
      omega
    have havg_add : G.averageDegree + Gᶜ.averageDegree = (n : ℝ) - 1 := by
      have h1 : G.averageDegree = (n : ℝ) * G.globalEdgeDensity - G.globalEdgeDensity := by
        rw [G.averageDegree_eq_globalEdgeDensity_mul_sub_one (by omega : 2 ≤ Fintype.card V)]
        ring
      have h2 : Gᶜ.averageDegree = (n : ℝ) * Gᶜ.globalEdgeDensity - Gᶜ.globalEdgeDensity := by
        rw [Gᶜ.averageDegree_eq_globalEdgeDensity_mul_sub_one (by omega : 2 ≤ Fintype.card V)]
        ring
      have hc := SimpleGraph.globalEdgeDensity_compl G (by omega : 2 ≤ Fintype.card V)
      rw [h1, h2, hc]
      ring
    have hdeg_real : (G.degree v : ℝ) + (Gᶜ.degree v : ℝ) = (n : ℝ) - 1 := by
      have : ((G.degree v + Gᶜ.degree v : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_deg
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
      exact this
    linarith
  have hdeg_dev_compl :
      ∑ v : V, |(Gᶜ.degree v : ℝ) - Gᶜ.averageDegree| ≤ ρ * (n : ℝ) ^ 2 := by
    have hsum_eq :
        (∑ v : V, |(Gᶜ.degree v : ℝ) - Gᶜ.averageDegree|) =
          ∑ v : V, |(G.degree v : ℝ) - G.averageDegree| := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hdeg_compl_eq v, abs_neg]
    rw [hsum_eq]
    have hlem41 := sum_abs_degree_sub_averageDegree_le G (by omega : 2 ≤ Fintype.card V)
    have hD_nn : 0 ≤ G.positiveDiscrepancy := G.positiveDiscrepancy_nonneg
    have hsqrt_le : √(2 * G.positiveDiscrepancy) ≤ √(2 * c₀) * (n : ℝ) ^ (5 / 8 : ℝ) := by
      have h1 : 2 * G.positiveDiscrepancy ≤ (√(2 * c₀) * (n : ℝ) ^ (5 / 8 : ℝ)) ^ 2 := by
        have hsq58 : ((n : ℝ) ^ (5 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          norm_num
        rw [mul_pow, Real.sq_sqrt (by positivity), hsq58]
        linarith
      have hrhs_nn : 0 ≤ √(2 * c₀) * (n : ℝ) ^ (5 / 8 : ℝ) := by positivity
      calc √(2 * G.positiveDiscrepancy)
          ≤ √((√(2 * c₀) * (n : ℝ) ^ (5 / 8 : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = √(2 * c₀) * (n : ℝ) ^ (5 / 8 : ℝ) := Real.sqrt_sq hrhs_nn
    have hn38 : 2 * √(2 * c₀) / ρ ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
      have h8 : (2 * √(2 * c₀) / ρ) ^ 8 ≤ (n : ℝ) ^ 3 := by
        have hpow3 : ((2 * √(2 * c₀) / ρ) ^ (8 / 3 : ℝ)) ^ (3 : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hth5 (by norm_num)
        have hid : ((2 * √(2 * c₀) / ρ) ^ (8 / 3 : ℝ)) ^ (3 : ℝ) =
            (2 * √(2 * c₀) / ρ) ^ (8 : ℕ) := by
          rw [← Real.rpow_mul (by positivity), show (8 / 3 : ℝ) * 3 = ((8 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
        have hrhs3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by
          exact_mod_cast Real.rpow_natCast (n : ℝ) 3
        exact hid ▸ hrhs3 ▸ hpow3
      have h18 := rpow_inv_nat_le (by positivity) (by decide) h8
      have hr : ((n : ℝ) ^ 3) ^ ((1 : ℝ) / (8 : ℕ)) = (n : ℝ) ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
      exact h18.trans_eq hr
    have hmul_2sqrt : 2 * √(2 * c₀) ≤ ρ * (n : ℝ) ^ (3 / 8 : ℝ) := by
      rw [mul_comm ρ]
      exact (div_le_iff₀ hρ_pos).mp hn38
    have hn138 : (n : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) = (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      rw [mul_assoc, h1, sq]
    calc ∑ v : V, |(G.degree v : ℝ) - G.averageDegree|
        ≤ 2 * (n : ℝ) * √(2 * G.positiveDiscrepancy) := hlem41
      _ ≤ 2 * (n : ℝ) * (√(2 * c₀) * (n : ℝ) ^ (5 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (2 * √(2 * c₀)) * ((n : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ)) := by ring
      _ ≤ (ρ * (n : ℝ) ^ (3 / 8 : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul_2sqrt (by positivity)
      _ = ρ * ((n : ℝ) * (n : ℝ) ^ (5 / 8 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ)) := by ring
      _ = ρ * (n : ℝ) ^ 2 := by rw [hn138]
  let k : ℝ := Gᶜ.averageDegree
  have hk_ge : 2 * ε * (n : ℝ) ≤ k := by
    have hcomp_ed : ε * (n : ℝ) ^ 2 ≤ (#Gᶜ.edgeFinset : ℝ) := by
      have h2 := eps_mul_sq_le_choose_two_sub_card_edgeFinset_of_isEpsFarFromEveryTuran hfar
      have hcompl_ed : #G.edgeFinset + #Gᶜ.edgeFinset = n.choose 2 := by
        have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          have h1 := G.mem_edgeFinset.mp he1
          have h2 := Gᶜ.mem_edgeFinset.mp he2
          induction e using Sym2.ind with | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at h1 h2
          rw [SimpleGraph.compl_adj] at h2
          exact h2.2 h1
        have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
          ext e
          induction e using Sym2.ind with | _ u v =>
          simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.compl_adj, SimpleGraph.top_adj]
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv, em (G.Adj u v)]
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      have hsub : (#Gᶜ.edgeFinset : ℝ) = (n.choose 2 : ℝ) - (#G.edgeFinset : ℝ) := by
        have : (#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ) = (n.choose 2 : ℝ) := by
          exact_mod_cast hcompl_ed
        linarith
      rwa [← hsub] at h2
    have havg_eq : k * (n : ℝ) = 2 * (#Gᶜ.edgeFinset : ℝ) := by
      have h1 := Gᶜ.averageDegree_mul_card_eq_sum_degrees
      have hdeg_sum : (∑ v : V, (Gᶜ.degree v : ℝ)) = 2 * (#Gᶜ.edgeFinset : ℝ) := by
        exact_mod_cast Gᶜ.sum_degrees_eq_twice_card_edges
      rw [hdeg_sum] at h1
      exact h1
    have hkn : (2 * ε * (n : ℝ)) * (n : ℝ) ≤ k * (n : ℝ) := by linarith
    exact le_of_mul_le_mul_right hkn hn_pos
  set tNat : ℕ := clusterEditDist Gᶜ
  have ht_le : (tNat : ℝ) ≤ (ρ / 2) * (n : ℝ) ^ 2 := hed_Gc
  set E : ℝ := 2 * (tNat : ℝ) + ∑ v : V, |(Gᶜ.degree v : ℝ) - k|
  have hE_le : E ≤ 2 * ρ * (n : ℝ) ^ 2 := by
    dsimp only [E]
    linarith
  have hE_lt : E < (k + 1) * (n : ℝ) / 4 := by
    have hcoef : 2 * ρ < ε / 2 := by
      dsimp only [ρ]
      nlinarith
    have hlt1 : 2 * ρ * (n : ℝ) ^ 2 < (ε / 2) * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos hn_pos)
    have hlt2 : (ε / 2) * (n : ℝ) ^ 2 ≤ k * (n : ℝ) / 4 := by
      nlinarith [hk_ge]
    have hlt3 : k * (n : ℝ) / 4 < (k + 1) * (n : ℝ) / 4 := by linarith [hn_pos]
    linarith
  have hbal := balancedClusterEditDist_le_of_clusterEditDist_le Gᶜ (le_refl tNat) hE_lt
  have hk1_ge_2en : 2 * ε * (n : ℝ) ≤ k + 1 := by linarith
  have hk1_pos : 0 < k + 1 := by
    have : 0 < 2 * ε * (n : ℝ) := by positivity
    linarith
  have hterm2_le : 4 * E * (n : ℝ) / (k + 1) ≤ (4 * ρ / ε) * (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ hk1_pos]
    calc 4 * E * (n : ℝ) ≤ 4 * (2 * ρ * (n : ℝ) ^ 2) * (n : ℝ) := by gcongr
      _ = (4 * ρ / ε) * (n : ℝ) ^ 2 * (2 * ε * (n : ℝ)) := by
          field_simp [hε.ne']
      _ ≤ (4 * ρ / ε) * (n : ℝ) ^ 2 * (k + 1) :=
          mul_le_mul_of_nonneg_left hk1_ge_2en (by positivity)
  have hterm3_le : (n : ℝ) ^ 2 / (k + 1) ≤ (n : ℝ) / (2 * ε) := by
    rw [div_le_div_iff₀ hk1_pos (by positivity : 0 < 2 * ε)]
    have : (n : ℝ) ^ 2 * (2 * ε) = (n : ℝ) * (2 * ε * (n : ℝ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hk1_ge_2en hn_pos.le
  have hterm3_le2 : (n : ℝ) / (2 * ε) ≤ (ρ / (2 * ε)) * (n : ℝ) ^ 2 := by
    have h1 : 1 ≤ ρ * (n : ℝ) := by
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ hρ_pos).mp hth2
    calc (n : ℝ) / (2 * ε) = 1 * (n : ℝ) / (2 * ε) := by ring
      _ ≤ (ρ * (n : ℝ)) * (n : ℝ) / (2 * ε) := by gcongr
      _ = (ρ / (2 * ε)) * (n : ℝ) ^ 2 := by ring
  have hcoeff_sum : ρ / 2 + 4 * ρ / ε + ρ / (2 * ε) < ε := by
    have hρ_div : ρ / ε = ε / 100 := by dsimp only [ρ]; field_simp [hε.ne']
    have h1 : ρ / 2 = ε ^ 2 / 200 := by dsimp only [ρ]; ring
    have h2 : 4 * ρ / ε = 4 * (ρ / ε) := by ring
    have h3 : ρ / (2 * ε) = (ρ / ε) / 2 := by ring
    rw [h1, h2, h3, hρ_div]
    nlinarith
  have hbal_lt : (balancedClusterEditDist Gᶜ : ℝ) < ε * (n : ℝ) ^ 2 := by
    have hsum_le : (balancedClusterEditDist Gᶜ : ℝ) ≤
        (ρ / 2 + 4 * ρ / ε + ρ / (2 * ε)) * (n : ℝ) ^ 2 := by
      have h1 : (tNat : ℝ) + 4 * E * (n : ℝ) / (k + 1) + (n : ℝ) ^ 2 / (k + 1) ≤
          (ρ / 2) * (n : ℝ) ^ 2 + (4 * ρ / ε) * (n : ℝ) ^ 2 + (ρ / (2 * ε)) * (n : ℝ) ^ 2 := by
        linarith
      have h2 := hbal.trans h1
      have h3 : (ρ / 2) * (n : ℝ) ^ 2 + (4 * ρ / ε) * (n : ℝ) ^ 2 + (ρ / (2 * ε)) * (n : ℝ) ^ 2 =
          (ρ / 2 + 4 * ρ / ε + ρ / (2 * ε)) * (n : ℝ) ^ 2 := by ring
      exact h2.trans_eq h3
    exact hsum_le.trans_lt (mul_lt_mul_of_pos_right hcoeff_sum (sq_pos_of_pos hn_pos))
  obtain ⟨r, hr1, hrn, hr_ed⟩ := exists_turanGraph_isoEditDist_le_balancedClusterEditDist_compl G
  have hfar_r := (isEpsFarFromEveryTuran_iff.mp hfar) r hr1 hrn
  rw [isEpsFarFrom_iff] at hfar_r
  have hr_ed_real : (isoEditDist G (SimpleGraph.turanGraph n r)
      (Fintype.card_fin n).symm : ℝ) ≤ (balancedClusterEditDist Gᶜ : ℝ) := by
    exact_mod_cast hr_ed
  linarith

/-- **Positive discrepancy of graphs far from Turán graphs**: for every `ε > 0`, there exists a
constant `c > 0` such that any finite simple graph `G` on `n` vertices that is `ε`-far from every
Turán graph has positive discrepancy `G.positiveDiscrepancy ≥ c * n ^ (5 / 4)`. -/
theorem exists_pos_positiveDiscrepancy_ge_of_isEpsFarFromEveryTuran.{u}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsEpsFarFromEveryTuran G ε →
        c * (Fintype.card V : ℝ) ^ (5 / 4 : ℝ) ≤ G.positiveDiscrepancy := by
  by_cases hε_ge : 1 / 4 ≤ ε
  · refine ⟨1, one_pos, fun {V} _ G _ hfar ↦ ?_⟩
    by_cases hne : Nonempty V
    · exact False.elim (not_le_of_gt (eps_lt_one_fourth_of_isEpsFarFromEveryTuran hfar) hε_ge)
    · have : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      rw [this, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
      exact G.positiveDiscrepancy_nonneg
  · push Not at hε_ge
    let ρ : ℝ := ε ^ 2 / 100
    let η : ℝ := ρ / 4
    let a_η : ℝ := η ^ 4 / (4 * 10 ^ 9)
    let c₀ : ℝ := η * a_η / (16 * Real.pi)
    have hρ_pos : 0 < ρ := by positivity
    have hη_pos : 0 < η := by positivity
    have hη_lt1 : η < 1 := by
      dsimp only [η, ρ]
      nlinarith
    have ha_pos : 0 < a_η := by positivity
    have hc₀_pos : 0 < c₀ := by
      have : 0 < Real.pi := Real.pi_pos
      positivity
    obtain ⟨N_η, hNη_ge2, hStr⟩ := exists_card_threshold_clusterEditDist_le.{u} hη_pos hη_lt1
    let th1 : ℝ := 2 * (N_η : ℝ)
    let th2 : ℝ := ρ⁻¹
    let th3 : ℝ := (4 / a_η) ^ 4
    let th4 : ℝ := (4 * (2 : ℝ) ^ (2 / 3 : ℝ) * √(Real.pi * c₀)) ^ 24
    let th5 : ℝ := (2 * √(2 * c₀) / ρ) ^ (8 / 3 : ℝ)
    let N_ε : ℕ := ⌈max th1 (max th2 (max th3 (max th4 th5)))⌉₊
    have hNε_ge_th1 : th1 ≤ (N_ε : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    have hNε_ge_th2 : th2 ≤ (N_ε : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_ceil _))
    have hNε_ge_th3 : th3 ≤ (N_ε : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_ceil _)))
    have hNε_ge_th4 : th4 ≤ (N_ε : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_ceil _))))
    have hNε_ge_th5 : th5 ≤ (N_ε : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_ceil _))))
    have hNε_pos : 1 ≤ N_ε := by
      have hth1 : (1 : ℝ) ≤ th1 := by
        dsimp only [th1]
        have : (2 : ℝ) ≤ (N_η : ℝ) := by exact_mod_cast hNη_ge2
        linarith
      exact_mod_cast hth1.trans hNε_ge_th1
    let c : ℝ := min c₀ ((N_ε : ℝ) ^ (-13 / 4 : ℝ))
    have hc_pos : 0 < c := by
      have hNε_R : (0 : ℝ) < N_ε := Nat.cast_pos.mpr hNε_pos
      exact lt_min hc₀_pos (Real.rpow_pos_of_pos hNε_R _)
    refine ⟨c, hc_pos, fun {V} _ G _ hfar ↦ ?_⟩
    by_cases hne : Nonempty V
    swap
    · have : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      rw [this, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
      exact G.positiveDiscrepancy_nonneg
    have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_isEpsFarFromEveryTuran hε hfar
    have hed_pos : 0 < #G.edgeFinset := card_edgeFinset_pos_of_isEpsFarFromEveryTuran hε hfar
    have hed_lt : #G.edgeFinset < (Fintype.card V).choose 2 :=
      card_edgeFinset_lt_choose_two_of_isEpsFarFromEveryTuran hε hfar
    let n : ℕ := Fintype.card V
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    by_cases hn_lt : n < N_ε
    · have hsmall := small_order_positiveDiscrepancy_ge G hNε_pos (by omega) hn_lt hed_pos hed_lt
      have hmin : c ≤ (N_ε : ℝ) ^ (-13 / 4 : ℝ) := min_le_right _ _
      exact (mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hn_pos.le _)).trans hsmall
    · have hn_ge_Nε : N_ε ≤ n := not_lt.mp hn_lt
      have hn_ge_NεR : (N_ε : ℝ) ≤ n := by exact_mod_cast hn_ge_Nε
      suffices hD_ge : c₀ * (n : ℝ) ^ (5 / 4 : ℝ) ≤ G.positiveDiscrepancy by
        have hmin : c ≤ c₀ := min_le_left _ _
        exact (mul_le_mul_of_nonneg_right hmin (Real.rpow_nonneg hn_pos.le _)).trans hD_ge
      by_contra! hD_lt
      classical
      obtain ⟨y, R, hy_nn, hR_psd, hcert_psd, hR_diag, hyR_bound⟩ :=
        exists_diag_posSemidef_certificate G
      let A : Matrix V V ℝ := Gᶜ.adjMatrix ℝ
      let p : ℝ := G.globalEdgeDensity
      have hp1 : p ≤ 1 := G.globalEdgeDensity_le_one
      have hM_eq : discrepancyMatrix G =
          (1 - p) • (SimpleGraph.allOnesMatrix V ℝ - (1 : Matrix V V ℝ)) - A := by
        ext u v
        by_cases huv : u = v
        · subst huv
          simp [A]
        · by_cases hadj : G.Adj u v
          · simp [discrepancyMatrix_def, A, p, Matrix.one_apply_ne huv, SimpleGraph.adjMatrix_apply,
              SimpleGraph.compl_adj, hadj]
          · simp [discrepancyMatrix_def, A, p, Matrix.one_apply_ne huv, SimpleGraph.adjMatrix_apply,
              SimpleGraph.compl_adj, hadj, huv]
      have hARY_psd : (A + R + Matrix.diagonal y + (1 - p) • (1 : Matrix V V ℝ)).PosSemidef := by
        have hid : A + R + Matrix.diagonal y + (1 - p) • (1 : Matrix V V ℝ) =
            (Matrix.diagonal y - discrepancyMatrix G + R) +
              (1 - p) • SimpleGraph.allOnesMatrix V ℝ := by
          rw [hM_eq]
          ext u v
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            SimpleGraph.allOnesMatrix_apply]
          ring
        rw [hid]
        exact hcert_psd.add (posSemidef_allOnesMatrix.smul (sub_nonneg.mpr hp1))
      let t₀ : ℝ := a_η * (n : ℝ) ^ (1 / 4 : ℝ) / 4
      have ht₀_pos : 0 < t₀ := by positivity
      let W : Finset V := Finset.univ.filter fun v ↦ t₀ < y v
      let U : Finset V := Finset.univ \ W
      have hy_sum_le : ∑ v : V, y v ≤ 4 * Real.pi * G.positiveDiscrepancy := by
        have hR_nn : 0 ≤ (1 / 4 : ℝ) * PaperLib.Matrix.frobNorm R ^ 2 := by positivity
        linarith
      have hW_lt : (#W : ℝ) < η * (n : ℝ) := by
        have hsum_W : (#W : ℝ) * t₀ ≤ ∑ v : V, y v := by
          calc (#W : ℝ) * t₀ = ∑ _ ∈ W, t₀ := by simp
            _ ≤ ∑ v ∈ W, y v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2.le
            _ ≤ ∑ v : V, y v := Finset.sum_le_univ_sum_of_nonneg hy_nn
        have h16pi_lt : (#W : ℝ) * t₀ < 4 * Real.pi * (c₀ * (n : ℝ) ^ (5 / 4 : ℝ)) := by
          have hpi : 0 < Real.pi := Real.pi_pos
          nlinarith
        have hrhs : 4 * Real.pi * (c₀ * (n : ℝ) ^ (5 / 4 : ℝ)) = (η * (n : ℝ)) * t₀ := by
          have hn54 : (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]
            norm_num
          rw [hn54]
          dsimp only [c₀, t₀]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]
          ring
        rw [hrhs] at h16pi_lt
        exact lt_of_mul_lt_mul_right h16pi_lt ht₀_pos.le
      have hU_card_real : (1 - η) * (n : ℝ) < (#U : ℝ) := by
        have hU_eq : #U = n - #W := by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have hW_le_n : #W ≤ n := (Finset.card_le_univ W).trans_eq Finset.card_univ
        have hU_real : (#U : ℝ) = (n : ℝ) - (#W : ℝ) := by rw [hU_eq, Nat.cast_sub hW_le_n]
        linarith
      have hη_le_half : η ≤ 1 / 2 := by
        dsimp only [η, ρ]
        nlinarith
      have hU_ge_half : (n : ℝ) / 2 ≤ (#U : ℝ) := by
        have h1 : (n : ℝ) / 2 ≤ (1 - η) * (n : ℝ) := by nlinarith [hn_pos, hη_le_half]
        exact h1.trans hU_card_real.le
      have hU_ge_Nη : N_η ≤ #U := by
        have h1 : (N_η : ℝ) ≤ (n : ℝ) / 2 := by
          have := hNε_ge_th1.trans hn_ge_NεR
          dsimp only [th1] at this
          linarith
        have h2 : (N_η : ℝ) ≤ (#U : ℝ) := h1.trans hU_ge_half
        exact_mod_cast h2
      have hU_pos : (0 : ℝ) < (#U : ℝ) := by linarith
      let GU : SimpleGraph ↥(U : Set V) := Gᶜ.induce (U : Set V)
      let RU : Matrix ↥(U : Set V) ↥(U : Set V) ℝ :=
        R.submatrix (Subtype.val : ↥(U : Set V) → V) Subtype.val
      have hm_eq : Fintype.card ↥(U : Set V) = #U := Fintype.card_coe U
      have hRU_psd : RU.PosSemidef := hR_psd.submatrix Subtype.val
      have hRU_diag : ∀ u : ↥(U : Set V), RU u u ≤ 2 := fun u ↦ hR_diag u.1
      have hR_sq :
          PaperLib.Matrix.frobNorm R ^ 2 ≤ 16 * Real.pi * (c₀ * (n : ℝ) ^ (5 / 4 : ℝ)) := by
        have hy_sum_nn : 0 ≤ ∑ v : V, y v := Finset.sum_nonneg fun v _ ↦ hy_nn v
        have hR_sq1 : PaperLib.Matrix.frobNorm R ^ 2 ≤ 16 * Real.pi * G.positiveDiscrepancy := by
          linarith
        exact hR_sq1.trans (mul_le_mul_of_nonneg_left hD_lt.le (by positivity))
      have hRU_frob : PaperLib.Matrix.frobNorm RU ≤ (Fintype.card ↥(U : Set V) : ℝ) ^ (2 / 3 : ℝ) :=
        frobNorm_submatrix_le_two_thirds R U hc₀_pos hn_pos hR_sq (hNε_ge_th4.trans hn_ge_NεR)
          hU_ge_half
      have hU_spec : ∀ v : V, v ∈ U → y v ≤ t₀ := by
        intro v hv
        have hvW : v ∉ W := (Finset.mem_sdiff.mp hv).2
        by_contra hgt
        push Not at hgt
        exact hvW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have hU_nonempty : Nonempty ↥(U : Set V) :=
        Fintype.card_pos_iff.mp (by rw [hm_eq]; exact Nat.lt_of_lt_of_le (by omega) hU_ge_Nη)
      have hlam_GU : -(η ^ 4 / (4 * 10 ^ 9)) * (Fintype.card ↥(U : Set V) : ℝ) ^ (1 / 4 : ℝ) ≤
          leastEigenvalue (GU.adjMatrix ℝ + RU) := by
        have ha_eq : η ^ 4 / (4 * 10 ^ 9) = a_η := rfl
        rw [ha_eq]
        exact induce_compl_leastEigenvalue_ge G hR_psd hARY_psd ha_pos U hU_spec hn_pos hU_ge_half
          hU_nonempty (hNε_ge_th3.trans hn_ge_NεR)
      have hed_GU : (clusterEditDist GU : ℝ) ≤ η * (#U : ℝ) ^ 2 := by
        have h := hStr GU RU (hm_eq ▸ hU_ge_Nη) hRU_psd hRU_diag hRU_frob hlam_GU
        rwa [hm_eq] at h
      have hed_Gc_nat := clusterEditDist_le_sub_card_mul_add_induce Gᶜ U
      have hU_sdiff_eq : Fintype.card V - #U = #W := by
        have hW_le : #W ≤ Fintype.card V := (Finset.card_le_univ W).trans_eq Finset.card_univ
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        omega
      have hed_Gc_real : (clusterEditDist Gᶜ : ℝ) ≤ (ρ / 2) * (n : ℝ) ^ 2 := by
        have hed_cast : (clusterEditDist Gᶜ : ℝ) ≤
            (#W : ℝ) * (n : ℝ) + (clusterEditDist GU : ℝ) := by
          have hnat := hed_Gc_nat
          rw [hU_sdiff_eq] at hnat
          exact_mod_cast hnat
        have hU_le_n : (#U : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (Finset.card_le_univ U).trans_eq Finset.card_univ
        calc (clusterEditDist Gᶜ : ℝ)
            ≤ (#W : ℝ) * (n : ℝ) + (clusterEditDist GU : ℝ) := hed_cast
          _ ≤ (η * (n : ℝ)) * (n : ℝ) + η * (#U : ℝ) ^ 2 := by
              have := mul_le_mul_of_nonneg_right hW_lt.le hn_pos.le
              linarith
          _ ≤ (η * (n : ℝ)) * (n : ℝ) + η * (n : ℝ) ^ 2 := by
              have hsq : (#U : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
                pow_le_pow_left₀ hU_pos.le hU_le_n 2
              nlinarith
          _ = 2 * η * (n : ℝ) ^ 2 := by ring
          _ = (ρ / 2) * (n : ℝ) ^ 2 := by dsimp only [η]; ring
      exact compl_degree_dev_and_balance_contradiction G hε hε_ge hc₀_pos hfar hcard3 hD_lt
        (hNε_ge_th2.trans hn_ge_NεR) (hNε_ge_th5.trans hn_ge_NεR) hed_Gc_real

/-! ### 3. Second Eigenvalue Bound for Regular Graphs (Corollary 1.3) -/

/-- **Second eigenvalue of regular graphs far from Turán graphs**: for every `ε > 0`, there
exists `c' > 0` such that every `d`-regular finite simple graph `G` on `n` vertices that is
`ε`-far from every Turán graph satisfies `c' * n ^ (1 / 4) ≤ graphSecondEigenvalue G`. -/
theorem exists_pos_graphSecondEigenvalue_ge_of_isEpsFarFromEveryTuran.{u}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : ℝ, 0 < c' ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        G.IsRegularOfDegree d →
        IsEpsFarFromEveryTuran G ε →
        c' * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) ≤ graphSecondEigenvalue G := by
  obtain ⟨c, hc_pos, hdisc⟩ := exists_pos_positiveDiscrepancy_ge_of_isEpsFarFromEveryTuran.{u} hε
  let c' : ℝ := (8 - 4 * √2) * c
  have hrt2_lt2 : √2 < 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hc'_pos : 0 < c' := by
    have : 0 < 8 - 4 * √2 := by linarith
    exact mul_pos this hc_pos
  refine ⟨c', hc'_pos, fun {V} _ G _ {d} hreg hfar ↦ ?_⟩
  by_cases hne : Nonempty V
  swap
  · classical
    have h0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    rw [h0, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero, graphSecondEigenvalue_def,
      secondEigenvalue_def]
    simp [h0]
  have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_isEpsFarFromEveryTuran hε hfar
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnot_clq : ¬ IsUnionOfCliques Gᶜ := by
    intro hclq
    classical
    have hbal : IsBalancedUnionOfCliques Gᶜ := by
      rw [isBalancedUnionOfCliques_iff]
      refine ⟨hclq, fun C₁ C₂ ↦ ?_⟩
      induction C₁ using SimpleGraph.ConnectedComponent.ind with | h u =>
      induction C₂ using SimpleGraph.ConnectedComponent.ind with | h v =>
      have hu := hclq.degree_add_one_eq_card_supp u
      have hv := hclq.degree_add_one_eq_card_supp v
      have hc1 : Gᶜ.degree u = n - 1 - d := by
        rw [SimpleGraph.degree_compl, hreg u]
      have hc2 : Gᶜ.degree v = n - 1 - d := by
        rw [SimpleGraph.degree_compl, hreg v]
      rw [hc1] at hu
      rw [hc2] at hv
      have heq : Nat.card (Gᶜ.connectedComponentMk u).supp =
          Nat.card (Gᶜ.connectedComponentMk v).supp := hu.symm.trans hv
      rw [heq, sub_self, abs_zero]
      exact zero_le_one
    obtain ⟨r, hr1, hrn, ⟨φ⟩⟩ := exists_iso_turanGraph_of_isBalancedUnionOfCliques_compl hbal
    have hisoG : Nonempty (G ≃g SimpleGraph.turanGraph n r) := by
      let φ' : G ≃g SimpleGraph.turanGraph n r :=
        { toEquiv := φ.toEquiv
          map_rel_iff' := by
            intro u v
            have h := φ.map_rel_iff (a := u) (b := v)
            simpa [SimpleGraph.compl_adj] using h }
      exact ⟨φ'⟩
    have hfar_r := (isEpsFarFromEveryTuran_iff.mp hfar) r hr1 hrn
    rw [isEpsFarFrom_iff] at hfar_r
    have hed0 : isoEditDist G (SimpleGraph.turanGraph n r) (Fintype.card_fin n).symm = 0 :=
      isoEditDist_eq_zero_iff.mpr hisoG
    rw [hed0, Nat.cast_zero] at hfar_r
    have : 0 < ε * (n : ℝ) ^ 2 := by positivity
    linarith
  have hD_lo := hdisc G hfar
  have hD_hi := regular_positiveDiscrepancy_le_of_not_isUnionOfCliques_compl G (by omega) hreg
    hnot_clq
  have hcomb : c * (n : ℝ) ^ (5 / 4 : ℝ) ≤
      ((2 + √2) / 8) * (n : ℝ) * graphSecondEigenvalue G := hD_lo.trans hD_hi
  have hn54 : (n : ℝ) ^ (5 / 4 : ℝ) = (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]
    norm_num
  rw [hn54] at hcomb
  have hcancel : c * (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 + √2) / 8) * graphSecondEigenvalue G := by
    have : (c * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ≤
        (((2 + √2) / 8) * graphSecondEigenvalue G) * (n : ℝ) := by linarith
    exact le_of_mul_le_mul_right this hn_pos
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul_id : (8 - 4 * √2) * ((2 + √2) / 8) = 1 := by nlinarith [hsq2]
  have h8_nn : 0 ≤ (8 - 4 * √2 : ℝ) := by linarith
  calc c' * (n : ℝ) ^ (1 / 4 : ℝ)
      = (8 - 4 * √2) * (c * (n : ℝ) ^ (1 / 4 : ℝ)) := by dsimp only [c']; ring
    _ ≤ (8 - 4 * √2) * (((2 + √2) / 8) * graphSecondEigenvalue G) :=
        mul_le_mul_of_nonneg_left hcancel h8_nn
    _ = ((8 - 4 * √2) * ((2 + √2) / 8)) * graphSecondEigenvalue G := by ring
    _ = graphSecondEigenvalue G := by rw [hmul_id, one_mul]

/-! ### 4. Affirmative Resolution of Conjectures 1 and 2 -/

/-- **Räty–Sudakov–Tomon Conjecture 8.1**: for every `ε > 0`, there exists `c > 0` such that
every `n`-vertex graph `G` that is `ε`-far from every Turán graph has
`G.positiveDiscrepancy ≥ c * n ^ (5 / 4)`. -/
def RatySudakovTomonPositiveDiscrepancyFarFromTuranConjecture.{u} : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsEpsFarFromEveryTuran G ε →
        c * (Fintype.card V : ℝ) ^ (5 / 4 : ℝ) ≤ G.positiveDiscrepancy

theorem raty_sudakov_tomon_positiveDiscrepancy_farFromTuran_def.{u} :
    RatySudakovTomonPositiveDiscrepancyFarFromTuranConjecture.{u} ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ c : ℝ, 0 < c ∧
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            IsEpsFarFromEveryTuran G ε →
            c * (Fintype.card V : ℝ) ^ (5 / 4 : ℝ) ≤ G.positiveDiscrepancy :=
  Iff.rfl

/-- Unconditional proof of `RatySudakovTomonPositiveDiscrepancyFarFromTuranConjecture` under
standard Lean axioms. -/
theorem raty_sudakov_tomon_conjecture_one.{u} :
    RatySudakovTomonPositiveDiscrepancyFarFromTuranConjecture.{u} :=
  fun _ hε ↦ exists_pos_positiveDiscrepancy_ge_of_isEpsFarFromEveryTuran.{u} hε

/-- **Räty–Sudakov–Tomon Conjecture 8.2**: for every `ε > 0`, there exists `c > 0` such that
every regular `n`-vertex graph `G` that is `ε`-far from every Turán graph has
`graphSecondEigenvalue G ≥ c * n ^ (1 / 4)`. -/
def RatySudakovTomonSecondEigenvalueFarFromTuranConjecture.{u} : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        G.IsRegularOfDegree d →
        IsEpsFarFromEveryTuran G ε →
        c * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) ≤ graphSecondEigenvalue G

theorem raty_sudakov_tomon_secondEigenvalue_farFromTuran_def.{u} :
    RatySudakovTomonSecondEigenvalueFarFromTuranConjecture.{u} ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ c : ℝ, 0 < c ∧
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
            G.IsRegularOfDegree d →
            IsEpsFarFromEveryTuran G ε →
            c * (Fintype.card V : ℝ) ^ (1 / 4 : ℝ) ≤ graphSecondEigenvalue G :=
  Iff.rfl

/-- Unconditional proof of `RatySudakovTomonSecondEigenvalueFarFromTuranConjecture` under
standard Lean axioms. -/
theorem raty_sudakov_tomon_conjecture_two.{u} :
    RatySudakovTomonSecondEigenvalueFarFromTuranConjecture.{u} :=
  fun _ hε ↦ exists_pos_graphSecondEigenvalue_ge_of_isEpsFarFromEveryTuran.{u} hε

/-! ### 5. Joint-Hypotheses Witness on the 5-Cycle $C_5$ -/

/-- Non-vacuity check: the 5-cycle `SimpleGraph.cycleGraph 5` is a `2`-regular graph that is
`(1 / 25)`-far from every Turán graph on `5` vertices (not isomorphic to any `T_r(5)` for
`1 ≤ r ≤ 5`), jointly satisfying the regularity and Turán-farness hypotheses. -/
theorem joint_hypotheses_witness_cycle5 :
    (SimpleGraph.cycleGraph 5).IsRegularOfDegree 2 ∧
      IsEpsFarFromEveryTuran (SimpleGraph.cycleGraph 5) (1 / 25 : ℝ) := by
  constructor
  · intro v
    have hneigh : (SimpleGraph.cycleGraph 5).neighborFinset v = {v + 1, v - 1} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.cycleGraph_adj]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      fin_cases v <;> fin_cases w <;> decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hneigh, Finset.card_pair]
    fin_cases v <;> decide
  · rw [isEpsFarFromEveryTuran_iff]
    intro r _hr1 _hr5
    rw [isEpsFarFrom_iff]
    change (1 / 25 : ℝ) * (Fintype.card (Fin 5) : ℝ) ^ 2 ≤
      (isoEditDist (SimpleGraph.cycleGraph 5) (SimpleGraph.turanGraph 5 r)
        (Fintype.card_fin 5).symm : ℝ)
    have hpos : 1 ≤ isoEditDist (SimpleGraph.cycleGraph 5) (SimpleGraph.turanGraph 5 r)
        (Fintype.card_fin 5).symm := by
      by_contra! hlt
      have h0 : isoEditDist (SimpleGraph.cycleGraph 5) (SimpleGraph.turanGraph 5 r)
          (Fintype.card_fin 5).symm = 0 := by omega
      obtain ⟨e⟩ := isoEditDist_eq_zero_iff.mp h0
      have hT_clq : IsUnionOfCliques (SimpleGraph.turanGraph 5 r)ᶜ := by
        rw [isUnionOfCliques_iff]
        intro u v w huv hvw huw
        rw [SimpleGraph.compl_adj, SimpleGraph.turanGraph_adj] at huv hvw ⊢
        have hmod1 : u.1 % r = v.1 % r := by
          by_contra hne
          exact huv.2 hne
        have hmod2 : v.1 % r = w.1 % r := by
          by_contra hne
          exact hvw.2 hne
        exact ⟨huw, fun h ↦ h (hmod1.trans hmod2)⟩
      have he_compl : (SimpleGraph.cycleGraph 5)ᶜ ≃g (SimpleGraph.turanGraph 5 r)ᶜ :=
        { toEquiv := e.toEquiv
          map_rel_iff' := fun {u v} ↦ by
            have h := e.map_rel_iff (a := u) (b := v)
            change (SimpleGraph.turanGraph 5 r)ᶜ.Adj (e u) (e v) ↔
              (SimpleGraph.cycleGraph 5)ᶜ.Adj u v
            rw [SimpleGraph.compl_adj, SimpleGraph.compl_adj, h, e.injective.ne_iff] }
      have hC_clq : IsUnionOfCliques (SimpleGraph.cycleGraph 5)ᶜ :=
        (Iso.isUnionOfCliques_iff he_compl).mpr hT_clq
      have h02 : (SimpleGraph.cycleGraph 5)ᶜ.Adj 0 2 := by
        rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj]
        decide
      have h24 : (SimpleGraph.cycleGraph 5)ᶜ.Adj 2 4 := by
        rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj]
        decide
      have h04 : (SimpleGraph.cycleGraph 5)ᶜ.Adj 0 4 :=
        (isUnionOfCliques_iff.mp hC_clq) h02 h24 (by decide)
      rw [SimpleGraph.compl_adj, SimpleGraph.cycleGraph_adj] at h04
      exact h04.2 (Or.inl (by decide))
    have h1_real : (1 : ℝ) ≤ (isoEditDist (SimpleGraph.cycleGraph 5)
        (SimpleGraph.turanGraph 5 r) (Fintype.card_fin 5).symm : ℝ) := by
      exact_mod_cast hpos
    have hcard_eval : (1 / 25 : ℝ) * (Fintype.card (Fin 5) : ℝ) ^ 2 = 1 := by
      rw [Fintype.card_fin]
      norm_num
    linarith [h1_real, hcard_eval]

end Papers.arxiv_2610_02681
