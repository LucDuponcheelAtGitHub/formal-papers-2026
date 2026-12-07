module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Linear maps in
   $\mathcal{L}(\ell_{\MakeLowercase{p}},\mathcal{Y}) $ preserving parallel and TEA pairs",
   arXiv:2606.03281, https://arxiv.org/abs/2606.03281. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.ParallelPairs
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Shared Rank, Sequence-Space, and $\ell_1$-Preserver Lemmas for `arXiv:2606.03281v1`

This module provides shared rank-one factorization and kernel existence helpers, standard
coordinate basis decompositions on finite and infinite $\ell_p$ and $c_0$ spaces, and the
characterizations of TEA and parallel pair preservers in $\mathcal{L}(\ell_1^n, \ell_1^m)$ and
$\mathcal{L}(\ell_1^n, \ell_1)$ (Theorem 2.8, Theorem 2.9) for the formalization of
Arpita Mal, *Linear maps in $\mathcal{L}(\ell_p, \mathcal{Y})$ preserving parallel and TEA pairs*
(`arXiv:2606.03281v1`).

## Main declarations

* `Papers.arxiv_2606_03281.rank_le_one_iff_exists_strongDual_smul`: rank-at-most-one continuous
  linear maps factor through a continuous linear functional.
* `Papers.arxiv_2606_03281.ker_ne_bot_of_rank_le_one`: any rank-at-most-one operator on a space
  of rank greater than `1` has nontrivial kernel.
* `Papers.arxiv_2606_03281.l1Fin_preservesTEAPairs_iff`,
  `Papers.arxiv_2606_03281.l1Fin_preservesParallelPairs_iff`: characterization of TEA and
  parallel pair preservers in $\mathcal{L}(\ell_1^n, \ell_1^m)$ (Theorem 2.8).
* `Papers.arxiv_2606_03281.l1Fin_to_l1_preservesTEAPairs_iff`,
  `Papers.arxiv_2606_03281.l1Fin_to_l1_preservesParallelPairs_iff`: characterization of TEA and
  parallel pair preservers in $\mathcal{L}(\ell_1^n, \ell_1)$ (Theorem 2.9).

## Source correspondence

- Lemma 1.1: re-exported from `NormedSpace.rank_le_one_of_forall_isParallelPair_of_smooth`.
- Theorem 2.8: `l1Fin_preservesTEAPairs_iff`, `l1Fin_preservesParallelPairs_iff`.
- Theorem 2.9: `l1Fin_to_l1_preservesTEAPairs_iff`,
  `l1Fin_to_l1_preservesParallelPairs_iff`.
-/

public section

open Filter NormedSpace Set
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2606_03281

/-! ### Rank-one factorization, kernel non-triviality, and sequence-space rank bounds -/

section RankHelpers

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map `T : E →L[𝕜] F` has `T.toLinearMap.rank ≤ 1` if and only if it
factors as `T x = f x • z` for some `f : StrongDual 𝕜 E` and `z : F`. -/
theorem rank_le_one_iff_exists_strongDual_smul {T : E →L[𝕜] F} :
    T.toLinearMap.rank ≤ 1 ↔ ∃ (f : StrongDual 𝕜 E) (z : F), ∀ x, T x = f x • z := by
  constructor
  · intro hrank
    by_cases hzero : T = 0
    · refine ⟨0, 0, fun x ↦ ?_⟩
      simp [hzero]
    have hne : ∃ x₀ : E, T x₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hzero (ContinuousLinearMap.ext h)
    obtain ⟨x₀, hx₀⟩ := hne
    let z : F := T x₀
    have hz_ne : z ≠ 0 := hx₀
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    obtain ⟨φ, _, hφz⟩ := exists_dual_vector 𝕜 z (norm_ne_zero_iff.mpr hz_ne)
    let f : StrongDual 𝕜 E := (((‖z‖ : ℝ)⁻¹ : ℝ) : 𝕜) • φ.comp T
    refine ⟨f, z, fun x ↦ ?_⟩
    have hdep : ¬ LinearIndependent 𝕜 ![T x, z] := by
      intro hli
      let v : Fin 2 → LinearMap.range T.toLinearMap := fun i ↦
        ⟨![T x, z] i, by fin_cases i <;> exact ⟨_, rfl⟩⟩
      have hcomp :
          LinearIndependent 𝕜 (Submodule.subtype (LinearMap.range T.toLinearMap) ∘ v) := by
        convert hli using 1
        ext i
        fin_cases i <;> rfl
      have hsub := hcomp.of_comp (Submodule.subtype (LinearMap.range T.toLinearMap))
      have hle : (2 : Cardinal) ≤ Module.rank 𝕜 (LinearMap.range T.toLinearMap) := by
        simpa using hsub.cardinal_lift_le_rank
      have hlt : (1 : Cardinal) < (2 : Cardinal) := by norm_num
      exact not_le_of_gt (hlt.trans_le hle) hrank
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨g, hg0, i, hi⟩ := hdep
    have hsum : g 0 • T x + g 1 • z = 0 := by simpa [Fin.sum_univ_two] using hg0
    have hg0_ne : g 0 ≠ 0 := by
      intro hg0z
      rw [hg0z, zero_smul, zero_add] at hsum
      have hg1z : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hz_ne
      fin_cases i
      · exact hi hg0z
      · exact hi hg1z
    have hTx : T x = (- (g 1 / g 0)) • z := by
      have h1 : g 0 • T x = (-g 1) • z := by
        simpa [neg_smul] using eq_neg_of_add_eq_zero_left hsum
      have h2 := congrArg ((g 0)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hg0_ne, one_smul, smul_smul, mul_neg, inv_mul_eq_div] at h2
      exact h2
    have hcoeff : f x = - (g 1 / g 0) := by
      dsimp [f]
      rw [smul_apply, ContinuousLinearMap.comp_apply, hTx, map_smul,
        smul_eq_mul, hφz, smul_eq_mul, mul_left_comm, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ hz_pos.ne', RCLike.ofReal_one, mul_one]
    rw [hcoeff, hTx]
  · rintro ⟨f, z, hT⟩
    by_cases hf : f = 0
    · refine rank_le_one 0 fun w ↦ ⟨0, Subtype.ext ?_⟩
      obtain ⟨x, hx⟩ := w.2
      simp [← hx, hT, hf]
    · obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hf
      simp only [zero_apply] at hx₀
      refine rank_le_one (⟨z, (f x₀)⁻¹ • x₀, by
        change T ((f x₀)⁻¹ • x₀) = z
        rw [map_smul, hT, smul_smul, inv_mul_cancel₀ hx₀, one_smul]⟩ :
        LinearMap.range T.toLinearMap) fun w ↦ ?_
      obtain ⟨x, hx⟩ := w.2
      refine ⟨f x, Subtype.ext ?_⟩
      simpa [← hx] using (hT x).symm

/-- Equivalence between `rank T = 1` and `T ≠ 0 ∧ rank T ≤ 1`. -/
theorem rank_eq_one_iff {T : E →L[𝕜] F} :
    T.toLinearMap.rank = 1 ↔ T ≠ 0 ∧ T.toLinearMap.rank ≤ 1 := by
  constructor
  · intro h
    refine ⟨?_, h.le⟩
    intro h0
    rw [h0] at h
    simp at h
  · rintro ⟨hne, hle⟩
    refine le_antisymm hle ?_
    have hne_lm : T.toLinearMap ≠ 0 :=
      fun h ↦ hne (ContinuousLinearMap.ext (LinearMap.congr_fun h))
    have hrange_ne : LinearMap.range T.toLinearMap ≠ ⊥ := by
      simpa [LinearMap.range_eq_bot] using hne_lm
    have hnt : Nontrivial (LinearMap.range T.toLinearMap) :=
      Submodule.nontrivial_iff_ne_bot.mpr hrange_ne
    obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.range T.toLinearMap)
    have hli : LinearIndependent 𝕜 (fun _ : Fin 1 ↦ v) := linearIndependent_unique_iff.mpr hv
    simpa using hli.cardinal_lift_le_rank

/-- If `1 < Module.rank 𝕜 E` and `T : E →L[𝕜] F` has `rank T ≤ 1`, then `ker T ≠ ⊥`. -/
theorem ker_ne_bot_of_rank_le_one (hdim : 1 < Module.rank 𝕜 E) {T : E →L[𝕜] F}
    (hrank : T.toLinearMap.rank ≤ 1) :
    LinearMap.ker T.toLinearMap ≠ ⊥ := by
  have hnt : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    simp at hdim
  obtain ⟨f, z, hT⟩ := rank_le_one_iff_exists_strongDual_smul.mp hrank
  obtain ⟨u, hu0⟩ := exists_ne (0 : E)
  by_cases hfu : f u = 0
  · intro hbot
    rw [Submodule.eq_bot_iff] at hbot
    refine hu0 (hbot u ?_)
    rw [LinearMap.mem_ker]
    change T u = 0
    rw [hT, hfu, zero_smul]
  · have hnot_top : ¬ (⊤ ≤ Submodule.span 𝕜 ({u} : Set E)) := by
      intro hle
      have hle1 : Module.rank 𝕜 E ≤ 1 := by
        calc
          Module.rank 𝕜 E = Module.rank 𝕜 (⊤ : Submodule 𝕜 E) := (rank_top 𝕜 E).symm
          _ ≤ Module.rank 𝕜 (Submodule.span 𝕜 ({u} : Set E)) := Submodule.rank_mono hle
          _ ≤ 1 := by simpa using rank_span_le (R := 𝕜) ({u} : Set E)
      exact not_le_of_gt hdim hle1
    obtain ⟨v, _, hv_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_top
    let w : E := f v • u - f u • v
    have hw_ker : w ∈ LinearMap.ker T.toLinearMap := by
      rw [LinearMap.mem_ker]
      change T w = 0
      rw [hT, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (f v) (f u),
        sub_self, zero_smul]
    intro hbot
    rw [Submodule.eq_bot_iff] at hbot
    have hw0 := hbot w hw_ker
    have hv_eq : v = (f v / f u) • u := by
      have h1 : f u • v = f v • u := (sub_eq_zero.mp hw0).symm
      have h2 := congrArg ((f u)⁻¹ • ·) h1
      rwa [smul_smul, inv_mul_cancel₀ hfu, one_smul, smul_smul, inv_mul_eq_div] at h2
    exact hv_not (hv_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)))

end RankHelpers

section SpaceRank

/-- Any finite `PiLp` space of dimension at least `2` has rank strictly greater than `1`. -/
theorem rank_piLp_gt_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (p : ℝ≥0∞)
    (hcard : 2 ≤ Fintype.card ι) :
    1 < Module.rank 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let v : Fin 2 → PiLp p (fun _ : ι ↦ 𝕜) :=
    ![(PiLp.single p i (1 : 𝕜) : PiLp p (fun _ : ι ↦ 𝕜)),
      (PiLp.single p j (1 : 𝕜) : PiLp p (fun _ : ι ↦ 𝕜))]
  have hv : LinearIndependent 𝕜 v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hi := congrArg (fun f : PiLp p (fun _ : ι ↦ 𝕜) ↦ f i) hg
    have hj := congrArg (fun f : PiLp p (fun _ : ι ↦ 𝕜) ↦ f j) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, v, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, PiLp.single_eq_of_ne p hij,
      PiLp.single_eq_of_ne p hij.symm, mul_one, mul_zero, add_zero, zero_add,
      PiLp.zero_apply] at hi hj
    fin_cases k
    · exact hi
    · exact hj
  have hle : (2 : Cardinal) ≤ Module.rank 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) := by
    simpa using hv.cardinal_lift_le_rank
  exact lt_of_lt_of_le (by norm_num) hle

/-- Any `lp` sequence space over an infinite index set has rank strictly greater than `1`. -/
theorem rank_lp_gt_one {𝕜 ι : Type*} [RCLike 𝕜] [Infinite ι] (p : ℝ≥0∞) :
    1 < Module.rank 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := by
  classical
  have : Nontrivial ι := inferInstance
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let v : Fin 2 → lp (fun _ : ι ↦ 𝕜) p := ![lp.single p i (1 : 𝕜), lp.single p j (1 : 𝕜)]
  have hv : LinearIndependent 𝕜 v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hi := congrArg (fun f : lp (fun _ : ι ↦ 𝕜) p ↦ f i) hg
    have hj := congrArg (fun f : lp (fun _ : ι ↦ 𝕜) p ↦ f j) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, v, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lp.single_apply_self,
      lp.single_apply_ne p j 1 hij, lp.single_apply_ne p i 1 hij.symm, mul_one, mul_zero,
      add_zero, zero_add, lp.coeFn_zero, Pi.zero_apply] at hi hj
    fin_cases k
    · exact hi
    · exact hj
  have hle : (2 : Cardinal) ≤ Module.rank 𝕜 (lp (fun _ : ι ↦ 𝕜) p) := by
    simpa using hv.cardinal_lift_le_rank
  exact lt_of_lt_of_le (by norm_num) hle

/-- Any discrete `C₀` space over an infinite index set has rank strictly greater than `1`. -/
theorem rank_c0_gt_one {𝕜 ι : Type*} [RCLike 𝕜] [TopologicalSpace ι] [DiscreteTopology ι]
    [Infinite ι] :
    1 < Module.rank 𝕜 C₀(ι, 𝕜) := by
  classical
  have : Nontrivial ι := inferInstance
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let idx : Fin 2 → ι := ![i, j]
  have hidx : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [idx]
  have hv : LinearIndependent 𝕜
      (fun k : Fin 2 ↦ ZeroAtInftyContinuousMap.single (idx k) (1 : 𝕜)) :=
    (ZeroAtInftyContinuousMap.linearIndependent_single_one (R := 𝕜)).comp idx hidx
  have hle : (2 : Cardinal) ≤ Module.rank 𝕜 C₀(ι, 𝕜) := by
    simpa using hv.cardinal_lift_le_rank
  exact lt_of_lt_of_le (by norm_num) hle

end SpaceRank

/-! ### Finite `PiLp` coordinate decompositions -/

section PiLpDecomp

/-- Expansion of `x : PiLp p (fun _ : ι ↦ 𝕜)` in standard coordinate vectors `PiLp.single`. -/
theorem piLp_eq_sum_single {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (p : ℝ≥0∞) (x : PiLp p (fun _ : ι ↦ 𝕜)) :
    x = ∑ i : ι, x i • (PiLp.single p i (1 : 𝕜) : PiLp p (fun _ : ι ↦ 𝕜)) := by
  ext k
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Evaluation of a linear map on `PiLp p (fun _ : ι ↦ 𝕜)` via standard coordinate vectors. -/
theorem piLp_clm_apply_eq_sum {𝕜 ι E : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : ℝ≥0∞) (T : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] E) (x : PiLp p (fun _ : ι ↦ 𝕜)) :
    T x = ∑ i : ι, x i • T (PiLp.single p i (1 : 𝕜)) := by
  conv_lhs => rw [piLp_eq_sum_single p x]
  simp [map_sum, map_smul]

end PiLpDecomp

/-! ### `[LTWW]` characterizations of TEA and parallel pair preservers from `ℓ₁^n` -/

section L1Preservers

private def piLpOneEquivLpOne {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] :
    PiLp 1 (fun _ : κ ↦ 𝕜) ≃ₗᵢ[𝕜] lp (fun _ : κ ↦ 𝕜) 1 where
  toFun x := ⟨fun i ↦ x i, Memℓp.all _⟩
  invFun y := WithLp.toLp 1 (fun i ↦ y i)
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    rw [PiLp.norm_eq_of_L1, lp.norm_eq_tsum_rpow (by simp)]
    simp

private lemma re_star_self_eq_norm_sq {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) :
    RCLike.re (star w * w) = ‖w‖ ^ 2 := by
  rw [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
  ring

private lemma star_self_eq_norm_sq {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) :
    star w * w = ((‖w‖ ^ 2 : ℝ) : 𝕜) := by
  apply RCLike.ext
  · simpa using re_star_self_eq_norm_sq w
  · rw [RCLike.ofReal_im, RCLike.mul_im, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
    ring

private lemma lp_apply_clm_eq_sum {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (T : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] lp (fun _ : κ ↦ 𝕜) 1)
    (x : PiLp 1 (fun _ : ι ↦ 𝕜)) (i : κ) :
    T x i = ∑ j : ι, x j * T (PiLp.single 1 j (1 : 𝕜)) i := by
  rw [piLp_clm_apply_eq_sum 1 T x]
  induction Finset.univ (α := ι) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [ih]

private lemma lp_clm_add_smul_apply {𝕜 ι κ : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] lp (fun _ : κ ↦ 𝕜) 1)
    (u v : PiLp 1 (fun _ : ι ↦ 𝕜)) (c : 𝕜) (i : κ) :
    T (u + c • v) i = T u i + c * T v i := by
  rw [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma lp_clm_add_smul_add_smul_apply {𝕜 ι κ : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] lp (fun _ : κ ↦ 𝕜) 1)
    (u v w : PiLp 1 (fun _ : ι ↦ 𝕜)) (c d : 𝕜) (i : κ) :
    T (u + c • v + d • w) i = T u i + c * T v i + d * T w i := by
  rw [map_add, map_add, map_smul, map_smul, lp.coeFn_add, lp.coeFn_add, lp.coeFn_smul,
    lp.coeFn_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]

private lemma re_star_sub_mul_add {𝕜 : Type*} [RCLike 𝕜] (w z : 𝕜) (ε : ℝ) :
    RCLike.re (star (w - (ε : 𝕜) * z) * (w + (ε : 𝕜) * z)) = ‖w‖ ^ 2 - ε ^ 2 * ‖z‖ ^ 2 := by
  have h1 : star (w - (ε : 𝕜) * z) * (w + (ε : 𝕜) * z) =
      star w * w - ((ε ^ 2 : ℝ) : 𝕜) * (star z * z) +
        (ε : 𝕜) * (star w * z - star z * w) := by
    simp only [map_sub, map_mul, RCLike.star_def, RCLike.conj_ofReal]
    push_cast
    ring
  have him : RCLike.re (star w * z - star z * w) = 0 := by
    have hconj : star (star w * z) = star z * w := by simp [mul_comm]
    rw [map_sub, ← hconj, RCLike.star_def, RCLike.conj_re, sub_self]
  have hmul : RCLike.re ((ε : 𝕜) * (star w * z - star z * w)) = 0 := by
    rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, him, mul_zero]
  have hww : RCLike.re (star w * w) = ‖w‖ ^ 2 := re_star_self_eq_norm_sq w
  have hzz : RCLike.re (star z * z) = ‖z‖ ^ 2 := re_star_self_eq_norm_sq z
  have hezz : RCLike.re (((ε ^ 2 : ℝ) : 𝕜) * (star z * z)) = ε ^ 2 * ‖z‖ ^ 2 := by
    rw [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, hzz]
  rw [h1, map_add, map_sub, hmul, add_zero, hww, hezz]

private lemma re_star_half_add_mul_neg_add {𝕜 : Type*} [RCLike 𝕜] (w z : 𝕜) (M : ℝ) :
    RCLike.re (star (((1 / 2 : ℝ) : 𝕜) * w + (M : 𝕜) * z) * (-w + (M : 𝕜) * z)) =
      M ^ 2 * ‖z‖ ^ 2 - (1 / 2) * ‖w‖ ^ 2 - (1 / 2) * M * RCLike.re (star w * z) := by
  have h1 : star (((1 / 2 : ℝ) : 𝕜) * w + (M : 𝕜) * z) * (-w + (M : 𝕜) * z) =
      ((M ^ 2 : ℝ) : 𝕜) * (star z * z) - (((1 / 2 : ℝ) : 𝕜) * (star w * w)) +
        (((1 / 2 : ℝ) * M : ℝ) : 𝕜) * (star w * z) - ((M : 𝕜) * (star z * w)) := by
    simp only [map_add, map_mul, RCLike.star_def, RCLike.conj_ofReal]
    push_cast
    ring
  have hww : RCLike.re (star w * w) = ‖w‖ ^ 2 := re_star_self_eq_norm_sq w
  have hzz : RCLike.re (star z * z) = ‖z‖ ^ 2 := re_star_self_eq_norm_sq z
  have hsym : RCLike.re (star z * w) = RCLike.re (star w * z) := by
    have hconj : star (star w * z) = star z * w := by simp [mul_comm]
    rw [← hconj, RCLike.star_def, RCLike.conj_re]
  rw [h1]
  simp only [map_sub, map_add, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
    sub_zero, hww, hzz, hsym]
  ring

private lemma isTEAPair_l1_pair_aux {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (j₁ j₂ : ι) (hj : j₁ ≠ j₂) (c : 𝕜) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    IsTEAPair
      ((PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
        ((r₁ : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)))
      ((PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
        ((r₂ : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜))) := by
  rw [PiLp.isTEAPair_one_rclike_iff]
  intro j
  by_cases hj1 : j = j₁
  · subst hj1
    simp [hj]
  · by_cases hj2 : j = j₂
    · subst hj2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_of_ne 1 hj1,
        PiLp.single_eq_same 1, mul_one, zero_add]
      have hlhs : star ((r₁ : 𝕜) * c) * ((r₂ : 𝕜) * c) = ((r₁ * r₂ * ‖c‖ ^ 2 : ℝ) : 𝕜) := by
        calc
          star ((r₁ : 𝕜) * c) * ((r₂ : 𝕜) * c) = ((r₁ * r₂ : ℝ) : 𝕜) * (star c * c) := by
            rw [RCLike.star_def, map_mul, RCLike.conj_ofReal, ← RCLike.star_def]
            push_cast; ring
          _ = ((r₁ * r₂ * ‖c‖ ^ 2 : ℝ) : 𝕜) := by rw [star_self_eq_norm_sq]; push_cast; ring
      have hrhs : ((‖(r₁ : 𝕜) * c‖ * ‖(r₂ : 𝕜) * c‖ : ℝ) : 𝕜) =
          ((r₁ * r₂ * ‖c‖ ^ 2 : ℝ) : 𝕜) := by
        rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hr₁,
          abs_of_nonneg hr₂]
        ring_nf
      rw [hlhs, hrhs]
    · simp [hj1, hj2]

private lemma isTEAPair_l1_triple_aux {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (j₁ j₂ j₃ : ι) (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃) (c : 𝕜) (M : ℝ) :
    IsTEAPair
      ((PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
        (((1 / 2 : ℝ) : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
        (M : 𝕜) • (PiLp.single 1 j₃ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)))
      ((PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
        (((2 : ℝ) : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
        (M : 𝕜) • (PiLp.single 1 j₃ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜))) := by
  rw [PiLp.isTEAPair_one_rclike_iff]
  intro j
  by_cases hj1 : j = j₁
  · subst hj1
    simp [h₁₂, h₁₃]
  · by_cases hj2 : j = j₂
    · subst hj2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_of_ne 1 hj1,
        PiLp.single_eq_same 1, PiLp.single_eq_of_ne 1 h₂₃, mul_one, mul_zero, zero_add, add_zero]
      calc
        star (((1 / 2 : ℝ) : 𝕜) * c) * (((2 : ℝ) : 𝕜) * c) =
            (((1 / 2 : ℝ) * 2 : ℝ) : 𝕜) * (star c * c) := by
          rw [RCLike.star_def, map_mul, RCLike.conj_ofReal, ← RCLike.star_def]
          push_cast; ring
        _ = ((‖c‖ ^ 2 : ℝ) : 𝕜) := by
          rw [star_self_eq_norm_sq]
          norm_num
        _ = ((‖((1 / 2 : ℝ) : 𝕜) * c‖ * ‖((2 : ℝ) : 𝕜) * c‖ : ℝ) : 𝕜) := by
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
          norm_num [sq]
          push_cast; ring
    · by_cases hj3 : j = j₃
      · subst hj3
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_of_ne 1 hj1,
          PiLp.single_eq_of_ne 1 hj2, PiLp.single_eq_same 1, mul_one, mul_zero, zero_add,
          RCLike.star_def, RCLike.conj_ofReal, RCLike.norm_ofReal]
        rw [show |M| * |M| = M * M by rw [← sq, sq_abs, sq], RCLike.ofReal_mul]
      · simp [hj1, hj2, hj3]

private lemma preservesTEAPairs_l1Fin_to_lp_iff {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (T : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] lp (fun _ : κ ↦ 𝕜) 1) :
    PreservesTEAPairs T ↔
      ∀ i : κ, ({j : ι | T (PiLp.single 1 j (1 : 𝕜)) i ≠ 0} : Set ι).Subsingleton := by
  let a : κ → ι → 𝕜 := fun i j ↦ T (PiLp.single 1 j (1 : 𝕜)) i
  rw [preservesTEAPairs_def]
  constructor
  · intro hT i j₁ hj₁ j₂ hj₂
    by_contra hjne
    let c : 𝕜 := - a i j₁ / a i j₂
    let x := (PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
      (((1 / 2 : ℝ) : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜))
    let y := (PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
      (((2 : ℝ) : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜))
    have hxy : IsTEAPair x y := isTEAPair_l1_pair_aux j₁ j₂ hjne c (by norm_num) (by norm_num)
    have hTxy := (lp.isTEAPair_one_rclike_iff.mp (hT x y hxy)) i
    have hTx : T x i = ((1 / 2 : ℝ) : 𝕜) * a i j₁ := by
      dsimp only [x]
      rw [lp_clm_add_smul_apply]
      change a i j₁ + ((1 / 2 : ℝ) : 𝕜) * c * a i j₂ = ((1 / 2 : ℝ) : 𝕜) * a i j₁
      rw [mul_assoc, show c * a i j₂ = -a i j₁ from div_mul_cancel₀ _ hj₂]
      push_cast
      ring
    have hTy : T y i = - a i j₁ := by
      dsimp only [y]
      rw [lp_clm_add_smul_apply]
      change a i j₁ + ((2 : ℝ) : 𝕜) * c * a i j₂ = -a i j₁
      rw [mul_assoc, show c * a i j₂ = -a i j₁ from div_mul_cancel₀ _ hj₂]
      push_cast
      ring
    rw [hTx, hTy] at hTxy
    have hre := congrArg RCLike.re hTxy
    have hlhs : RCLike.re (star (((1 / 2 : ℝ) : 𝕜) * a i j₁) * -a i j₁) =
        -(1 / 2) * ‖a i j₁‖ ^ 2 := by
      have hm : star (((1 / 2 : ℝ) : 𝕜) * a i j₁) * -a i j₁ =
          ((-(1 / 2 : ℝ) : ℝ) : 𝕜) * (star (a i j₁) * a i j₁) := by
        rw [RCLike.star_def, map_mul, RCLike.conj_ofReal, ← RCLike.star_def]
        push_cast; ring
      rw [hm, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
        re_star_self_eq_norm_sq]
    have hrhs : RCLike.re (((‖((1 / 2 : ℝ) : 𝕜) * a i j₁‖ * ‖-a i j₁‖ : ℝ) : 𝕜)) =
        (1 / 2) * ‖a i j₁‖ ^ 2 := by
      rw [RCLike.ofReal_re, norm_neg, norm_mul, RCLike.norm_ofReal]
      norm_num [sq]
      ring
    rw [hlhs, hrhs] at hre
    have ha0 : ‖a i j₁‖ = 0 := by nlinarith
    exact hj₁ (norm_eq_zero.mp ha0)
  · intro hsub x y hxy
    rw [lp.isTEAPair_one_rclike_iff]
    intro i
    have hxy_coord := (PiLp.isTEAPair_one_rclike_iff.mp hxy)
    by_cases hex : ∃ j₀ : ι, a i j₀ ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      have huniq : ∀ j : ι, j ≠ j₀ → a i j = 0 := fun j hj ↦ by
        by_contra hne
        exact hj (hsub i hne hj₀)
      have hTx : T x i = x j₀ * a i j₀ := by
        rw [lp_apply_clm_eq_sum]
        refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ j₀) h)
        rw [show T (PiLp.single 1 j 1) i = a i j from rfl, huniq j hj, mul_zero]
      have hTy : T y i = y j₀ * a i j₀ := by
        rw [lp_apply_clm_eq_sum]
        refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_)
          (fun h ↦ absurd (Finset.mem_univ j₀) h)
        rw [show T (PiLp.single 1 j 1) i = a i j from rfl, huniq j hj, mul_zero]
      rw [hTx, hTy]
      calc
        star (x j₀ * a i j₀) * (y j₀ * a i j₀) =
            (star (a i j₀) * a i j₀) * (star (x j₀) * y j₀) := by simp; ring
        _ = ((‖a i j₀‖ ^ 2 : ℝ) : 𝕜) * ((‖x j₀‖ * ‖y j₀‖ : ℝ) : 𝕜) := by
          rw [star_self_eq_norm_sq, hxy_coord j₀]
        _ = ((‖x j₀ * a i j₀‖ * ‖y j₀ * a i j₀‖ : ℝ) : 𝕜) := by
          rw [norm_mul, norm_mul]
          push_cast
          ring
    · push Not at hex
      have hTx : T x i = 0 := by
        rw [lp_apply_clm_eq_sum]
        exact Finset.sum_eq_zero fun j _ ↦
          by rw [show T (PiLp.single 1 j 1) i = a i j from rfl, hex j, mul_zero]
      have hTy : T y i = 0 := by
        rw [lp_apply_clm_eq_sum]
        exact Finset.sum_eq_zero fun j _ ↦
          by rw [show T (PiLp.single 1 j 1) i = a i j from rfl, hex j, mul_zero]
      simp [hTx, hTy]

private lemma parallel_two_col_proportional_aux {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (T : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] lp (fun _ : κ ↦ 𝕜) 1)
    (hT : PreservesParallelPairs 𝕜 T) {i₀ : κ} {j₁ j₂ : ι} (hjne : j₁ ≠ j₂)
    (hj₁ : T (PiLp.single 1 j₁ (1 : 𝕜)) i₀ ≠ 0) (hj₂ : T (PiLp.single 1 j₂ (1 : 𝕜)) i₀ ≠ 0) :
    ∃ d : 𝕜, T (PiLp.single 1 j₂ (1 : 𝕜)) = d • T (PiLp.single 1 j₁ (1 : 𝕜)) := by
  let a : κ → ι → 𝕜 := fun i j ↦ T (PiLp.single 1 j (1 : 𝕜)) i
  let c : 𝕜 := - a i₀ j₁ / a i₀ j₂
  refine ⟨-c⁻¹, ?_⟩
  have hcol : ∀ i : κ, a i j₁ + c * a i j₂ = 0 := by
    intro i
    let u : 𝕜 := a i j₁
    let v : 𝕜 := c * a i j₂
    have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 → ‖u + v‖ ^ 2 ≤ ε ^ 2 * ‖v‖ ^ 2 := by
      intro ε hε0 hε1
      let x := (PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
        (((1 - ε : ℝ) : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜))
      let y := (PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
        (((1 + ε : ℝ) : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜))
      have hxy : IsTEAPair x y :=
        isTEAPair_l1_pair_aux j₁ j₂ hjne c (sub_nonneg.mpr hε1.le) (by linarith)
      obtain ⟨μ, hμ, hpar⟩ := lp.isParallelPair_one_rclike_iff.mp
        ((preservesParallelPairs_def 𝕜).mp hT x y hxy.isParallelPair)
      have hTx0 : T x i₀ = (ε : 𝕜) * a i₀ j₁ := by
        dsimp only [x]
        rw [lp_clm_add_smul_apply]
        dsimp only [a, c]
        field_simp [show a i₀ j₂ ≠ 0 from hj₂]
        push_cast; ring
      have hTy0 : T y i₀ = -(ε : 𝕜) * a i₀ j₁ := by
        dsimp only [y]
        rw [lp_clm_add_smul_apply]
        dsimp only [a, c]
        field_simp [show a i₀ j₂ ≠ 0 from hj₂]
        push_cast; ring
      have hμ_eq : μ = -1 := by
        have h0 := hpar i₀
        rw [hTx0, hTy0] at h0
        have hpos : ((ε ^ 2 * ‖a i₀ j₁‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
          rw [RCLike.ofReal_ne_zero]
          have hnorm_pos : 0 < ‖a i₀ j₁‖ := norm_pos_iff.mpr hj₁
          positivity
        have hl : μ * (star ((ε : 𝕜) * a i₀ j₁) * (-(ε : 𝕜) * a i₀ j₁)) =
            (-μ) * ((ε ^ 2 * ‖a i₀ j₁‖ ^ 2 : ℝ) : 𝕜) := by
          have h1 : star ((ε : 𝕜) * a i₀ j₁) * (-(ε : 𝕜) * a i₀ j₁) =
              -((ε ^ 2 : ℝ) : 𝕜) * (star (a i₀ j₁) * a i₀ j₁) := by
            rw [RCLike.star_def, map_mul, RCLike.conj_ofReal, ← RCLike.star_def]
            push_cast; ring
          rw [h1, star_self_eq_norm_sq]
          push_cast; ring
        have hr : ((‖(ε : 𝕜) * a i₀ j₁‖ * ‖-(ε : 𝕜) * a i₀ j₁‖ : ℝ) : 𝕜) =
            ((ε ^ 2 * ‖a i₀ j₁‖ ^ 2 : ℝ) : 𝕜) := by
          rw [norm_mul, norm_mul, norm_neg, RCLike.norm_ofReal, abs_of_pos hε0]
          push_cast; ring
        rw [hl, hr] at h0
        have hneg : -μ = 1 := mul_right_cancel₀ hpos (by simpa using h0)
        exact neg_eq_iff_eq_neg.mp hneg
      have hTxi : T x i = (u + v) - (ε : 𝕜) * v := by
        dsimp only [x]
        rw [lp_clm_add_smul_apply]
        dsimp only [u, v]
        push_cast; ring
      have hTyi : T y i = (u + v) + (ε : 𝕜) * v := by
        dsimp only [y]
        rw [lp_clm_add_smul_apply]
        dsimp only [u, v]
        push_cast; ring
      have hi_eq := hpar i
      rw [hμ_eq, hTxi, hTyi, neg_one_mul] at hi_eq
      have hre := congrArg RCLike.re hi_eq
      rw [map_neg, RCLike.ofReal_re, re_star_sub_mul_add] at hre
      have hnonneg : 0 ≤ ‖(u + v) - (ε : 𝕜) * v‖ * ‖(u + v) + (ε : 𝕜) * v‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      linarith
    have huv : u + v = 0 := by
      by_contra huv0
      have hpos : 0 < ‖u + v‖ := norm_pos_iff.mpr huv0
      let ε : ℝ := min (1 / 2) (‖u + v‖ / (2 * (‖v‖ + 1)))
      have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hpos (by positivity))
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hb := hbound ε hε0 hε1
      have hεv : ε * ‖v‖ < ‖u + v‖ := by
        have hle : ε ≤ ‖u + v‖ / (2 * (‖v‖ + 1)) := min_le_right _ _
        calc
          ε * ‖v‖ ≤ (‖u + v‖ / (2 * (‖v‖ + 1))) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = ‖u + v‖ * (‖v‖ / (2 * (‖v‖ + 1))) := by ring
          _ < ‖u + v‖ * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by positivity)).mpr (by linarith [norm_nonneg v])) hpos
          _ = ‖u + v‖ := mul_one _
      have hsq : (ε * ‖v‖) ^ 2 < ‖u + v‖ ^ 2 :=
        sq_lt_sq' (by linarith [mul_nonneg hε0.le (norm_nonneg v)]) hεv
      linarith [show ε ^ 2 * ‖v‖ ^ 2 = (ε * ‖v‖) ^ 2 by ring]
    exact huv
  ext i
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change a i j₂ = (-c⁻¹) * a i j₁
  have hc0 : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero (neg_ne_zero.mpr hj₁) hj₂
  have hci := hcol i
  have h1 : c * a i j₂ = -a i j₁ := eq_neg_of_add_eq_zero_right hci
  calc
    a i j₂ = c⁻¹ * (c * a i j₂) := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    _ = c⁻¹ * (-a i j₁) := by rw [h1]
    _ = -c⁻¹ * a i j₁ := by ring

private lemma preservesParallelPairs_l1Fin_to_lp_iff {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (T : PiLp 1 (fun _ : ι ↦ 𝕜) →L[𝕜] lp (fun _ : κ ↦ 𝕜) 1) :
    PreservesParallelPairs 𝕜 T ↔
      (∀ i : κ, ({j : ι | T (PiLp.single 1 j (1 : 𝕜)) i ≠ 0} : Set ι).Subsingleton) ∨
        T.toLinearMap.rank = 1 := by
  constructor
  · intro hT
    by_cases hrow : ∀ i : κ, ({j : ι | T (PiLp.single 1 j (1 : 𝕜)) i ≠ 0} : Set ι).Subsingleton
    · exact Or.inl hrow
    · right
      push Not at hrow
      obtain ⟨i₀, j₁, hj₁, j₂, hj₂, hjne⟩ := hrow
      have hTne : T ≠ 0 := by
        intro h0
        apply hj₁
        simp [h0]
      refine rank_eq_one_iff.mpr ⟨hTne, ?_⟩
      let v₀ := T (PiLp.single 1 j₁ (1 : 𝕜))
      have hspan : ∀ j : ι,
          T (PiLp.single 1 j (1 : 𝕜)) ∈
            Submodule.span 𝕜 ({v₀} : Set (lp (fun _ : κ ↦ 𝕜) 1)) := by
        intro j
        by_cases hj_i0 : T (PiLp.single 1 j (1 : 𝕜)) i₀ ≠ 0
        · by_cases hjj1 : j = j₁
          · subst hjj1
            exact Submodule.subset_span (Set.mem_singleton _)
          · obtain ⟨d, hd⟩ := parallel_two_col_proportional_aux T hT (Ne.symm hjj1) hj₁ hj_i0
            rw [hd]
            exact Submodule.smul_mem _ d (Submodule.subset_span (Set.mem_singleton _))
        · push Not at hj_i0
          have hj_ne1 : j ≠ j₁ := fun h ↦ hj₁ (h ▸ hj_i0)
          have hj_ne2 : j ≠ j₂ := fun h ↦ hj₂ (h ▸ hj_i0)
          let c : 𝕜 := - T (PiLp.single 1 j₁ (1 : 𝕜)) i₀ / T (PiLp.single 1 j₂ (1 : 𝕜)) i₀
          have hprop : ∀ i : κ,
              T (PiLp.single 1 j₁ (1 : 𝕜)) i + c * T (PiLp.single 1 j₂ (1 : 𝕜)) i = 0 := by
            obtain ⟨d, hd⟩ := parallel_two_col_proportional_aux T hT hjne hj₁ hj₂
            have hci0 : T (PiLp.single 1 j₂ (1 : 𝕜)) i₀ =
                d * T (PiLp.single 1 j₁ (1 : 𝕜)) i₀ := by
              have := congrArg (fun f : lp (fun _ : κ ↦ 𝕜) 1 ↦ f i₀) hd
              simpa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using this
            have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hci0; exact hj₂ hci0
            have hc0 : c = -d⁻¹ := by
              dsimp [c]
              rw [hci0]
              field_simp [show T (PiLp.single 1 j₁ (1 : 𝕜)) i₀ ≠ 0 from hj₁, hd0]
            intro i
            have hci : T (PiLp.single 1 j₂ (1 : 𝕜)) i =
                d * T (PiLp.single 1 j₁ (1 : 𝕜)) i := by
              have := congrArg (fun f : lp (fun _ : κ ↦ 𝕜) 1 ↦ f i) hd
              simpa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using this
            rw [hc0, hci]
            field_simp [hd0]
            ring
          have hjzero : T (PiLp.single 1 j (1 : 𝕜)) = 0 := by
            ext i
            by_contra hij0
            let w := T (PiLp.single 1 j₁ (1 : 𝕜)) i
            let z := T (PiLp.single 1 j (1 : 𝕜)) i
            have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hij0
            let M : ℝ := 2 * (‖w‖ / ‖z‖) + 1
            have hMpos : 0 < M := by positivity
            let xM := (PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
              (((1 / 2 : ℝ) : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
              (M : 𝕜) • (PiLp.single 1 j (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜))
            let yM := (PiLp.single 1 j₁ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
              (((2 : ℝ) : 𝕜) * c) • (PiLp.single 1 j₂ (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜)) +
              (M : 𝕜) • (PiLp.single 1 j (1 : 𝕜) : PiLp 1 (fun _ : ι ↦ 𝕜))
            have hxyM : IsTEAPair xM yM :=
              isTEAPair_l1_triple_aux j₁ j₂ j hjne hj_ne1.symm hj_ne2.symm c M
            obtain ⟨μ, hμ, hparM⟩ := lp.isParallelPair_one_rclike_iff.mp
              ((preservesParallelPairs_def 𝕜).mp hT xM yM hxyM.isParallelPair)
            have hxM0 : T xM i₀ = ((1 / 2 : ℝ) : 𝕜) * T (PiLp.single 1 j₁ (1 : 𝕜)) i₀ := by
              dsimp only [xM]
              rw [lp_clm_add_smul_add_smul_apply, hj_i0, mul_zero, add_zero]
              dsimp only [c]
              push_cast
              field_simp [show T (PiLp.single 1 j₂ (1 : 𝕜)) i₀ ≠ 0 from hj₂]
              ring
            have hyM0 : T yM i₀ = - T (PiLp.single 1 j₁ (1 : 𝕜)) i₀ := by
              dsimp only [yM]
              rw [lp_clm_add_smul_add_smul_apply, hj_i0, mul_zero, add_zero]
              dsimp only [c]
              push_cast
              field_simp [show T (PiLp.single 1 j₂ (1 : 𝕜)) i₀ ≠ 0 from hj₂]
              ring
            have hμ_eq : μ = -1 := by
              have h0 := hparM i₀
              rw [hxM0, hyM0] at h0
              set a₀ := T (PiLp.single 1 j₁ (1 : 𝕜)) i₀
              have hpos : (((1 / 2 : ℝ) * ‖a₀‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
                rw [RCLike.ofReal_ne_zero]
                have := norm_pos_iff.mpr hj₁
                positivity
              have hl : μ * (star (((1 / 2 : ℝ) : 𝕜) * a₀) * -a₀) =
                  (-μ) * (((1 / 2 : ℝ) * ‖a₀‖ ^ 2 : ℝ) : 𝕜) := by
                have h1 : star (((1 / 2 : ℝ) : 𝕜) * a₀) * -a₀ =
                    -((1 / 2 : ℝ) : 𝕜) * (star a₀ * a₀) := by
                  rw [RCLike.star_def, map_mul, RCLike.conj_ofReal, ← RCLike.star_def]
                  push_cast; ring
                rw [h1, star_self_eq_norm_sq]
                push_cast; ring
              have hr : ((‖((1 / 2 : ℝ) : 𝕜) * a₀‖ * ‖-a₀‖ : ℝ) : 𝕜) =
                  (((1 / 2 : ℝ) * ‖a₀‖ ^ 2 : ℝ) : 𝕜) := by
                rw [norm_mul, norm_neg, RCLike.norm_ofReal]
                norm_num [sq]
                ring
              rw [hl, hr] at h0
              have hneg : -μ = 1 := mul_right_cancel₀ hpos (by simpa using h0)
              exact neg_eq_iff_eq_neg.mp hneg
            have hxMi : T xM i = ((1 / 2 : ℝ) : 𝕜) * w + (M : 𝕜) * z := by
              dsimp only [xM]
              rw [lp_clm_add_smul_add_smul_apply]
              have hcw : c * T (PiLp.single 1 j₂ (1 : 𝕜)) i = -w :=
                eq_neg_of_add_eq_zero_right (hprop i)
              dsimp only [w, z]
              calc
                T (PiLp.single 1 j₁ 1) i + ((1 / 2 : ℝ) : 𝕜) * c * T (PiLp.single 1 j₂ 1) i +
                    (M : 𝕜) * T (PiLp.single 1 j 1) i =
                    T (PiLp.single 1 j₁ 1) i +
                      ((1 / 2 : ℝ) : 𝕜) * (c * T (PiLp.single 1 j₂ 1) i) +
                      (M : 𝕜) * T (PiLp.single 1 j 1) i := by ring
                _ = T (PiLp.single 1 j₁ 1) i +
                      ((1 / 2 : ℝ) : 𝕜) * (-T (PiLp.single 1 j₁ 1) i) +
                      (M : 𝕜) * T (PiLp.single 1 j 1) i := by rw [hcw]
                _ = ((1 / 2 : ℝ) : 𝕜) * T (PiLp.single 1 j₁ 1) i +
                      (M : 𝕜) * T (PiLp.single 1 j 1) i := by push_cast; ring
            have hyMi : T yM i = -w + (M : 𝕜) * z := by
              dsimp only [yM]
              rw [lp_clm_add_smul_add_smul_apply]
              have hcw : c * T (PiLp.single 1 j₂ (1 : 𝕜)) i = -w :=
                eq_neg_of_add_eq_zero_right (hprop i)
              dsimp only [w, z]
              calc
                T (PiLp.single 1 j₁ 1) i + ((2 : ℝ) : 𝕜) * c * T (PiLp.single 1 j₂ 1) i +
                    (M : 𝕜) * T (PiLp.single 1 j 1) i =
                    T (PiLp.single 1 j₁ 1) i +
                      ((2 : ℝ) : 𝕜) * (c * T (PiLp.single 1 j₂ 1) i) +
                      (M : 𝕜) * T (PiLp.single 1 j 1) i := by ring
                _ = T (PiLp.single 1 j₁ 1) i +
                      ((2 : ℝ) : 𝕜) * (-T (PiLp.single 1 j₁ 1) i) +
                      (M : 𝕜) * T (PiLp.single 1 j 1) i := by rw [hcw]
                _ = -T (PiLp.single 1 j₁ 1) i + (M : 𝕜) * T (PiLp.single 1 j 1) i := by
                  push_cast; ring
            have hi_eq := hparM i
            rw [hμ_eq, hxMi, hyMi, neg_one_mul] at hi_eq
            have hre := congrArg RCLike.re hi_eq
            rw [map_neg, RCLike.ofReal_re, re_star_half_add_mul_neg_add] at hre
            have hle_zero :
                M ^ 2 * ‖z‖ ^ 2 - 1 / 2 * ‖w‖ ^ 2 - 1 / 2 * M * RCLike.re (star w * z) ≤ 0 := by
              have : 0 ≤ ‖((1 / 2 : ℝ) : 𝕜) * w + (M : 𝕜) * z‖ * ‖-w + (M : 𝕜) * z‖ :=
                mul_nonneg (norm_nonneg _) (norm_nonneg _)
              linarith
            have hre_le : RCLike.re (star w * z) ≤ ‖w‖ * ‖z‖ :=
              (RCLike.re_le_norm _).trans (by rw [norm_mul, norm_star])
            have hMz : M * ‖z‖ = 2 * ‖w‖ + ‖z‖ := by
              dsimp [M]
              rw [add_mul, mul_assoc, div_mul_cancel₀ _ hzpos.ne']
              ring
            have hpos_val : 0 < (M * ‖z‖) ^ 2 - 1 / 2 * ‖w‖ ^ 2 - 1 / 2 * (M * ‖z‖) * ‖w‖ := by
              rw [hMz]
              nlinarith [norm_nonneg w]
            have hrew : M ^ 2 * ‖z‖ ^ 2 - 1 / 2 * ‖w‖ ^ 2 - 1 / 2 * M * (‖w‖ * ‖z‖) =
                (M * ‖z‖) ^ 2 - 1 / 2 * ‖w‖ ^ 2 - 1 / 2 * (M * ‖z‖) * ‖w‖ := by ring
            nlinarith
          rw [hjzero]
          exact Submodule.zero_mem _
      have hle_span : LinearMap.range T.toLinearMap ≤
          Submodule.span 𝕜 ({v₀} : Set (lp (fun _ : κ ↦ 𝕜) 1)) := by
        rintro _ ⟨x, rfl⟩
        change T x ∈ Submodule.span 𝕜 {v₀}
        rw [piLp_clm_apply_eq_sum 1 T x]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (x j) (hspan j)
      exact (Submodule.rank_mono hle_span).trans
        (by simpa using rank_span_le (R := 𝕜) ({v₀} : Set _))
  · rintro (hrow | hrank)
    · exact ((preservesTEAPairs_l1Fin_to_lp_iff T).mpr hrow).preservesParallelPairs T.toLinearMap
    · exact preservesParallelPairs_of_rank_le_one hrank.le

/-- **[LTWW, Theorem 2.2]**: A bounded linear map `T : ℓ₁^n → ℓ₁^m` preserves TEA pairs if and
only if each row of `T` has at most one non-zero entry (Theorem 2.8(1)). -/
theorem l1Fin_preservesTEAPairs_iff {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜)) :
    PreservesTEAPairs T ↔
      ∀ i : Fin m, ({j : Fin n | T (PiLp.single 1 j 1) i ≠ 0} : Set (Fin n)).Subsingleton := by
  let E := piLpOneEquivLpOne (𝕜 := 𝕜) (κ := Fin m)
  let T' : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] lp (fun _ : Fin m ↦ 𝕜) 1 :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.comp T
  have hiff : PreservesTEAPairs T ↔ PreservesTEAPairs T' := by
    rw [preservesTEAPairs_def, preservesTEAPairs_def]
    constructor
    · intro h x y hxy
      exact E.toLinearIsometry.isTEAPair_iff.mpr (h x y hxy)
    · intro h x y hxy
      exact E.toLinearIsometry.isTEAPair_iff.mp (h x y hxy)
  rw [hiff, preservesTEAPairs_l1Fin_to_lp_iff T']
  rfl

/-- **[LTWW, Theorem 2.2]**: A bounded linear map `T : ℓ₁^n → ℓ₁^m` preserves parallel pairs if
and only if each row of `T` has at most one non-zero entry or `rank(T) = 1` (Theorem 2.8(2)). -/
theorem l1Fin_preservesParallelPairs_iff {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp 1 (fun _ : Fin m ↦ 𝕜)) :
    PreservesParallelPairs 𝕜 T ↔
      (∀ i : Fin m, ({j : Fin n | T (PiLp.single 1 j 1) i ≠ 0} : Set (Fin n)).Subsingleton) ∨
        T.toLinearMap.rank = 1 := by
  let E := piLpOneEquivLpOne (𝕜 := 𝕜) (κ := Fin m)
  let T' : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] lp (fun _ : Fin m ↦ 𝕜) 1 :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.comp T
  have hiff : PreservesParallelPairs 𝕜 T ↔ PreservesParallelPairs 𝕜 T' := by
    rw [preservesParallelPairs_def, preservesParallelPairs_def]
    constructor
    · intro h x y hxy
      exact E.toLinearIsometry.isParallelPair_iff.mpr (h x y hxy)
    · intro h x y hxy
      exact E.toLinearIsometry.isParallelPair_iff.mp (h x y hxy)
  have hrank : T'.toLinearMap.rank = T.toLinearMap.rank := by
    let e := E.toLinearEquiv
    have hcomp : T'.toLinearMap = e.toLinearMap.comp T.toLinearMap := rfl
    have hrange : LinearMap.range T'.toLinearMap =
        Submodule.map e.toLinearMap (LinearMap.range T.toLinearMap) := by
      rw [hcomp, LinearMap.range_comp]
    rw [LinearMap.rank, LinearMap.rank, hrange]
    exact (Submodule.equivMapOfInjective e.toLinearMap e.injective
      (LinearMap.range T.toLinearMap)).symm.rank_eq
  rw [hiff, preservesParallelPairs_l1Fin_to_lp_iff T', ← hrank]
  rfl

/-- **[LTWW, Theorem 3.5]**: A bounded linear map `T : ℓ₁^n → ℓ₁` preserves TEA pairs if and
only if each row of `T` has at most one non-zero entry (Theorem 2.9(1)). -/
theorem l1Fin_to_l1_preservesTEAPairs_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1) :
    PreservesTEAPairs T ↔
      ∀ i : ℕ, ({j : Fin n | T (PiLp.single 1 j 1) i ≠ 0} : Set (Fin n)).Subsingleton :=
  preservesTEAPairs_l1Fin_to_lp_iff T

/-- **[LTWW, Theorem 3.5]**: A bounded linear map `T : ℓ₁^n → ℓ₁` preserves parallel pairs if
and only if `T` preserves TEA pairs or `rank(T) = 1` (Theorem 2.9(2)). -/
theorem l1Fin_to_l1_preservesParallelPairs_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1) :
    PreservesParallelPairs 𝕜 T ↔ PreservesTEAPairs T ∨ T.toLinearMap.rank = 1 := by
  rw [preservesParallelPairs_l1Fin_to_lp_iff T, l1Fin_to_l1_preservesTEAPairs_iff T]

end L1Preservers

end Papers.arxiv_2606_03281
