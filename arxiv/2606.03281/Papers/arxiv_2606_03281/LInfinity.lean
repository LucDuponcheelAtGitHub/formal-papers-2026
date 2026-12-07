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

public import Papers.arxiv_2606_03281.Defs

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Parallel Pair Preservers on $\ell_\infty^n$, $\ell_\infty$, and $c_0$ (`arXiv:2606.03281v1`)

Formalization of the general coordinate-space parallel-pair preserver results from Section 1
(Introduction & Table 1) and Section 2 of Arpita Mal, *Linear maps in
$\mathcal{L}(\ell_p, \mathcal{Y})$ preserving parallel and TEA pairs* (`arXiv:2606.03281v1`).

## Main declarations

* `\label{lem-r1}`, `\label{th-ncom}`: kernel-supported `rank ≤ 1` bounds,
  linearly dependent coordinate pairs, and `rank ≤ 1` for non-injective parallel preservers.
* Section 1 (`L80, 86–88`) & Table 1 (`L124–131`): strict convexity vs parallel pairs on `ℓ_p`
  (`1 < p < ∞`), strictly convex and finite-dimensional target characterizations for maps from
  `ℓ_∞^n`, `ℓ_∞`, and `c_0`, plus counterexample and repairs for the overbroad codomain `ℓ_q`
  claim at `TEA_preserver-v4.tex:87`.

## Source correspondence

- `\label{lem-r1}`: `piLpTop_rank_image_vanishing_le_one`, `lpTop_rank_image_vanishing_le_one`,
  `c0_rank_image_vanishing_le_one`, `piLpTop_rank_le_one_of_apply_single_eq_zero`,
  `lpTop_rank_le_one_of_apply_single_eq_zero`, `c0_rank_le_one_of_apply_single_eq_zero`.
- `\label{lem-nind}`: `piLpTop_exists_not_linearIndependent_single`,
  `lpTop_exists_not_linearIndependent_single`, `c0_exists_not_linearIndependent_single`.
- `\label{th-ncom}`: `piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot`,
  `lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot`,
  `c0_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot`.
- Intro (`L80, 86–88`) & Table 1 (`L124–131`):
  `exists_preservesParallelPairs_not_preservesTEAPairs`,
  `strictConvex_domain_preservesParallelPairs`, `piLp_isParallelPair_iff_not_linearIndependent`,
  `lp_isParallelPair_iff_not_linearIndependent`, `piLp_preservesParallelPairs_of_one_lt_of_ne_top`,
  `lp_preservesParallelPairs_of_one_lt_of_ne_top`,
  `exists_counterexample_intro_strictConvex_codomain_rank`,
  `piLpTop_to_strictConvex_preservesParallelPairs_iff`,
  `lpTop_to_strictConvex_preservesParallelPairs_iff`,
  `c0_to_strictConvex_preservesParallelPairs_iff`,
  `piLpTop_to_piLp_preservesParallelPairs_iff`, `lpTop_to_piLp_preservesParallelPairs_iff`,
  `c0_to_piLp_preservesParallelPairs_iff`, `piLpTop_to_lp_preservesParallelPairs_iff`,
  `lpTop_to_lp_preservesParallelPairs_iff`, `c0_to_lp_preservesParallelPairs_iff`,
  `lpTop_to_finiteDimensional_preservesParallelPairs_iff`,
  `c0_to_finiteDimensional_preservesParallelPairs_iff`,
  `piLpTop_finrank_lt_preservesParallelPairs_iff`.

## Formalization Notes

At `TEA_preserver-v4.tex:87`, the introduction claims that for `1 < q < ∞`, any `T ∈ L(X, ℓ_q)`
preserves parallel pairs iff `rank(T) ≤ 1` without restricting the domain `X`. This fails when
`X` is itself strictly convex (`exists_counterexample_intro_strictConvex_codomain_rank`), and is
repaired for `X ∈ {ℓ_∞^n, ℓ_∞, c_0}` above.
-/

public section

open Filter NormedSpace Set Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2606_03281

/-! ### Private coordinate-space engines for $\ell_\infty^n$, $\ell_\infty$, and $c_0$ -/

section CoordHelpers

private structure CoordSys (𝕜 ι X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] where
  coord : X →ₗ[𝕜] (ι → 𝕜)
  e : ι → X
  inj : Function.Injective coord
  norm_eq : ∀ z : X, ‖z‖ = ⨆ i : ι, ‖coord z i‖
  bdd : ∀ z : X, BddAbove (Set.range fun i : ι ↦ ‖coord z i‖)
  e_self : ∀ i : ι, coord (e i) i = 1
  e_ne : ∀ i j : ι, j ≠ i → coord (e i) j = 0

private lemma linearIndependent_two_swap {𝕜 Y : Type*} [Ring 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    {u v : Y} (h : ¬ LinearIndependent 𝕜 ![u, v]) : ¬ LinearIndependent 𝕜 ![v, u] := fun hli ↦
  h (by
    convert hli.comp _ (Equiv.swap (0 : Fin 2) 1).injective using 1; ext i; fin_cases i <;> rfl)

private lemma coord_add_smul {𝕜 ι X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (coord : X →ₗ[𝕜] (ι → 𝕜)) (u v : X) (c : 𝕜) (j : ι) :
    coord (u + c • v) j = coord u j + c * coord v j := by
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma T_add_smul {𝕜 X Y : Type*} [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] (T : X →L[𝕜] Y)
    {x : X} (hTx : T x = 0) (y : X) (c : 𝕜) : T (y + c • x) = T y := by
  rw [map_add, map_smul, hTx, smul_zero, add_zero]

private lemma star_mul_self_eq_norm_sq {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) :
    star a * a = ((‖a‖ ^ 2 : ℝ) : 𝕜) := by
  apply RCLike.ext <;> simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.mul_im,
    RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
  ring

private lemma norm_add_sq_rclike {𝕜 : Type*} [RCLike 𝕜] (u v : 𝕜) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * RCLike.re (star u * v) + ‖v‖ ^ 2 := by
  rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def]
  simp [map_add, RCLike.mul_re, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]; ring

private lemma exists_unit_mul_norm {𝕜 : Type*} [RCLike 𝕜] (a : 𝕜) :
    ∃ w : 𝕜, ‖w‖ = 1 ∧ ((‖a‖ : ℝ) : 𝕜) * w = a :=
  if ha : a = 0 then ⟨1, norm_one, by simp [ha]⟩
  else ⟨a / (‖a‖ : 𝕜), by rw [norm_div, RCLike.norm_ofReal, abs_norm,
    div_self (norm_ne_zero_iff.mpr ha)],
    mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))⟩

private lemma isParallelPair_submodule {𝕜 Y : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] {M : Submodule 𝕜 Y}
    {u v : M} (h : IsParallelPair 𝕜 (u : Y) (v : Y)) : IsParallelPair 𝕜 u v := by
  rw [isParallelPair_def] at h ⊢; exact h

private lemma eq_smul_of_not_linearIndependent {𝕜 Y : Type*} [Field 𝕜] [AddCommGroup Y]
    [Module 𝕜 Y] {u v : Y} (hv : v ≠ 0) (hdep : ¬ LinearIndependent 𝕜 ![u, v]) :
    ∃ c : 𝕜, u = c • v := by
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  obtain ⟨g, hg0, i, hi⟩ := hdep
  have hsum : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg0
  have hg0_ne : g 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul, zero_add] at hsum
    have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hv
    fin_cases i <;> exact hi ‹_›
  have h2 := congrArg ((g 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum)
  rw [smul_smul, inv_mul_cancel₀ hg0_ne, one_smul, smul_neg, smul_smul, ← neg_smul,
    inv_mul_eq_div] at h2
  exact ⟨-(g 1 / g 0), h2⟩

private lemma norm_le_of_forall_coord {𝕜 ι X : Type*} [RCLike 𝕜] [Nonempty ι]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (C : CoordSys 𝕜 ι X) {z : X} {B : ℝ}
    (hB : ∀ i : ι, ‖C.coord z i‖ ≤ B) : ‖z‖ ≤ B := by rw [C.norm_eq]; exact ciSup_le hB

private lemma norm_coord_le {𝕜 ι X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (C : CoordSys 𝕜 ι X) (z : X) (i : ι) : ‖C.coord z i‖ ≤ ‖z‖ := by
  rw [C.norm_eq]; exact le_ciSup (C.bdd z) i

private lemma isParallelPair_of_coord_attain {𝕜 ι X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (C : CoordSys 𝕜 ι X) {x y : X} {i : ι}
    (hx : ‖C.coord x i‖ = ‖x‖) (hy : ‖C.coord y i‖ = ‖y‖) : IsParallelPair 𝕜 x y := by
  have hpar : IsParallelPair 𝕜 (C.coord x i) (C.coord y i) :=
    isParallelPair_of_linearDependent (𝕜 := 𝕜) fun hli ↦ by
      have hle : (2 : Cardinal) ≤ Module.rank 𝕜 𝕜 := by simpa using hli.cardinal_lift_le_rank
      rw [CommSemiring.rank_self 𝕜] at hle; norm_num at hle
  obtain ⟨μ, hμ, heq⟩ := isParallelPair_def.mp hpar
  refine isParallelPair_def.mpr ⟨μ, hμ, le_antisymm
    (by simpa [norm_smul, hμ] using norm_add_le x (μ • y)) (calc
      ‖x‖ + ‖y‖ = ‖C.coord x i‖ + ‖C.coord y i‖ := by rw [hx, hy]
      _ = ‖C.coord (x + μ • y) i‖ := by simpa [coord_add_smul] using heq.symm
      _ ≤ ‖x + μ • y‖ := norm_coord_le C (x + μ • y) i)⟩

private lemma coord_pair_spec {𝕜 ι X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (C : CoordSys 𝕜 ι X) {a b : ι} (hab : a ≠ b) (u₁ u₂ : 𝕜) :
    C.coord (u₁ • C.e a + u₂ • C.e b) a = u₁ ∧ C.coord (u₁ • C.e a + u₂ • C.e b) b = u₂ ∧
      ∀ j : ι, j ≠ a → j ≠ b → C.coord (u₁ • C.e a + u₂ • C.e b) j = 0 := by
  refine ⟨?_, ?_, fun j hja hjb ↦ ?_⟩ <;>
  · rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    first | rw [C.e_self a, C.e_ne b a hab, mul_one, mul_zero, add_zero]
          | rw [C.e_ne a b hab.symm, C.e_self b, mul_zero, mul_one, zero_add]
          | rw [C.e_ne a j hja, C.e_ne b j hjb, mul_zero, mul_zero, add_zero]

private lemma coord_pair_add_spec {𝕜 ι X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (C : CoordSys 𝕜 ι X) {a b : ι} (hab : a ≠ b) (α : 𝕜) :
    C.coord (α • C.e a + C.e b) a = α ∧ C.coord (α • C.e a + C.e b) b = 1 ∧
      ∀ j : ι, j ≠ a → j ≠ b → C.coord (α • C.e a + C.e b) j = 0 := by
  simpa [one_smul] using coord_pair_spec C hab α 1

private lemma coord_add_pair_spec {𝕜 ι X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (C : CoordSys 𝕜 ι X) {a b : ι} (hab : a ≠ b) (β : 𝕜) :
    C.coord (C.e a + β • C.e b) a = 1 ∧ C.coord (C.e a + β • C.e b) b = β ∧
      ∀ j : ι, j ≠ a → j ≠ b → C.coord (C.e a + β • C.e b) j = 0 := by
  simpa [one_smul] using coord_pair_spec C hab 1 β

private lemma rank_image_vanishing_le_one_aux {𝕜 ι X Y : Type*} [RCLike 𝕜] [Nonempty ι]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (C : CoordSys 𝕜 ι X) {T : X →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T) {x : X}
    (hx0 : x ≠ 0) (S : Finset ι) (hxS : ∀ j ∉ S, C.coord x j = 0) (hTx : T x = 0) :
    Module.rank 𝕜 (Submodule.span 𝕜 (T '' {v : X | ∀ j ∈ S, C.coord v j = 0})) ≤ 1 := by
  classical
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨i₁, hi₁⟩ := exists_lt_of_lt_ciSup (by rw [← C.norm_eq]; exact hxpos)
  have hi₁S : i₁ ∈ S := by_contra fun h ↦ by rw [hxS i₁ h, norm_zero] at hi₁; linarith
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := S.exists_max_image (fun j ↦ ‖C.coord x j‖) ⟨i₁, hi₁S⟩
  have hxi₀ : ‖C.coord x i₀‖ = ‖x‖ := le_antisymm (norm_coord_le C x i₀)
    (norm_le_of_forall_coord C fun j ↦
      if hj : j ∈ S then hi₀_max j hj else by rw [hxS j hj, norm_zero]; positivity)
  let Vsub : Submodule 𝕜 X :=
    { carrier := {v : X | ∀ j ∈ S, C.coord v j = 0}, zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun ha hb j hj ↦ by simp [ha j hj, hb j hj]
      smul_mem' := fun _ _ ha j hj ↦ by simp [ha j hj] }
  rw [show Submodule.span 𝕜 (T '' {v : X | ∀ j ∈ S, C.coord v j = 0}) =
      Submodule.map T.toLinearMap Vsub from
    le_antisymm (Submodule.span_le.mpr fun _ h ↦ h) fun _ h ↦ Submodule.subset_span h]
  refine NormedSpace.rank_le_one_of_forall_isParallelPair (𝕜 := 𝕜) fun ⟨_, u, hu, rfl⟩
      ⟨_, v, hv, rfl⟩ ↦ ?_
  let ξ : ℝ := (max ‖u‖ ‖v‖ + 1) / ‖x‖
  have hξ_pos : 0 < ξ := div_pos (by positivity) hxpos
  have hξ_mul : max ‖u‖ ‖v‖ < ξ * ‖x‖ := by
    dsimp [ξ]; rw [div_mul_cancel₀ _ hxpos.ne']; linarith
  have h_att : ∀ w ∈ Vsub, ‖w‖ ≤ max ‖u‖ ‖v‖ →
      ‖C.coord ((ξ : 𝕜) • x + w) i₀‖ = ‖(ξ : 𝕜) • x + w‖ := fun w hw hw_le ↦ by
    have hval : ‖C.coord ((ξ : 𝕜) • x + w) i₀‖ = ξ * ‖x‖ := by
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw i₀ hi₀S, add_zero,
        norm_mul, RCLike.norm_ofReal, abs_of_pos hξ_pos, hxi₀]
    refine le_antisymm (norm_coord_le C _ i₀) (norm_le_of_forall_coord C fun j ↦ ?_)
    rw [hval, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ S
    · rw [hw j hj, add_zero, norm_mul, RCLike.norm_ofReal, abs_of_pos hξ_pos]
      exact mul_le_mul_of_nonneg_left (norm_coord_le C x j) hξ_pos.le
    · rw [hxS j hj, mul_zero, zero_add]; exact (norm_coord_le C w j).trans (hw_le.trans hξ_mul.le)
  have hpar := (preservesParallelPairs_def 𝕜).mp hT _ _ (isParallelPair_of_coord_attain C
    (h_att u hu (le_max_left _ _)) (h_att v hv (le_max_right _ _)))
  rw [add_comm _ u, T_add_smul T hTx, add_comm _ v, T_add_smul T hTx] at hpar
  exact isParallelPair_submodule hpar

private lemma rank_le_one_of_apply_single_eq_zero_aux {𝕜 ι X Y : Type*} [RCLike 𝕜] [Nonempty ι]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (C : CoordSys 𝕜 ι X) {T : X →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T) {i : ι}
    (hTi : T (C.e i) = 0) : T.toLinearMap.rank ≤ 1 := by
  have he_ne : C.e i ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have := congrArg (fun z ↦ C.coord z i) h0; rwa [C.e_self i, map_zero, Pi.zero_apply] at this
  refine (Submodule.rank_mono ?_).trans (rank_image_vanishing_le_one_aux C hT
    he_ne {i} (fun j hj ↦ C.e_ne i j (by simpa using hj)) hTi)
  rintro _ ⟨w, rfl⟩
  exact Submodule.subset_span ⟨w - C.coord w i • C.e i, fun j hj ↦ by
    simp [Finset.mem_singleton.mp hj, C.e_self],
    by change T (w - C.coord w i • C.e i) = T w; simp [hTi]⟩

private lemma span_two_parallel_of_unitBall {𝕜 ι X Y : Type*} [RCLike 𝕜] [Nonempty ι]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (C : CoordSys 𝕜 ι X) {T : X →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T) {a b : ι}
    (hab : a ≠ b) (hcore : ∀ α β : 𝕜, ‖α‖ < 1 → ‖β‖ < 1 →
      IsParallelPair 𝕜 (T (α • C.e a + C.e b)) (T (C.e a + β • C.e b))) :
    ∀ y z : X, y ∈ Submodule.span 𝕜 ({C.e a, C.e b} : Set X) →
      z ∈ Submodule.span 𝕜 ({C.e a, C.e b} : Set X) → IsParallelPair 𝕜 (T y) (T z) := by
  classical
  intro y z hy hz
  rcases Submodule.mem_span_pair.mp hy with ⟨c₁, c₂, rfl⟩
  rcases Submodule.mem_span_pair.mp hz with ⟨d₁, d₂, rfl⟩
  have hc := coord_pair_spec C hab
  have h_norm_ab : ∀ u₁ u₂ : 𝕜, ‖u₁ • C.e a + u₂ • C.e b‖ = max ‖u₁‖ ‖u₂‖ := fun u₁ u₂ ↦
    le_antisymm (norm_le_of_forall_coord C fun j ↦
      if hja : j = a then by rw [hja, (hc u₁ u₂).1]; exact le_max_left _ _
      else if hjb : j = b then by rw [hjb, (hc u₁ u₂).2.1]; exact le_max_right _ _
      else by rw [(hc u₁ u₂).2.2 j hja hjb, norm_zero]; positivity)
      (max_le (by simpa [(hc u₁ u₂).1] using norm_coord_le C (u₁ • C.e a + u₂ • C.e b) a)
        (by simpa [(hc u₁ u₂).2.1] using norm_coord_le C (u₁ • C.e a + u₂ • C.e b) b))
  have h_par_b : ∀ u₁ u₂ v₁ v₂ : 𝕜, ‖u₁‖ ≤ ‖u₂‖ → ‖v₁‖ ≤ ‖v₂‖ →
      IsParallelPair 𝕜 (u₁ • C.e a + u₂ • C.e b) (v₁ • C.e a + v₂ • C.e b) :=
    fun u₁ u₂ v₁ v₂ hu hv ↦ isParallelPair_of_coord_attain C
      (by rw [h_norm_ab, max_eq_right hu, (hc u₁ u₂).2.1])
      (by rw [h_norm_ab, max_eq_right hv, (hc v₁ v₂).2.1])
  have h_sc : ∀ u₁ u₂ v₁ v₂ : 𝕜, ‖u₁‖ < ‖u₂‖ → ‖v₂‖ < ‖v₁‖ →
      IsParallelPair 𝕜 (T (u₁ • C.e a + u₂ • C.e b)) (T (v₁ • C.e a + v₂ • C.e b)) :=
    fun u₁ u₂ v₁ v₂ hu hv ↦ by
      have hu2 : u₂ ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg u₁).trans_lt hu).ne'
      have hv1 : v₁ ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg v₂).trans_lt hv).ne'
      have hcore' := hcore (u₁ / u₂) (v₂ / v₁)
        (by rwa [norm_div, div_lt_one (norm_pos_iff.mpr hu2)])
        (by rwa [norm_div, div_lt_one (norm_pos_iff.mpr hv1)])
      rwa [← isParallelPair_smul_left_iff (𝕜 := 𝕜) hu2,
        ← isParallelPair_smul_right_iff (𝕜 := 𝕜) hv1, ← map_smul, ← map_smul, smul_add,
        smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hu2, mul_div_cancel₀ _ hv1] at hcore'
  rcases le_or_gt ‖c₂‖ ‖c₁‖ with hc1 | hc1 <;> rcases le_or_gt ‖d₂‖ ‖d₁‖ with hd1 | hd1
  · exact (preservesParallelPairs_def 𝕜).mp hT _ _ (isParallelPair_of_coord_attain C
      (by rw [h_norm_ab, max_eq_left hc1, (hc c₁ c₂).1])
      (by rw [h_norm_ab, max_eq_left hd1, (hc d₁ d₂).1]))
  · rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
    exacts [(preservesParallelPairs_def 𝕜).mp hT _ _ (h_par_b c₁ c₂ d₁ d₂ hc_eq.ge hd1.le),
      (h_sc d₁ d₂ c₁ c₂ hd1 hc_lt).symm]
  · rcases eq_or_lt_of_le hd1 with hd_eq | hd_lt
    exacts [(preservesParallelPairs_def 𝕜).mp hT _ _ (h_par_b c₁ c₂ d₁ d₂ hc1.le hd_eq.ge),
      h_sc c₁ c₂ d₁ d₂ hc1 hd_lt]
  · exact (preservesParallelPairs_def 𝕜).mp hT _ _ (h_par_b c₁ c₂ d₁ d₂ hc1.le hd1.le)

private lemma rank_span_two_le_one_of_forall_parallel {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) {u v : X}
    (hspan : ∀ y z : X, y ∈ Submodule.span 𝕜 ({u, v} : Set X) →
      z ∈ Submodule.span 𝕜 ({u, v} : Set X) → IsParallelPair 𝕜 (T y) (T z)) :
    Module.rank 𝕜 (Submodule.span 𝕜 ({T u, T v} : Set Y)) ≤ 1 := by
  refine NormedSpace.rank_le_one_of_forall_isParallelPair (𝕜 := 𝕜) fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ ?_
  rcases Submodule.mem_span_pair.mp ha with ⟨c₁, c₂, rfl⟩
  rcases Submodule.mem_span_pair.mp hb with ⟨d₁, d₂, rfl⟩
  have hmem : ∀ s t : 𝕜, s • u + t • v ∈ Submodule.span 𝕜 ({u, v} : Set X) := fun s t ↦
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hp := hspan _ _ (hmem c₁ c₂) (hmem d₁ d₂)
  simp only [map_add, map_smul] at hp
  exact isParallelPair_submodule hp

private lemma not_linearIndependent_two_of_rank_le_one {𝕜 Y : Type*} [Ring 𝕜]
    [StrongRankCondition 𝕜] [AddCommGroup Y] [Module 𝕜 Y] (M : Submodule 𝕜 Y)
    (hrank : Module.rank 𝕜 M ≤ 1) {u v : Y} (hu : u ∈ M) (hv : v ∈ M) :
    ¬ LinearIndependent 𝕜 ![u, v] := fun hli ↦ by
  let w : Fin 2 → M := fun k ↦ ⟨![u, v] k, by fin_cases k <;> assumption⟩
  have hcomp : LinearIndependent 𝕜 (Submodule.subtype M ∘ w) := by
    convert hli using 1; ext k; fin_cases k <;> rfl
  exact not_le_of_gt ((by norm_num : (1 : Cardinal) < 2).trans_le
    (by simpa using (hcomp.of_comp (Submodule.subtype M)).cardinal_lift_le_rank)) hrank

private lemma coord_add_pair_left_attain {𝕜 ι X : Type*} [RCLike 𝕜] [Nonempty ι]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (C : CoordSys 𝕜 ι X) {a b : ι} (hab : a ≠ b)
    {β : 𝕜} (hβ : ‖β‖ ≤ 1) : ‖C.coord (C.e a + β • C.e b) a‖ = ‖C.e a + β • C.e b‖ := by
  classical
  have hc := coord_add_pair_spec C hab β
  refine le_antisymm (norm_coord_le C _ a) (by
    rw [hc.1, norm_one]
    exact norm_le_of_forall_coord C fun j ↦
      if hja : j = a then by rw [hja, hc.1, norm_one]
      else if hjb : j = b then by rw [hjb, hc.2.1]; exact hβ
      else by rw [hc.2.2 j hja hjb, norm_zero]; exact zero_le_one)

private lemma span_two_parallel_of_norm_lt {𝕜 ι X Y : Type*} [RCLike 𝕜] [Nonempty ι]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (C : CoordSys 𝕜 ι X) {T : X →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T) {x : X}
    (hTx : T x = 0) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hlt : ‖C.coord x i₂‖ < ‖C.coord x i₁‖)
    {α β : 𝕜} (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1) :
    IsParallelPair 𝕜 (T (α • C.e i₁ + C.e i₂)) (T (C.e i₁ + β • C.e i₂)) := by
  classical
  let y : X := α • C.e i₁ + C.e i₂; let z : X := C.e i₁ + β • C.e i₂
  have hyc := coord_pair_add_spec C hne α; have hzc := coord_add_pair_spec C hne β
  have hx₁_pos : 0 < ‖C.coord x i₁‖ := (norm_nonneg _).trans_lt hlt
  have hx₁_ne : C.coord x i₁ ≠ 0 := norm_ne_zero_iff.mp hx₁_pos.ne'
  rcases eq_or_lt_of_le (norm_coord_le C x i₁) with hx_eq | hx_lt
  · obtain ⟨w, hw_norm, hw_mul⟩ := exists_unit_mul_norm α
    let r : ℝ := 2 / (‖C.coord x i₁‖ - ‖C.coord x i₂‖)
    have hdiff_pos : 0 < ‖C.coord x i₁‖ - ‖C.coord x i₂‖ := sub_pos.mpr hlt
    have hr_pos : 0 < r := div_pos zero_lt_two hdiff_pos
    let ξ : 𝕜 := ((r * ‖C.coord x i₁‖ : ℝ) : 𝕜) * w / C.coord x i₁
    have hξ_norm : ‖ξ‖ = r := by
      rw [norm_div, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg hr_pos.le hx₁_pos.le),
        hw_norm, mul_one, mul_div_cancel_right₀ _ hx₁_pos.ne']
    have h_sum1 : ‖α + ξ * C.coord x i₁‖ = ‖α‖ + r * ‖C.coord x i₁‖ := by
      conv_lhs => rw [show ξ * C.coord x i₁ = ((r * ‖C.coord x i₁‖ : ℝ) : 𝕜) * w from
          div_mul_cancel₀ _ hx₁_ne, ← hw_mul, ← add_mul, ← RCLike.ofReal_add, norm_mul, hw_norm,
        mul_one, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    have hyξ_att : ‖C.coord (y + ξ • x) i₁‖ = ‖y + ξ • x‖ := by
      have h1 : C.coord (y + ξ • x) i₁ = α + ξ * C.coord x i₁ := by rw [coord_add_smul, hyc.1]
      refine le_antisymm (norm_coord_le C _ i₁) (norm_le_of_forall_coord C fun j ↦ ?_)
      rw [h1, h_sum1, coord_add_smul]
      by_cases hj1 : j = i₁; · rw [hj1, hyc.1, h_sum1]
      · by_cases hj2 : j = i₂
        · have hr_eq : r * (‖C.coord x i₁‖ - ‖C.coord x i₂‖) = 2 :=
            div_mul_cancel₀ _ hdiff_pos.ne'
          have htri := (norm_add_le (1 : 𝕜) (ξ * C.coord x i₂)).trans_eq
            (by rw [norm_one, norm_mul, hξ_norm])
          rw [hj2, hyc.2.1]; linarith [norm_nonneg α]
        · rw [hyc.2.2 j hj1 hj2, zero_add, norm_mul, hξ_norm]
          linarith [mul_le_mul_of_nonneg_left
            ((norm_coord_le C x j).trans_eq hx_eq.symm) hr_pos.le, norm_nonneg α]
    have hpar := (preservesParallelPairs_def 𝕜).mp hT _ _
      (isParallelPair_of_coord_attain C hyξ_att (coord_add_pair_left_attain C hne hβ.le))
    rwa [T_add_smul T hTx] at hpar
  · let r : ℝ := 2 / (‖x‖ - ‖C.coord x i₁‖)
    have hx_diff_pos : 0 < ‖x‖ - ‖C.coord x i₁‖ := sub_pos.mpr hx_lt
    have hr_pos : 0 < r := div_pos zero_lt_two hx_diff_pos
    have hr_mul : r * (‖x‖ - ‖C.coord x i₁‖) = 2 := div_mul_cancel₀ _ hx_diff_pos.ne'
    have h_le_box : ∀ u : X, (∀ j, j ≠ i₁ → j ≠ i₂ → C.coord u j = 0) →
        ‖C.coord u i₁‖ ≤ 1 → ‖C.coord u i₂‖ ≤ 1 → ‖u + (r : 𝕜) • x‖ ≤ r * ‖x‖ :=
      fun u hu hu1 hu2 ↦ norm_le_of_forall_coord C fun j ↦ by
        have htri : ∀ k, ‖C.coord (u + (r : 𝕜) • x) k‖ ≤ ‖C.coord u k‖ + r * ‖C.coord x k‖ :=
          fun k ↦ by rw [coord_add_smul]; exact (norm_add_le _ _).trans_eq (by
            rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos])
        by_cases hj1 : j = i₁; · rw [hj1]; linarith [htri i₁]
        · by_cases hj2 : j = i₂; · rw [hj2]; nlinarith [hlt, hr_pos, htri i₂]
          · rw [coord_add_smul, hu j hj1 hj2, zero_add, norm_mul, RCLike.norm_ofReal,
              abs_of_pos hr_pos]
            exact mul_le_mul_of_nonneg_left (norm_coord_le C x j) hr_pos.le
    let y' : X := y + (r : 𝕜) • x; let z' : X := z + (r : 𝕜) • x
    have hy'_le := h_le_box y hyc.2.2 (by rw [hyc.1]; exact hα.le) (by rw [hyc.2.1, norm_one])
    have hz'_le := h_le_box z hzc.2.2 (by rw [hzc.1, norm_one]) (by rw [hzc.2.1]; exact hβ.le)
    have hsum_ge : 2 * (r * ‖x‖) ≤ ‖y' + z'‖ := le_of_forall_pos_lt_add fun ε hε ↦ by
      let δ : ℝ := min (ε / (4 * r)) ((‖x‖ - ‖C.coord x i₁‖) / 2)
      have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (half_pos hx_diff_pos)
      obtain ⟨j, hj⟩ :=
        exists_lt_of_lt_ciSup (by rw [← C.norm_eq]; linarith : ‖x‖ - δ < ⨆ i : ι, ‖C.coord x i‖)
      have hj_gt : ‖C.coord x i₁‖ < ‖C.coord x j‖ := by
        linarith [min_le_right (ε / (4 * r)) ((‖x‖ - ‖C.coord x i₁‖) / 2)]
      have hj1 : j ≠ i₁ := fun h ↦ lt_irrefl _ (h ▸ hj_gt)
      have hj2 : j ≠ i₂ := fun h ↦ lt_irrefl _ (hlt.trans (h ▸ hj_gt))
      have hj_coord : C.coord (y' + z') j = ((2 * r : ℝ) : 𝕜) * C.coord x j := by
        rw [map_add, Pi.add_apply, coord_add_smul, hyc.2.2 j hj1 hj2, coord_add_smul,
          hzc.2.2 j hj1 hj2, zero_add]; push_cast; ring
      have h2r_le : 2 * r * (‖x‖ - δ) < ‖y' + z'‖ := calc
        2 * r * (‖x‖ - δ) < 2 * r * ‖C.coord x j‖ := mul_lt_mul_of_pos_left hj (by positivity)
        _ = ‖C.coord (y' + z') j‖ := by
          rw [hj_coord, norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
        _ ≤ ‖y' + z'‖ := norm_coord_le C (y' + z') j
      have hδ_eps : 2 * r * δ ≤ ε / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by positivity)).trans_eq (by field_simp [hr_pos.ne']; ring)
      linarith
    have hpar := (preservesParallelPairs_def 𝕜).mp hT y' z'
      (isTEAPair_def.mpr (le_antisymm (norm_add_le y' z') (by linarith))).isParallelPair
    rwa [T_add_smul T hTx, T_add_smul T hTx] at hpar

private lemma span_two_parallel_of_three_eq_norm_real {𝕜 ι X Y : Type*} [RCLike 𝕜] [Nonempty ι]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (C : CoordSys 𝕜 ι X) {T : X →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T) {x : X}
    (hTx : T x = 0) {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hx₁ : C.coord x i₁ = 1) (hx₂ : ‖C.coord x i₂‖ = 1) (hx₃ : ‖C.coord x i₃‖ = 1)
    (hxnorm : ‖x‖ = 1) (hI : (RCLike.I : 𝕜) = 0) {α β : 𝕜} (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1) :
    IsParallelPair 𝕜 (T (α • C.e i₁ + C.e i₂)) (T (C.e i₁ + β • C.e i₂)) := by
  classical
  let y : X := α • C.e i₁ + C.e i₂; let z : X := C.e i₁ + β • C.e i₂
  let a := RCLike.re α; let b := RCLike.re β; let s := RCLike.re (C.coord x i₂)
  have hreal : ∀ c : 𝕜, c = (RCLike.re c : 𝕜) := fun c ↦ by
    conv_lhs => rw [← RCLike.re_add_im c, hI, mul_zero, add_zero]
  have hα_abs : |a| < 1 := by rwa [hreal α, RCLike.norm_ofReal] at hα
  have hβ_abs : |b| < 1 := by rwa [hreal β, RCLike.norm_ofReal] at hβ
  have hx₂_abs : |s| = 1 := by rwa [hreal (C.coord x i₂), RCLike.norm_ofReal] at hx₂
  have hyc := coord_pair_add_spec C h12 α; have hzc := coord_add_pair_spec C h12 β
  have h_n1 : ∀ (u : X) (p c : ℝ), C.coord u i₁ = (p : 𝕜) →
      ‖C.coord (u + (c : 𝕜) • x) i₁‖ = |p + c| := fun u p c hp ↦ by
    rw [coord_add_smul, hp, hx₁, mul_one, ← RCLike.ofReal_add, RCLike.norm_ofReal]
  have h_n2 : ∀ (u : X) (q c : ℝ), C.coord u i₂ = (q : 𝕜) →
      ‖C.coord (u + (c : 𝕜) • x) i₂‖ = |q + c * s| := fun u q c hq ↦ by
    rw [coord_add_smul, hq, hreal (C.coord x i₂), ← RCLike.ofReal_mul, ← RCLike.ofReal_add,
      RCLike.norm_ofReal]
  have h_n3 : ∀ (u : X) (c : ℝ), (∀ j, j ≠ i₁ → j ≠ i₂ → C.coord u j = 0) →
      ‖C.coord (u + (c : 𝕜) • x) i₃‖ = |c| := fun u c hu ↦ by
    rw [coord_add_smul, hu i₃ h13.symm h23.symm, zero_add, norm_mul, RCLike.norm_ofReal, hx₃,
      mul_one]
  have h_att : ∀ (u : X) (p q c r : ℝ) (k : ι), C.coord u i₁ = (p : 𝕜) →
      C.coord u i₂ = (q : 𝕜) → (∀ j, j ≠ i₁ → j ≠ i₂ → C.coord u j = 0) →
      ‖C.coord (u + (c : 𝕜) • x) k‖ = r → |p + c| ≤ r → |q + c * s| ≤ r → |c| ≤ r →
      ‖C.coord (u + (c : 𝕜) • x) k‖ = ‖u + (c : 𝕜) • x‖ :=
    fun u p q c r k hp hq hu hkr h1 h2 h3 ↦ le_antisymm (norm_coord_le C _ k)
      (norm_le_of_forall_coord C fun j ↦ by
        rw [hkr]
        by_cases hj1 : j = i₁; · rwa [hj1, h_n1 u p c hp]
        · by_cases hj2 : j = i₂; · rwa [hj2, h_n2 u q c hq]
          · rw [coord_add_smul, hu j hj1 hj2, zero_add, norm_mul, RCLike.norm_ofReal]
            exact (mul_le_of_le_one_right (abs_nonneg c)
              ((norm_coord_le C x j).trans hxnorm.le)).trans h3)
  have hy1 : C.coord y i₁ = (a : 𝕜) := hyc.1.trans (hreal α)
  have hy2 : C.coord y i₂ = ((1 : ℝ) : 𝕜) := hyc.2.1.trans RCLike.ofReal_one.symm
  have hz1 : C.coord z i₁ = ((1 : ℝ) : 𝕜) := hzc.1.trans RCLike.ofReal_one.symm
  have hz2 : C.coord z i₂ = (b : 𝕜) := hzc.2.1.trans (hreal β)
  have hpar_via : ∀ (c d : ℝ) (k : ι), ‖C.coord (y + (c : 𝕜) • x) k‖ = ‖y + (c : 𝕜) • x‖ →
      ‖C.coord (z + (d : 𝕜) • x) k‖ = ‖z + (d : 𝕜) • x‖ → IsParallelPair 𝕜 (T y) (T z) :=
    fun c d k hc hd ↦ by
      have hpar := (preservesParallelPairs_def 𝕜).mp hT _ _ (isParallelPair_of_coord_attain C hc hd)
      rwa [T_add_smul T hTx, T_add_smul T hTx] at hpar
  have hy0 : ‖C.coord (y + ((0 : ℝ) : 𝕜) • x) i₂‖ = ‖y + ((0 : ℝ) : 𝕜) • x‖ :=
    h_att y a 1 0 1 i₂ hy1 hy2 hyc.2.2 (by rw [h_n2 y 1 0 hy2]; norm_num)
      (by simpa using hα_abs.le) (by norm_num) (by norm_num)
  have hz0 : ‖C.coord (z + ((0 : ℝ) : 𝕜) • x) i₁‖ = ‖z + ((0 : ℝ) : 𝕜) • x‖ := by
    rw [RCLike.ofReal_zero, zero_smul, add_zero]; exact coord_add_pair_left_attain C h12 hβ.le
  have hy_1 := fun c h1 h3 ↦
    h_att y a 1 c |a + c| i₁ hy1 hy2 hyc.2.2 (h_n1 y a c hy1) le_rfl h1 h3
  have hz_2 := fun c h1 h3 ↦
    h_att z 1 b c |b + c * s| i₂ hz1 hz2 hzc.2.2 (h_n2 z b c hz2) h1 le_rfl h3
  have hy_3 := fun c h1 h2 ↦ h_att y a 1 c |c| i₃ hy1 hy2 hyc.2.2 (h_n3 y c hyc.2.2) h1 h2 le_rfl
  have hz_3 := fun c h1 h2 ↦ h_att z 1 b c |c| i₃ hz1 hz2 hzc.2.2 (h_n3 z c hzc.2.2) h1 h2 le_rfl
  obtain ⟨ha1, ha2⟩ := abs_lt.mp hα_abs; obtain ⟨hb1, hb2⟩ := abs_lt.mp hβ_abs
  rcases eq_or_eq_neg_of_abs_eq hx₂_abs with hs | hs
  · rcases le_or_gt 0 a with _ | _
    · rcases le_or_gt 0 b with _ | _
      · exact hpar_via (-2) (-2) i₃
          (hy_3 (-2) (by rw [abs_le]; norm_num; constructor <;> linarith) (by rw [hs]; norm_num))
          (hz_3 (-2) (by norm_num) (by rw [hs, abs_le]; norm_num; constructor <;> linarith))
      · exact hpar_via 0 (-1) i₂ hy0 (hz_2 (-1) (by norm_num)
          (by norm_num [hs]; rw [abs_of_neg (by linarith)]; linarith))
    · exact hpar_via (-1) 0 i₁ (hy_1 (-1) (by simp only [hs]; norm_num)
        (by norm_num; rw [abs_of_neg (by linarith)]; linarith)) hz0
  · rcases le_or_gt 0 a with _ | _
    · exact hpar_via 1 0 i₁ (hy_1 1 (by simp only [hs]; norm_num)
        (by norm_num; rw [abs_of_nonneg (by linarith)]; linarith)) hz0
    · rcases le_or_gt 0 b with _ | _
      · exact hpar_via 0 (-1) i₂ hy0 (hz_2 (-1) (by norm_num)
          (by norm_num [hs]; rw [abs_of_nonneg (by linarith)]; linarith))
      · exact hpar_via 2 (-1) i₃
          (hy_3 2 (by rw [abs_le]; norm_num; constructor <;> linarith) (by rw [hs]; norm_num))
          (hz_3 (-1) (by norm_num) (by rw [hs, abs_le]; norm_num; constructor <;> linarith))

private lemma complex_ball_attains_norm {𝕜 : Type*} [RCLike 𝕜] {γ q : 𝕜}
    (hq : ‖q‖ = 1) (hγ0 : γ ≠ 0) (hs : 1 + (star γ / (‖γ‖ : 𝕜)) * q ≠ 0) :
    ∃ η : 𝕜, ‖1 + η‖ ≤ ‖η‖ ∧ ‖γ + η * q‖ ≤ ‖η‖ := by
  let p₂ : 𝕜 := (star γ / (‖γ‖ : 𝕜)) * q; let s : 𝕜 := 1 + p₂
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hp₂_norm : ‖p₂‖ = 1 := by
    rw [norm_mul, norm_div, norm_star, RCLike.norm_ofReal, abs_norm,
      div_self (norm_ne_zero_iff.mpr hγ0), one_mul, hq]
  let t : ℝ := (max 1 ‖γ‖ + 1) / ‖s‖ ^ 2; let η : 𝕜 := -((t : ℝ) : 𝕜) * star s
  have hre_p2 : 1 + RCLike.re p₂ = ‖s‖ ^ 2 / 2 := by
    have hsq : ‖s‖ ^ 2 = 2 + 2 * RCLike.re p₂ := by
      dsimp [s]; rw [norm_add_sq_rclike, norm_one, one_pow, star_one, one_mul, hp₂_norm]; ring
    linarith
  have hre_s : RCLike.re (star s) = ‖s‖ ^ 2 / 2 := by
    simp [s, RCLike.star_def, map_add, RCLike.conj_re, hre_p2]
  have hre_sp2 : RCLike.re (star s * p₂) = ‖s‖ ^ 2 / 2 := by
    rw [show star s * p₂ = p₂ + ((‖p₂‖ ^ 2 : ℝ) : 𝕜) by dsimp [s]; rw [map_add, map_one, add_mul,
      one_mul, ← RCLike.star_def, star_mul_self_eq_norm_sq], map_add, RCLike.ofReal_re, hp₂_norm]
    linarith
  have ht_mul : t * ‖s‖ ^ 2 = max 1 ‖γ‖ + 1 := div_mul_cancel₀ _ (sq_pos_of_pos hs_pos).ne'
  refine ⟨η, (abs_le_of_sq_le_sq' ?_ (norm_nonneg η)).2,
    (abs_le_of_sq_le_sq' ?_ (norm_nonneg η)).2⟩
  · have hexp := norm_add_sq_rclike (1 : 𝕜) η
    have hreη : RCLike.re η = -t * (‖s‖ ^ 2 / 2) := by
      dsimp [η]; rw [neg_mul, map_neg, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
        zero_mul, sub_zero, ← RCLike.star_def, hre_s]; ring
    rw [norm_one, one_pow, star_one, one_mul] at hexp; linarith [le_max_left 1 ‖γ‖]
  · have hexp := norm_add_sq_rclike γ (η * q)
    have hgp : star γ * q = (‖γ‖ : 𝕜) * p₂ := by
      dsimp [p₂]; rw [← mul_assoc,
        mul_div_cancel₀ _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hγ0))]
    have hprod : star γ * (η * q) = -((‖γ‖ * t : ℝ) : 𝕜) * (star s * p₂) := by
      calc star γ * (η * q) = -((t : ℝ) : 𝕜) * star s * (star γ * q) := by dsimp [η]; ring
        _ = -((‖γ‖ * t : ℝ) : 𝕜) * (star s * p₂) := by rw [hgp]; push_cast; ring
    have hre_prod : RCLike.re (star γ * (η * q)) = -(‖γ‖ * t) * (‖s‖ ^ 2 / 2) := by
      rw [hprod, neg_mul, map_neg, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul,
        sub_zero, hre_sp2]; ring
    rw [show ‖η * q‖ = ‖η‖ by rw [norm_mul, hq, mul_one]] at hexp
    nlinarith [norm_nonneg γ, le_max_right 1 ‖γ‖]

private lemma span_two_parallel_of_three_eq_norm_complex {𝕜 ι X Y : Type*} [RCLike 𝕜]
    [Nonempty ι] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (C : CoordSys 𝕜 ι X) {T : X →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {x : X} (hTx : T x = 0) {i₁ i₂ i₃ : ι} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hx₁ : C.coord x i₁ = 1) (hx₂ : ‖C.coord x i₂‖ = 1) (hx₃ : ‖C.coord x i₃‖ = 1)
    (hxnorm : ‖x‖ = 1) (hI : (RCLike.I : 𝕜) * RCLike.I = -1)
    {α β : 𝕜} (_hα : ‖α‖ < 1) (hβ : ‖β‖ < 1) :
    IsParallelPair 𝕜 (T (α • C.e i₁ + C.e i₂)) (T (C.e i₁ + β • C.e i₂)) := by
  classical
  let y : X := α • C.e i₁ + C.e i₂; let z : X := C.e i₁ + β • C.e i₂
  have hyc := coord_pair_add_spec C h12 α
  have hx₂_ne : C.coord x i₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx₂]; exact one_ne_zero)
  let ξ : 𝕜 := -((2 : ℝ) : 𝕜) / C.coord x i₂
  have hξ_norm : ‖ξ‖ = 2 := by
    rw [norm_div, norm_neg, RCLike.norm_ofReal, abs_of_nonneg zero_le_two, hx₂, div_one]
  have hyξ_i2 : ‖C.coord (y + ξ • x) i₂‖ = 1 := by
    rw [coord_add_smul, hyc.2.1, show ξ * C.coord x i₂ = -((2 : ℝ) : 𝕜) from
      div_mul_cancel₀ _ hx₂_ne, show (1 : 𝕜) + -((2 : ℝ) : 𝕜) = ((-1 : ℝ) : 𝕜) by push_cast; ring,
      RCLike.norm_ofReal, abs_neg, abs_one]
  have h_out_y : ∀ j, j ≠ i₁ → j ≠ i₂ → ‖C.coord (y + ξ • x) j‖ ≤ 2 := fun j hj1 hj2 ↦ by
    rw [coord_add_smul, hyc.2.2 j hj1 hj2, zero_add, norm_mul, hξ_norm]
    exact mul_le_of_le_one_right zero_le_two ((norm_coord_le C x j).trans hxnorm.le)
  by_cases hyξ_ge : 2 ≤ ‖C.coord (y + ξ • x) i₁‖
  · have hy_att : ‖C.coord (y + ξ • x) i₁‖ = ‖y + ξ • x‖ :=
      le_antisymm (norm_coord_le C _ i₁) (norm_le_of_forall_coord C fun j ↦
        if hj1 : j = i₁ then hj1 ▸ le_rfl else if hj2 : j = i₂ then hj2 ▸ (by linarith)
        else (h_out_y j hj1 hj2).trans hyξ_ge)
    have hpar := (preservesParallelPairs_def 𝕜).mp hT _ _
      (isParallelPair_of_coord_attain C hy_att (coord_add_pair_left_attain C h12 hβ.le))
    rwa [T_add_smul T hTx] at hpar
  · push Not at hyξ_ge
    have hyξ_i3 : ‖C.coord (y + ξ • x) i₃‖ = 2 := by
      rw [coord_add_smul, hyc.2.2 i₃ h13.symm h23.symm, zero_add, norm_mul, hξ_norm, hx₃, mul_one]
    have hy_att3 : ‖C.coord (y + ξ • x) i₃‖ = ‖y + ξ • x‖ :=
      le_antisymm (norm_coord_le C _ i₃) (norm_le_of_forall_coord C fun j ↦ by
        rw [hyξ_i3]
        if hj1 : j = i₁ then exact hj1 ▸ hyξ_ge.le
        else if hj2 : j = i₂ then exact hj2 ▸ (by linarith) else exact h_out_y j hj1 hj2)
    have h_att_gamma : ∀ γ : 𝕜, (γ = 0 ∨ 1 + (star γ / (‖γ‖ : 𝕜)) * C.coord x i₂ ≠ 0) →
        IsParallelPair 𝕜 (T y) (T (C.e i₁ + γ • C.e i₂)) := fun γ hγ ↦ by
      let w := C.e i₁ + γ • C.e i₂; have hwc := coord_add_pair_spec C h12 γ
      obtain ⟨η, hi1_le, hi2_le⟩ : ∃ η : 𝕜,
          ‖C.coord (w + η • x) i₁‖ ≤ ‖η‖ ∧ ‖C.coord (w + η • x) i₂‖ ≤ ‖η‖ := by
        by_cases hγ0 : γ = 0
        · exact ⟨-2, by rw [coord_add_smul, hwc.1, hx₁, mul_one]; norm_num,
            by rw [coord_add_smul, hwc.2.1, hγ0, zero_add, norm_mul, hx₂, mul_one]⟩
        · obtain ⟨η, hη1, hη2⟩ := complex_ball_attains_norm hx₂ hγ0 (hγ.resolve_left hγ0)
          exact ⟨η, by rwa [coord_add_smul, hwc.1, hx₁, mul_one],
            by rw [coord_add_smul, hwc.2.1]; exact hη2⟩
      have hwη_i3 : ‖C.coord (w + η • x) i₃‖ = ‖η‖ := by
        rw [coord_add_smul, hwc.2.2 i₃ h13.symm h23.symm, zero_add, norm_mul, hx₃, mul_one]
      have hη3 : ‖C.coord (w + η • x) i₃‖ = ‖w + η • x‖ :=
        le_antisymm (norm_coord_le C _ i₃) (norm_le_of_forall_coord C fun j ↦ by
          rw [hwη_i3]
          if hj1 : j = i₁ then exact hj1 ▸ hi1_le
          else if hj2 : j = i₂ then exact hj2 ▸ hi2_le
          else rw [coord_add_smul, hwc.2.2 j hj1 hj2, zero_add, norm_mul]; exact
            mul_le_of_le_one_right (norm_nonneg η) ((norm_coord_le C x j).trans hxnorm.le))
      have hpar := (preservesParallelPairs_def 𝕜).mp hT _ _
        (isParallelPair_of_coord_attain C hy_att3 hη3)
      rwa [T_add_smul T hTx, T_add_smul T hTx] at hpar
    by_cases hcond : β = 0 ∨ 1 + (star β / (‖β‖ : 𝕜)) * C.coord x i₂ ≠ 0
    · exact h_att_gamma β hcond
    · push Not at hcond; rcases hcond with ⟨hβ0, hsum0⟩
      have hIm_ne : RCLike.im (RCLike.I : 𝕜) ≠ 0 := by
        rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
        · rw [h0, zero_mul] at hI; exact absurd (neg_eq_zero.mp hI.symm) one_ne_zero
        · exact h1 ▸ one_ne_zero
      let c : ℕ → 𝕜 := fun n ↦ 1 + (((n : ℝ) + 1)⁻¹ : ℝ) • (RCLike.I : 𝕜)
      let βn : ℕ → 𝕜 := fun n ↦ c n * β
      have hpar_n : ∀ n : ℕ, IsParallelPair 𝕜 (T y) (T (C.e i₁ + βn n • C.e i₂)) := fun n ↦
        h_att_gamma (βn n) (Or.inr fun hn0 ↦ by
          have hc_im : RCLike.im (c n) ≠ 0 := by
            dsimp only [c]; rw [map_add, RCLike.one_im, zero_add, RCLike.smul_im]
            exact mul_ne_zero (inv_ne_zero (Nat.cast_add_one_pos n).ne') hIm_ne
          have hβn0 : βn n ≠ 0 := mul_ne_zero (fun h0 ↦ hc_im (by rw [h0, RCLike.zero_im])) hβ0
          have heq3 : βn n / (‖βn n‖ : 𝕜) = β / (‖β‖ : 𝕜) := by
            have heq1 := (eq_neg_of_add_eq_zero_right hn0).trans
              (eq_neg_of_add_eq_zero_right hsum0).symm
            simpa [RCLike.star_def] using congrArg star (mul_right_cancel₀ hx₂_ne heq1)
          have hc_eq : c n = ((‖βn n‖ / ‖β‖ : ℝ) : 𝕜) := by
            have hmul := congrArg (· * (‖βn n‖ : 𝕜)) heq3
            rw [div_mul_cancel₀ _ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβn0))] at hmul
            exact mul_right_cancel₀ hβ0 (by push_cast; linear_combination hmul)
          exact hc_im (by rw [hc_eq, RCLike.ofReal_im]))
      have htend_c : Tendsto c atTop (𝓝 (1 : 𝕜)) := by
        simpa [c, one_div] using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat
          (𝕜 := ℝ)).smul (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (RCLike.I : 𝕜)) atTop _))
      have htend_T : Tendsto (fun n ↦ T (C.e i₁ + βn n • C.e i₂)) atTop (𝓝 (T z)) := by
        rw [show (fun n ↦ T (C.e i₁ + βn n • C.e i₂)) = fun n ↦ T (C.e i₁) + βn n • T (C.e i₂)
          from funext fun n ↦ by rw [map_add, map_smul]]
        simpa [z, map_add, map_smul, βn] using tendsto_const_nhds.add
          ((htend_c.mul tendsto_const_nhds).smul tendsto_const_nhds)
      exact isClosed_isParallelPair tendsto_const_nhds htend_T (Eventually.of_forall hpar_n)

private lemma exists_not_linearIndependent_single_aux {𝕜 ι X Y : Type*} [RCLike 𝕜]
    [LinearOrder ι] [Nontrivial ι] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (C : CoordSys 𝕜 ι X) {T : X →L[𝕜] Y}
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) (hT : PreservesParallelPairs 𝕜 T) :
    ∃ k j : ι, k < j ∧ ¬ LinearIndependent 𝕜 ![T (C.e k), T (C.e j)] := by
  classical
  obtain ⟨x, hx0, hTx⟩ : ∃ x : X, x ≠ 0 ∧ T x = 0 := by_contra fun h ↦ by
    push Not at h
    exact hker ((Submodule.eq_bot_iff _).mpr fun x hx ↦ by_contra fun hx0 ↦ h x hx0 hx)
  have h_ord : ∀ a b : ι, a ≠ b → ¬ LinearIndependent 𝕜 ![T (C.e a), T (C.e b)] →
      ∃ k j : ι, k < j ∧ ¬ LinearIndependent 𝕜 ![T (C.e k), T (C.e j)] := fun a b hab hdep ↦
    (lt_or_gt_of_ne hab).elim (⟨a, b, ·, hdep⟩) (⟨b, a, ·, linearIndependent_two_swap hdep⟩)
  by_cases h3 : ∃ i₁ i₂ i₃ : ι, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      C.coord x i₁ ≠ 0 ∧ C.coord x i₂ ≠ 0 ∧ C.coord x i₃ ≠ 0
  · obtain ⟨i₁, i₂, i₃, h12, h13, h23, hxi1, hxi2, hxi3⟩ := h3
    have h_pair : ∀ a b : ι, a ≠ b → (∀ α β : 𝕜, ‖α‖ < 1 → ‖β‖ < 1 →
          IsParallelPair 𝕜 (T (α • C.e a + C.e b)) (T (C.e a + β • C.e b))) →
        ∃ k j : ι, k < j ∧ ¬ LinearIndependent 𝕜 ![T (C.e k), T (C.e j)] := fun a b hab hc ↦
      h_ord a b hab (not_linearIndependent_two_of_rank_le_one _
        (rank_span_two_le_one_of_forall_parallel T (span_two_parallel_of_unitBall C hT hab hc))
        (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
    by_cases hneq : ∃ a b : ι, C.coord x a ≠ 0 ∧ C.coord x b ≠ 0 ∧ ‖C.coord x b‖ < ‖C.coord x a‖
    · obtain ⟨a, b, _, _, hlt⟩ := hneq
      exact h_pair a b (fun h ↦ lt_irrefl _ (h ▸ hlt)) fun _ _ ↦
        span_two_parallel_of_norm_lt C hT hTx (fun h ↦ lt_irrefl _ (h ▸ hlt)) hlt
    · push Not at hneq
      have heq_norm : ∀ a b : ι, C.coord x a ≠ 0 → C.coord x b ≠ 0 →
          ‖C.coord x a‖ = ‖C.coord x b‖ := fun a b ha hb ↦
        le_antisymm (hneq a b ha hb) (hneq b a hb ha)
      let x' : X := (C.coord x i₁)⁻¹ • x
      have hx'T : T x' = 0 := by simp [x', hTx]
      have hx'1 : C.coord x' i₁ = 1 := by simp [x', inv_mul_cancel₀ hxi1]
      have hunit : ∀ k : ι, C.coord x k ≠ 0 → ‖C.coord x' k‖ = 1 := fun k hk ↦ by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, heq_norm k i₁ hk hxi1,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxi1)]
      have hx'norm : ‖x'‖ = 1 := le_antisymm (norm_le_of_forall_coord C fun j ↦
          if hj : C.coord x j = 0 then by simp [x', hj] else by rw [hunit j hj])
        (by simpa [hx'1] using norm_coord_le C x' i₁)
      rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hI
      · exact h_pair i₁ i₂ h12 fun α β hα hβ ↦ span_two_parallel_of_three_eq_norm_real C hT
          hx'T h12 h13 h23 hx'1 (hunit i₂ hxi2) (hunit i₃ hxi3) hx'norm hI hα hβ
      · exact h_pair i₁ i₂ h12 fun α β hα hβ ↦ span_two_parallel_of_three_eq_norm_complex C hT
          hx'T h12 h13 h23 hx'1 (hunit i₂ hxi2) (hunit i₃ hxi3) hx'norm hI hα hβ
  · push Not at h3
    obtain ⟨i₁, hxi1⟩ : ∃ i₁ : ι, C.coord x i₁ ≠ 0 := by
      by_contra h0; push Not at h0; exact hx0 (C.inj (by ext i; simp [h0 i]))
    by_cases h_ex2 : ∃ i₂ : ι, i₂ ≠ i₁ ∧ C.coord x i₂ ≠ 0
    · obtain ⟨i₂, h21, hxi2⟩ := h_ex2
      have hx_eq : x = C.coord x i₁ • C.e i₁ + C.coord x i₂ • C.e i₂ := C.inj <| by
        ext j; have hsp := coord_pair_spec C h21.symm (C.coord x i₁) (C.coord x i₂)
        if hj1 : j = i₁ then rw [hj1, hsp.1] else if hj2 : j = i₂ then rw [hj2, hsp.2.1]
        else rw [hsp.2.2 j hj1 hj2, h3 i₁ i₂ j h21.symm (Ne.symm hj1) (Ne.symm hj2) hxi1 hxi2]
      refine h_ord i₁ i₂ h21.symm fun hli ↦ hxi1 ((Fintype.linearIndependent_iff.mp hli)
        ![C.coord x i₁, C.coord x i₂] (by
          rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← map_smul, ← map_smul, ← map_add, ← hx_eq, hTx]) 0)
    · push Not at h_ex2
      have hx_eq : x = C.coord x i₁ • C.e i₁ := C.inj <| by
        ext j; rw [map_smul, Pi.smul_apply, smul_eq_mul]
        if hj1 : j = i₁ then rw [hj1, C.e_self, mul_one]
        else rw [C.e_ne i₁ j hj1, mul_zero, h_ex2 j hj1]
      have hTe1 : T (C.e i₁) = 0 :=
        (smul_eq_zero.mp (by rw [← map_smul, ← hx_eq, hTx])).resolve_left hxi1
      obtain ⟨j, hj⟩ := exists_ne i₁
      exact h_ord i₁ j hj.symm fun hli ↦ (hli.ne_zero 0) (by simpa using hTe1)

private lemma rank_le_one_of_ker_ne_bot_aux {𝕜 ι X Y : Type*} [RCLike 𝕜] [LinearOrder ι]
    [Nontrivial ι] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (C : CoordSys 𝕜 ι X) (h3ι : ∀ a b : ι, ∃ c : ι, c ≠ a ∧ c ≠ b)
    {T : X →L[𝕜] Y} (hker : LinearMap.ker T.toLinearMap ≠ ⊥) (hT : PreservesParallelPairs 𝕜 T) :
    T.toLinearMap.rank ≤ 1 := by
  classical
  obtain ⟨k, j, hkj, hdep⟩ := exists_not_linearIndependent_single_aux C hker hT
  by_cases hTk : T (C.e k) = 0; · exact rank_le_one_of_apply_single_eq_zero_aux C hT hTk
  by_cases hTj : T (C.e j) = 0; · exact rank_le_one_of_apply_single_eq_zero_aux C hT hTj
  obtain ⟨c_jk, hc_jk⟩ := eq_smul_of_not_linearIndependent hTk (linearIndependent_two_swap hdep)
  let xk : 𝕜 := -c_jk; let x : X := xk • C.e k + (1 : 𝕜) • C.e j
  have hxk_ne : xk ≠ 0 := fun h0 ↦ hTj (by
    rw [hc_jk, show c_jk = 0 by linear_combination -h0, zero_smul])
  have hTx : T x = 0 := by simp [x, xk, map_add, map_smul, hc_jk, neg_smul]
  have hx_sp := coord_pair_spec C hkj.ne xk 1
  have hx_ne : x ≠ 0 := fun h0 ↦
    hxk_ne (by rw [← hx_sp.1]; exact (congrArg (fun z ↦ C.coord z k) h0).trans (by simp))
  let S : Finset ι := {k, j}
  have hxS : ∀ i ∉ S, C.coord x i = 0 := fun i hi ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hx_sp.2.2 i hi.1 hi.2
  have hV_rank := rank_image_vanishing_le_one_aux C hT hx_ne S hxS hTx
  obtain ⟨m, hmk, hmj⟩ := h3ι k j
  by_cases hTm : T (C.e m) = 0; · exact rank_le_one_of_apply_single_eq_zero_aux C hT hTm
  have he_m_mem : T (C.e m) ∈ Submodule.span 𝕜 (T '' {v : X | ∀ i ∈ S, C.coord v i = 0}) :=
    Submodule.subset_span ⟨C.e m, fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with hik | hij
      · exact hik ▸ C.e_ne m k hmk.symm
      · exact (Finset.mem_singleton.mp hij) ▸ C.e_ne m j hmj.symm, rfl⟩
  have hV_sub : ∀ v : X, (∀ i ∈ S, C.coord v i = 0) →
      T v ∈ Submodule.span 𝕜 ({T (C.e m)} : Set Y) := fun v hv ↦ by
    obtain ⟨c, hc⟩ := eq_smul_of_not_linearIndependent hTm
      (not_linearIndependent_two_of_rank_le_one _ hV_rank (Submodule.subset_span ⟨v, hv, rfl⟩)
        he_m_mem)
    rw [hc]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hTj_mem : T (C.e j) ∈ Submodule.span 𝕜 ({T (C.e k)} : Set Y) := by
    rw [hc_jk]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hrange : LinearMap.range T.toLinearMap ≤
      Submodule.span 𝕜 ({T (C.e k), T (C.e m)} : Set Y) := by
    rintro _ ⟨w, rfl⟩; let v : X := w - C.coord w k • C.e k - C.coord w j • C.e j
    have hv : ∀ i ∈ S, C.coord v i = 0 := fun i hi ↦ by
      have hsub : C.coord v i =
          C.coord w i - C.coord w k * C.coord (C.e k) i - C.coord w j * C.coord (C.e j) i := by
        simp [v]
      rcases Finset.mem_insert.mp hi with hik | hij
      · rw [hsub, hik, C.e_self, C.e_ne j k hkj.ne, mul_one, mul_zero, sub_zero, sub_self]
      · rw [hsub, Finset.mem_singleton.mp hij, C.e_self, C.e_ne k j hkj.ne', mul_zero, mul_one,
          sub_zero, sub_self]
    have hTw_eq : T w = T v + C.coord w k • T (C.e k) + C.coord w j • T (C.e j) := by
      dsimp only [v]; simp only [map_sub, map_smul]; abel
    change T w ∈ Submodule.span 𝕜 {T (C.e k), T (C.e m)}; rw [hTw_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.span_mono (by simp : ({T (C.e m)} : Set Y) ⊆ _) (hV_sub v hv))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.span_mono
        (by simp : ({T (C.e k)} : Set Y) ⊆ _) hTj_mem))
  have hlt_km : ‖C.coord x m‖ < ‖C.coord x k‖ := by
    rw [hx_sp.2.2 m hmk hmj, hx_sp.1, norm_zero]; exact norm_pos_iff.mpr hxk_ne
  exact (Submodule.rank_mono hrange).trans (rank_span_two_le_one_of_forall_parallel T
    (span_two_parallel_of_unitBall C hT hmk.symm fun _ _ hα hβ ↦
      span_two_parallel_of_norm_lt C hT hTx hmk.symm hlt_km hα hβ))

end CoordHelpers

/-! ### Coordinate projections for $\ell_\infty^n$, $\ell_\infty$, and $c_0$ -/

section ConcreteCoords

private def piLpSys (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    CoordSys 𝕜 (Fin n) (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) where
  coord := { toFun := fun x i ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  e j := PiLp.single ∞ j 1
  inj _ _ h := PiLp.ext fun i ↦ congrFun h i
  norm_eq z := PiLp.norm_eq_ciSup z
  bdd _ := Set.Finite.bddAbove (Set.finite_range _)
  e_self j := by dsimp; exact PiLp.single_eq_same (β := fun _ : Fin n ↦ 𝕜) ∞ j 1
  e_ne i j h := by dsimp; exact PiLp.single_eq_of_ne (β := fun _ : Fin n ↦ 𝕜) ∞ h 1

private def lpTopSys (𝕜 : Type*) [RCLike 𝕜] : CoordSys 𝕜 ℕ (lp (fun _ : ℕ ↦ 𝕜) ∞) where
  coord := { toFun := fun x i ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  e j := lp.single ∞ j 1
  inj _ _ h := lp.ext h
  norm_eq z := lp.norm_eq_ciSup z
  bdd z := (lp.memℓp z).bddAbove
  e_self k := lp.single_apply_self (E := fun _ : ℕ ↦ 𝕜) ∞ k 1
  e_ne k _ h := lp.single_apply_ne (E := fun _ : ℕ ↦ 𝕜) ∞ k 1 h

private def c0Sys (𝕜 : Type*) [RCLike 𝕜] : CoordSys 𝕜 ℕ C₀(ℕ, 𝕜) where
  coord := { toFun := fun x i ↦ x i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  e j := ZeroAtInftyContinuousMap.single j 1
  inj _ _ h := DFunLike.ext' h
  norm_eq z := ZeroAtInftyContinuousMap.norm_eq_iSup_norm z
  bdd z := ⟨‖z‖, by rintro _ ⟨i, rfl⟩; exact z.norm_coe_le_norm i⟩
  e_self k := ZeroAtInftyContinuousMap.single_eq_same k (1 : 𝕜)
  e_ne _ _ h := ZeroAtInftyContinuousMap.single_eq_of_ne h (1 : 𝕜)

end ConcreteCoords

/-! ### Lemma `lem-r1`: finitely supported kernel vectors and zero-image coordinates -/

section LemR1

variable {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- If `T : ℓ_∞^n → Y` preserves parallel pairs and `T x = 0` for a nonzero vector `x` supported
on `S`, then the image under `T` of vectors vanishing on `S` has rank at most `1`. -/
theorem piLpTop_rank_image_vanishing_le_one {n : ℕ}
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)} (hx0 : x ≠ 0) (S : Finset (Fin n))
    (hxS : ∀ j ∉ S, x j = 0) (hTx : T x = 0) :
    Module.rank 𝕜 (Submodule.span 𝕜 (T '' {v : PiLp ∞ (fun _ : Fin n ↦ 𝕜) |
      ∀ j ∈ S, v j = 0})) ≤ 1 := by
  have : Nonempty (Fin n) := by
    by_contra h; rw [not_nonempty_iff] at h; exact hx0 (PiLp.ext fun i ↦ (IsEmpty.false i).elim)
  exact rank_image_vanishing_le_one_aux (piLpSys 𝕜 n) hT hx0 S hxS hTx

/-- If `T : ℓ_∞ → Y` preserves parallel pairs and `T x = 0` for a nonzero vector `x` supported
on a finite set `S`, then the image under `T` of vectors vanishing on `S` has rank at most `1`. -/
theorem lpTop_rank_image_vanishing_le_one
    {T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {x : lp (fun _ : ℕ ↦ 𝕜) ∞} (hx0 : x ≠ 0) (S : Finset ℕ)
    (hxS : ∀ j ∉ S, x j = 0) (hTx : T x = 0) :
    Module.rank 𝕜 (Submodule.span 𝕜 (T '' {v : lp (fun _ : ℕ ↦ 𝕜) ∞ |
      ∀ j ∈ S, v j = 0})) ≤ 1 :=
  rank_image_vanishing_le_one_aux (lpTopSys 𝕜) hT hx0 S hxS hTx

/-- If `T : c_0 → Y` preserves parallel pairs and `T x = 0` for a nonzero vector `x` supported
on a finite set `S`, then the image under `T` of vectors vanishing on `S` has rank at most `1`. -/
theorem c0_rank_image_vanishing_le_one
    {T : C₀(ℕ, 𝕜) →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {x : C₀(ℕ, 𝕜)} (hx0 : x ≠ 0) (S : Finset ℕ)
    (hxS : ∀ j ∉ S, x j = 0) (hTx : T x = 0) :
    Module.rank 𝕜 (Submodule.span 𝕜 (T '' {v : C₀(ℕ, 𝕜) |
      ∀ j ∈ S, v j = 0})) ≤ 1 :=
  rank_image_vanishing_le_one_aux (c0Sys 𝕜) hT hx0 S hxS hTx

/-- If `T : ℓ_∞^n → Y` preserves parallel pairs and `T e_i = 0`, then `rank(T) ≤ 1`. -/
theorem piLpTop_rank_le_one_of_apply_single_eq_zero {n : ℕ}
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {i : Fin n} (hTi : T (PiLp.single ∞ i 1) = 0) :
    T.toLinearMap.rank ≤ 1 := by
  have : Nonempty (Fin n) := ⟨i⟩
  exact rank_le_one_of_apply_single_eq_zero_aux (piLpSys 𝕜 n) hT (i := i)
    (by simpa [piLpSys] using hTi)

/-- If `T : ℓ_∞ → Y` preserves parallel pairs and `T e_i = 0`, then `rank(T) ≤ 1`. -/
theorem lpTop_rank_le_one_of_apply_single_eq_zero
    {T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {i : ℕ} (hTi : T (lp.single ∞ i 1) = 0) :
    T.toLinearMap.rank ≤ 1 :=
  rank_le_one_of_apply_single_eq_zero_aux (lpTopSys 𝕜) hT hTi

/-- If `T : c_0 → Y` preserves parallel pairs and `T e_i = 0`, then `rank(T) ≤ 1`. -/
theorem c0_rank_le_one_of_apply_single_eq_zero
    {T : C₀(ℕ, 𝕜) →L[𝕜] Y} (hT : PreservesParallelPairs 𝕜 T)
    {i : ℕ} (hTi : T (ZeroAtInftyContinuousMap.single i 1) = 0) :
    T.toLinearMap.rank ≤ 1 :=
  rank_le_one_of_apply_single_eq_zero_aux (c0Sys 𝕜) hT hTi

end LemR1

/-! ### Lemma `lem-nind` and Theorem `th-ncom`: non-injective parallel pair preservers -/

section LemNindThNcom

variable {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A non-injective parallel pair preserver `T : ℓ_∞^n → Y` (`2 ≤ n`) maps some two standard
coordinate vectors `e_k, e_j` (`k < j`) to a linearly dependent pair. -/
theorem piLpTop_exists_not_linearIndependent_single {n : ℕ} (hn : 2 ≤ n)
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y}
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) (hT : PreservesParallelPairs 𝕜 T) :
    ∃ k j : Fin n, k < j ∧
      ¬ LinearIndependent 𝕜 ![T (PiLp.single ∞ k 1), T (PiLp.single ∞ j 1)] := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨k, j, hkj, hdep⟩ := exists_not_linearIndependent_single_aux (piLpSys 𝕜 n) hker hT
  exact ⟨k, j, hkj, by dsimp [piLpSys] at hdep; exact hdep⟩

/-- A non-injective parallel pair preserver `T : ℓ_∞ → Y` maps some two standard coordinate
vectors `e_k, e_j` (`k < j`) to a linearly dependent pair. -/
theorem lpTop_exists_not_linearIndependent_single
    {T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y}
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) (hT : PreservesParallelPairs 𝕜 T) :
    ∃ k j : ℕ, k < j ∧ ¬ LinearIndependent 𝕜 ![T (lp.single ∞ k 1), T (lp.single ∞ j 1)] :=
  exists_not_linearIndependent_single_aux (lpTopSys 𝕜) hker hT

/-- A non-injective parallel pair preserver `T : c_0 → Y` maps some two standard coordinate
vectors `e_k, e_j` (`k < j`) to a linearly dependent pair. -/
theorem c0_exists_not_linearIndependent_single
    {T : C₀(ℕ, 𝕜) →L[𝕜] Y}
    (hker : LinearMap.ker T.toLinearMap ≠ ⊥) (hT : PreservesParallelPairs 𝕜 T) :
    ∃ k j : ℕ, k < j ∧
      ¬ LinearIndependent 𝕜
        ![T (ZeroAtInftyContinuousMap.single k 1), T (ZeroAtInftyContinuousMap.single j 1)] :=
  exists_not_linearIndependent_single_aux (c0Sys 𝕜) hker hT

/-- A non-injective map `T : ℓ_∞^n → Y` (`2 ≤ n`) preserves parallel pairs if and only if
`rank(T) ≤ 1`. -/
theorem piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot {n : ℕ} (hn : 2 ≤ n)
    {T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y} (hker : LinearMap.ker T.toLinearMap ≠ ⊥) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  refine ⟨fun hT ↦ ?_, preservesParallelPairs_of_rank_le_one⟩
  by_cases hn2 : n = 2
  · subst hn2
    have hfin : Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin 2 ↦ 𝕜)) = 2 := by
      simpa using (PiLp.continuousLinearEquiv ∞ 𝕜 (fun _ : Fin 2 ↦ 𝕜)).toLinearEquiv.finrank_eq
    have hrn := T.toLinearMap.finrank_range_add_finrank_ker
    have hker_pos : 0 < Module.finrank 𝕜 (LinearMap.ker T.toLinearMap) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker)
    change Module.rank 𝕜 (LinearMap.range T.toLinearMap) ≤ 1
    rw [← Module.finrank_eq_rank]; exact_mod_cast (by omega : Module.finrank 𝕜 _ ≤ 1)
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    refine rank_le_one_of_ker_ne_bot_aux (piLpSys 𝕜 n) (fun a b ↦ ?_) hker hT
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((Finset.card_le_two.trans_lt (by omega : 2 < n)).trans_eq (Finset.card_fin n).symm)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc; exact ⟨c, hc.1, hc.2⟩

/-- A non-injective map `T : ℓ_∞ → Y` preserves parallel pairs if and only if `rank(T) ≤ 1`. -/
theorem lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot
    {T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y} (hker : LinearMap.ker T.toLinearMap ≠ ⊥) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 :=
  ⟨fun hT ↦ rank_le_one_of_ker_ne_bot_aux (lpTopSys 𝕜)
    (fun a b ↦ ⟨max a b + 1, by omega, by omega⟩) hker hT, preservesParallelPairs_of_rank_le_one⟩

/-- A non-injective map `T : c_0 → Y` preserves parallel pairs if and only if `rank(T) ≤ 1`. -/
theorem c0_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot
    {T : C₀(ℕ, 𝕜) →L[𝕜] Y} (hker : LinearMap.ker T.toLinearMap ≠ ⊥) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 :=
  ⟨fun hT ↦ rank_le_one_of_ker_ne_bot_aux (c0Sys 𝕜)
    (fun a b ↦ ⟨max a b + 1, by omega, by omega⟩) hker hT, preservesParallelPairs_of_rank_le_one⟩

end LemNindThNcom

/-! ### Introduction observations, strictly convex & finite-dimensional targets (Table 1) -/

section IntroAndTable1

private lemma rclike_strictConvexSpace (𝕜 : Type*) [RCLike 𝕜] : StrictConvexSpace ℝ 𝕜 := by
  refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne h2 ↦ hne ?_
  have hp := norm_add_sq_rclike x y
  have hm := norm_add_sq_rclike x (-y)
  have hre : RCLike.re (star x * (-y)) = -RCLike.re (star x * y) := by rw [mul_neg, map_neg]
  rw [hre, norm_neg, hx, hy] at hm
  rw [hx, hy, h2] at hp
  have hsq : ‖x - y‖ ^ 2 = 0 := by rw [sub_eq_add_neg]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma piLp_strictConvexSpace {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    StrictConvexSpace ℝ (PiLp p (fun _ : ι ↦ 𝕜)) := by
  let _ := rclike_strictConvexSpace 𝕜
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hfg h2 ↦ hfg ?_
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  have hsp (u : PiLp p (fun _ : ι ↦ 𝕜)) : ∑ i : ι, ‖u i‖ ^ p.toReal = ‖u‖ ^ p.toReal := by
    rw [PiLp.norm_eq_sum hq0, one_div,
      Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ ↦ by positivity) hq0.ne']
  have hmid : ‖(2⁻¹ : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, h2, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hconv := TauCeti.strictConvexOn_norm_rpow (E := 𝕜) hq
  have hle_pt (i : ι) : ‖((2⁻¹ : ℝ) • (f + g)) i‖ ^ p.toReal ≤
      2⁻¹ * ‖f i‖ ^ p.toReal + 2⁻¹ * ‖g i‖ ^ p.toReal := by
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] using
      hconv.convexOn.2 (mem_univ (f i)) (mem_univ (g i)) (by norm_num) (by norm_num) (by norm_num)
  have heq_pt := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle_pt i).1 <| by
    rw [hsp, hmid, Real.one_rpow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsp, hsp, hf, hg, Real.one_rpow]; norm_num
  ext i; by_contra hne
  have hlt := hconv.2 (mem_univ (f i)) (mem_univ (g i)) hne (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hpt := heq_pt i (Finset.mem_univ i)
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] at hpt hlt; linarith

private lemma lp_strictConvexSpace {𝕜 ι : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    StrictConvexSpace ℝ (lp (fun _ : ι ↦ 𝕜) p) := by
  let _ := rclike_strictConvexSpace 𝕜
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hfg h2 ↦ hfg ?_
  have hq : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq
  let m : lp (fun _ : ι ↦ 𝕜) p := (2⁻¹ : ℝ) • (f + g)
  have hmid : ‖m‖ = 1 := by
    dsimp [m]; rw [norm_smul, h2, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hconv := TauCeti.strictConvexOn_norm_rpow (E := 𝕜) hq
  have hle_pt (i : ι) : ‖m i‖ ^ p.toReal ≤ 2⁻¹ * ‖f i‖ ^ p.toReal + 2⁻¹ * ‖g i‖ ^ p.toReal := by
    simpa only [m, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_add,
      smul_eq_mul] using hconv.convexOn.2 (mem_univ (f i)) (mem_univ (g i))
        (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨i₀, hne⟩ : ∃ i : ι, f i ≠ g i := by
    by_contra h; push Not at h; exact hfg (lp.ext (funext h))
  have hlt : ‖m i₀‖ ^ p.toReal < 2⁻¹ * ‖f i₀‖ ^ p.toReal + 2⁻¹ * ‖g i₀‖ ^ p.toReal := by
    simpa only [m, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_add,
      smul_eq_mul] using hconv.2 (mem_univ (f i₀)) (mem_univ (g i₀)) hne
        (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hs_m : Summable fun i : ι ↦ ‖m i‖ ^ p.toReal := (lp.memℓp m).summable hq0
  have hs_f : Summable fun i : ι ↦ ‖f i‖ ^ p.toReal := (lp.memℓp f).summable hq0
  have hs_g : Summable fun i : ι ↦ ‖g i‖ ^ p.toReal := (lp.memℓp g).summable hq0
  have htsum_lt :=
    Summable.tsum_lt_tsum hle_pt hlt hs_m ((hs_f.mul_left 2⁻¹).add (hs_g.mul_left 2⁻¹))
  have hlhs : ∑' i : ι, ‖m i‖ ^ p.toReal = 1 := by
    rw [← lp.norm_rpow_eq_tsum hq0 m, hmid, Real.one_rpow]
  have hrhs : ∑' i : ι, (2⁻¹ * ‖f i‖ ^ p.toReal + 2⁻¹ * ‖g i‖ ^ p.toReal) = 1 := by
    rw [Summable.tsum_add (hs_f.mul_left 2⁻¹) (hs_g.mul_left 2⁻¹), tsum_mul_left, tsum_mul_left,
      ← lp.norm_rpow_eq_tsum hq0 f, ← lp.norm_rpow_eq_tsum hq0 g, hf, hg, Real.one_rpow]; norm_num
  linarith

private lemma linearMap_not_linearIndependent {𝕜 X Y : Type*} [Ring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y] (T : X →ₗ[𝕜] Y) {x y : X}
    (h : ¬ LinearIndependent 𝕜 ![x, y]) : ¬ LinearIndependent 𝕜 ![T x, T y] := by
  intro hli
  rw [Fintype.linearIndependent_iff] at h hli
  apply h
  intro g hg
  apply hli g
  have hsum : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
  have hTsum : g 0 • T x + g 1 • T y = 0 := by
    calc g 0 • T x + g 1 • T y = T (g 0 • x + g 1 • y) := by rw [map_add, map_smul, map_smul]
      _ = 0 := by rw [hsum, map_zero]
  simpa [Fin.sum_univ_two] using hTsum

private lemma rank_le_one_of_strictConvex_of_forall_parallel {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] [StrictConvexSpace ℝ Y]
    {x₀ : X} (hxpar : ∀ z : X, IsParallelPair 𝕜 x₀ z) {T : X →L[𝕜] Y}
    (hT : PreservesParallelPairs 𝕜 T) (h0 : T x₀ = 0 → T.toLinearMap.rank ≤ 1) :
    T.toLinearMap.rank ≤ 1 := by
  by_cases hTx0 : T x₀ = 0
  · exact h0 hTx0
  · have hle : LinearMap.range T.toLinearMap ≤ Submodule.span 𝕜 ({T x₀} : Set Y) := by
      rintro _ ⟨z, rfl⟩
      have hdep : ¬ LinearIndependent 𝕜 ![T x₀, T z] :=
        isParallelPair_iff_not_linearIndependent.mp ((preservesParallelPairs_def 𝕜).mp hT x₀ z
          (hxpar z))
      obtain ⟨c, hc⟩ := eq_smul_of_not_linearIndependent hTx0 (linearIndependent_two_swap hdep)
      change T z ∈ Submodule.span 𝕜 ({T x₀} : Set Y)
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    exact (Submodule.rank_mono hle).trans (by simpa using rank_span_le (R := 𝕜) ({T x₀} : Set Y))

/-- Parallel pair preservers need not preserve TEA pairs (`TEA_preserver-v4.tex:86`): the first
coordinate projection `ℓ_∞^2 → ℝ` has rank `1` (hence preserves parallel pairs) yet does not
preserve TEA pairs. -/
theorem exists_preservesParallelPairs_not_preservesTEAPairs :
    ∃ T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ,
      PreservesParallelPairs ℝ T ∧ ¬ PreservesTEAPairs T := by
  let T : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] ℝ := PiLp.proj ∞ (fun _ : Fin 2 ↦ ℝ) 0
  refine ⟨T, preservesParallelPairs_of_rank_le_one ?_, fun htea ↦ ?_⟩
  · have hrank : Module.rank ℝ ℝ = 1 := CommSemiring.rank_self ℝ
    exact (Submodule.rank_le (LinearMap.range T.toLinearMap)).trans_eq hrank
  · let x : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![1, 1]
    let y : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![-1, 1]
    have hx : ‖x 1‖ = ‖x‖ := by
      rw [PiLp.norm_eq_ciSup]
      have hsup : (⨆ i : Fin 2, ‖x i‖) = 1 := by
        refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [x]) ?_
        exact (by simp [x] : ‖x 1‖ = 1).symm.trans_le
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun i : Fin 2 ↦ ‖x i‖)) 1)
      rw [hsup]; simp [x]
    have hy : ‖y 1‖ = ‖y‖ := by
      rw [PiLp.norm_eq_ciSup]
      have hsup : (⨆ i : Fin 2, ‖y i‖) = 1 := by
        refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [y]) ?_
        exact (by simp [y] : ‖y 1‖ = 1).symm.trans_le
          (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun i : Fin 2 ↦ ‖y i‖)) 1)
      rw [hsup]; simp [y]
    have hxy : IsTEAPair x y := PiLp.isTEAPair_top_iff.mpr ⟨1, hx, hy, by
      rw [isTEAPair_def]; simp [x, y]⟩
    have hTxy := preservesTEAPairs_def.mp htea x y hxy
    have hTx : T x = 1 := rfl
    have hTy : T y = -1 := rfl
    rw [isTEAPair_def, hTx, hTy] at hTxy
    norm_num at hTxy

/-- Every bounded linear map from a strictly convex space `X` preserves parallel pairs
(`TEA_preserver-v4.tex:80, 87`). -/
theorem strictConvex_domain_preservesParallelPairs {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [StrictConvexSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) :
    PreservesParallelPairs 𝕜 T := (preservesParallelPairs_def 𝕜).mpr fun _ _ hxy ↦
  isParallelPair_of_linearDependent
    (linearMap_not_linearIndependent T.toLinearMap
      (isParallelPair_iff_not_linearIndependent.mp hxy))

/-- In `ℓ_p^ι` (`1 < p < ∞`), two vectors form a parallel pair if and only if they are linearly
dependent (`TEA_preserver-v4.tex:87`). -/
theorem piLp_isParallelPair_iff_not_linearIndependent {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (x y : PiLp p (fun _ : ι ↦ 𝕜)) :
    IsParallelPair 𝕜 x y ↔ ¬ LinearIndependent 𝕜 ![x, y] := by
  let _ := piLp_strictConvexSpace (𝕜 := 𝕜) (ι := ι) hp hp_top
  exact isParallelPair_iff_not_linearIndependent

/-- In `ℓ_p(ι)` (`1 < p < ∞`), two vectors form a parallel pair if and only if they are linearly
dependent (`TEA_preserver-v4.tex:87`). -/
theorem lp_isParallelPair_iff_not_linearIndependent {𝕜 ι : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (x y : lp (fun _ : ι ↦ 𝕜) p) :
    IsParallelPair 𝕜 x y ↔ ¬ LinearIndependent 𝕜 ![x, y] := by
  let _ := lp_strictConvexSpace (𝕜 := 𝕜) (ι := ι) hp hp_top
  exact isParallelPair_iff_not_linearIndependent

/-- For `1 < p < ∞`, every bounded linear map `T : ℓ_p^ι → Y` preserves parallel pairs
(`TEA_preserver-v4.tex:87`). -/
theorem piLp_preservesParallelPairs_of_one_lt_of_ne_top {𝕜 ι Y : Type*} [RCLike 𝕜] [Fintype ι]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (T : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] Y) :
    PreservesParallelPairs 𝕜 T := by
  let _ := piLp_strictConvexSpace (𝕜 := 𝕜) (ι := ι) hp hp_top
  exact strictConvex_domain_preservesParallelPairs T

/-- For `1 < p < ∞`, every bounded linear map `T : ℓ_p(ι) → Y` preserves parallel pairs
(`TEA_preserver-v4.tex:87`). -/
theorem lp_preservesParallelPairs_of_one_lt_of_ne_top {𝕜 ι Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (T : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] Y) :
    PreservesParallelPairs 𝕜 T := by
  let _ := lp_strictConvexSpace (𝕜 := 𝕜) (ι := ι) hp hp_top
  exact strictConvex_domain_preservesParallelPairs T

/-- **Counterexample to the unrestricted `ℓ_q` codomain claim (`TEA_preserver-v4.tex:87`)**: the
identity operator on `ℓ₂` has `1 < 2 < ∞` and preserves parallel pairs, yet `¬ rank(id) ≤ 1`. -/
theorem exists_counterexample_intro_strictConvex_codomain_rank :
    ∃ (q : ℝ≥0∞) (_ : Fact (1 ≤ q)) (T : lp (fun _ : ℕ ↦ ℝ) q →L[ℝ] lp (fun _ : ℕ ↦ ℝ) q),
      1 < q ∧ q ≠ ∞ ∧ PreservesParallelPairs ℝ T ∧ ¬ T.toLinearMap.rank ≤ 1 := by
  have h1lt : (1 : ℝ≥0∞) < 2 := by norm_num
  have hne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨h1lt.le⟩
  refine ⟨2, ‹_›, ContinuousLinearMap.id ℝ _, h1lt, hne,
    lp_preservesParallelPairs_of_one_lt_of_ne_top h1lt hne _, fun hrank ↦ ?_⟩
  have hgt : 1 < Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := rank_lp_gt_one 2
  have hid : (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).toLinearMap.rank =
      Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    have htop : LinearMap.range
        (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).toLinearMap = ⊤ :=
      LinearMap.range_id
    exact (LinearEquiv.ofTop _ htop).rank_eq
  exact not_le_of_gt hgt (hid ▸ hrank)

/-- A bounded linear map `T : ℓ_∞^n → Y` (`1 ≤ n`) into a strictly convex space `Y` preserves
parallel pairs if and only if `rank(T) ≤ 1` (Table 1 rows 4–5, `TEA_preserver-v4.tex:124–127`). -/
theorem piLpTop_to_strictConvex_preservesParallelPairs_iff {𝕜 Y : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 1 ≤ n) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] [StrictConvexSpace ℝ Y] (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  refine ⟨fun hT ↦ ?_, preservesParallelPairs_of_rank_le_one⟩
  let x₀ : PiLp ∞ (fun _ : Fin n ↦ 𝕜) := WithLp.toLp ∞ (fun _ ↦ 1)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hx0 : x₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun u : PiLp ∞ (fun _ : Fin n ↦ 𝕜) ↦ u ⟨0, by omega⟩) h
    simp [x₀] at this
  have hxnorm : ∀ i : Fin n, ‖x₀ i‖ = ‖x₀‖ := fun i ↦ by
    have h1 : ‖x₀‖ = 1 := by rw [PiLp.norm_eq_ciSup]; simp [x₀]
    simp [x₀, h1]
  have hxpar : ∀ z : PiLp ∞ (fun _ : Fin n ↦ 𝕜), IsParallelPair 𝕜 x₀ z := fun z ↦ by
    obtain ⟨i, hi⟩ := Finite.exists_max fun j : Fin n ↦ ‖z j‖
    have hzi : ‖z i‖ = ‖z‖ :=
      le_antisymm (PiLp.norm_apply_le z i) (by rw [PiLp.norm_eq_ciSup]; exact ciSup_le hi)
    exact PiLp.isParallelPair_top_rclike_iff.mpr ⟨i, hxnorm i, hzi⟩
  refine rank_le_one_of_strictConvex_of_forall_parallel hxpar hT fun hTx0 ↦ ?_
  by_cases hn1 : n = 1
  · subst hn1
    refine rank_le_one 0 fun ⟨_, z, rfl⟩ ↦ ⟨0, Subtype.ext ?_⟩
    have hz_eq : z = z 0 • x₀ := by
      ext i
      fin_cases i
      simp [x₀]
    change (0 : 𝕜) • (0 : Y) = T z
    rw [hz_eq, map_smul, hTx0, smul_zero, smul_zero]
  · have hker : LinearMap.ker T.toLinearMap ≠ ⊥ := fun hbot ↦
      hx0 ((Submodule.eq_bot_iff _).mp hbot x₀ hTx0)
    exact (piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot (by omega : 2 ≤ n) hker).mp
      hT

/-- A bounded linear map `T : ℓ_∞ → Y` into a strictly convex space `Y` preserves parallel pairs
if and only if `rank(T) ≤ 1` (Table 1 row 5, `TEA_preserver-v4.tex:126–127`). -/
theorem lpTop_to_strictConvex_preservesParallelPairs_iff {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [StrictConvexSpace ℝ Y] (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  refine ⟨fun hT ↦ ?_, preservesParallelPairs_of_rank_le_one⟩
  let x₀ : lp (fun _ : ℕ ↦ 𝕜) ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, fun _ ⟨_, h⟩ ↦ h ▸ by simp⟩⟩
  have hx0 : x₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun u : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ u 0) h; simp [x₀] at this
  refine rank_le_one_of_strictConvex_of_forall_parallel
    (lp.isParallelPair_top_of_forall_norm_eq_one (x := x₀) fun _ ↦ norm_one) hT fun hTx0 ↦ ?_
  have hker : LinearMap.ker T.toLinearMap ≠ ⊥ := fun hbot ↦
    hx0 ((Submodule.eq_bot_iff _).mp hbot x₀ hTx0)
  exact (lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hker).mp hT

/-- A bounded linear map `T : c_0 → Y` into a strictly convex space `Y` preserves parallel pairs
if and only if `rank(T) ≤ 1`. -/
theorem c0_to_strictConvex_preservesParallelPairs_iff {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    [StrictConvexSpace ℝ Y] (T : C₀(ℕ, 𝕜) →L[𝕜] Y) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  refine ⟨fun hT ↦ ?_, preservesParallelPairs_of_rank_le_one⟩
  let e₀ : C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.single 0 (1 : 𝕜)
  by_cases hTe0 : T e₀ = 0
  · exact c0_rank_le_one_of_apply_single_eq_zero hT hTe0
  · have he₀_norm : ‖e₀‖ = 1 := by
      refine le_antisymm ?_ (by simp [e₀])
      rw [ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
      exact ciSup_le fun i ↦ by by_cases hi : i = 0 <;> simp [e₀, hi]
    have hle : LinearMap.range T.toLinearMap ≤ Submodule.span 𝕜 ({T e₀} : Set Y) := by
      rintro _ ⟨z, rfl⟩
      let c : 𝕜 := ((2 * ‖z‖ + 1 : ℝ) : 𝕜)
      let w : C₀(ℕ, 𝕜) := c • e₀ + z
      have hw0_ge : ‖z‖ + 1 ≤ ‖w 0‖ := by
        have htri := norm_sub_norm_le c (-z 0)
        have hc : ‖c‖ = 2 * ‖z‖ + 1 := by
          dsimp [c]; rw [RCLike.norm_ofReal, abs_of_nonneg (by linarith [norm_nonneg z])]
        have hw0 : w 0 = c + z 0 := by
          change c * e₀ 0 + z 0 = c + z 0
          simp [e₀]
        rw [sub_neg_eq_add, ← hw0, hc, norm_neg] at htri
        linarith [z.norm_coe_le_norm 0]
      have hw_norm : ‖w 0‖ = ‖w‖ := by
        refine le_antisymm (w.norm_coe_le_norm 0) ?_
        rw [ZeroAtInftyContinuousMap.norm_eq_iSup_norm]
        refine ciSup_le fun i ↦ ?_
        by_cases hi : i = 0
        · rw [hi]
        · have hwi : w i = z i := by
            change c * e₀ i + z i = z i
            simp [e₀, hi]
          rw [hwi]
          exact (z.norm_coe_le_norm i).trans (by linarith)
      have hpar_e0w : IsParallelPair 𝕜 e₀ w := ZeroAtInftyContinuousMap.isParallelPair_iff.mpr
        ⟨0, by simp [e₀, he₀_norm], hw_norm⟩
      have hdep : ¬ LinearIndependent 𝕜 ![T e₀, T w] :=
        isParallelPair_iff_not_linearIndependent.mp ((preservesParallelPairs_def 𝕜).mp hT e₀ w
          hpar_e0w)
      obtain ⟨α, hα⟩ := eq_smul_of_not_linearIndependent hTe0 (linearIndependent_two_swap hdep)
      have hTz : T z = (α - c) • T e₀ := by
        calc T z = T w - c • T e₀ := by simp [w, map_add, map_smul]
          _ = α • T e₀ - c • T e₀ := by rw [hα]
          _ = (α - c) • T e₀ := by rw [sub_smul]
      change T z ∈ Submodule.span 𝕜 ({T e₀} : Set Y)
      rw [hTz]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    exact (Submodule.rank_mono hle).trans (by simpa using rank_span_le (R := 𝕜) ({T e₀} : Set Y))

/-- Repair of `TEA_preserver-v4.tex:87` for `ℓ_∞^n → ℓ_q^m` (`1 ≤ n`, `1 < q < ∞`). -/
theorem piLpTop_to_piLp_preservesParallelPairs_iff {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (hn : 1 ≤ n) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] PiLp q (fun _ : Fin m ↦ 𝕜)) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  let _ := piLp_strictConvexSpace (𝕜 := 𝕜) (ι := Fin m) hq hq_top
  exact piLpTop_to_strictConvex_preservesParallelPairs_iff hn T

/-- Repair of `TEA_preserver-v4.tex:87` for `ℓ_∞ → ℓ_q^m` (`1 < q < ∞`). -/
theorem lpTop_to_piLp_preservesParallelPairs_iff {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] PiLp q (fun _ : Fin m ↦ 𝕜)) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  let _ := piLp_strictConvexSpace (𝕜 := 𝕜) (ι := Fin m) hq hq_top
  exact lpTop_to_strictConvex_preservesParallelPairs_iff T

/-- Repair of `TEA_preserver-v4.tex:87` for `c_0 → ℓ_q^m` (`1 < q < ∞`). -/
theorem c0_to_piLp_preservesParallelPairs_iff {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (T : C₀(ℕ, 𝕜) →L[𝕜] PiLp q (fun _ : Fin m ↦ 𝕜)) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  let _ := piLp_strictConvexSpace (𝕜 := 𝕜) (ι := Fin m) hq hq_top
  exact c0_to_strictConvex_preservesParallelPairs_iff T

/-- Repair of `TEA_preserver-v4.tex:87` for `ℓ_∞^n → ℓ_q(κ)` (`1 ≤ n`, `1 < q < ∞`). -/
theorem piLpTop_to_lp_preservesParallelPairs_iff {𝕜 κ : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 1 ≤ n) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] lp (fun _ : κ ↦ 𝕜) q) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  let _ := lp_strictConvexSpace (𝕜 := 𝕜) (ι := κ) hq hq_top
  exact piLpTop_to_strictConvex_preservesParallelPairs_iff hn T

/-- Repair of `TEA_preserver-v4.tex:87` for `ℓ_∞ → ℓ_q(κ)` (`1 < q < ∞`). -/
theorem lpTop_to_lp_preservesParallelPairs_iff {𝕜 κ : Type*} [RCLike 𝕜]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : κ ↦ 𝕜) q) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  let _ := lp_strictConvexSpace (𝕜 := 𝕜) (ι := κ) hq hq_top
  exact lpTop_to_strictConvex_preservesParallelPairs_iff T

/-- Repair of `TEA_preserver-v4.tex:87` for `c_0 → ℓ_q(κ)` (`1 < q < ∞`). -/
theorem c0_to_lp_preservesParallelPairs_iff {𝕜 κ : Type*} [RCLike 𝕜]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞)
    (T : C₀(ℕ, 𝕜) →L[𝕜] lp (fun _ : κ ↦ 𝕜) q) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 := by
  let _ := lp_strictConvexSpace (𝕜 := 𝕜) (ι := κ) hq hq_top
  exact c0_to_strictConvex_preservesParallelPairs_iff T

/-- Every bounded linear map from `ℓ_∞` into a finite-dimensional space `Y` has nontrivial
kernel. -/
theorem lpTop_ker_ne_bot_of_finiteDimensional {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y) : LinearMap.ker T.toLinearMap ≠ ⊥ := by
  intro hbot
  let d := Module.finrank 𝕜 Y + 1
  let e : Fin d → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun i ↦ lp.single ∞ (i : ℕ) (1 : 𝕜)
  have hli : LinearIndependent 𝕜 e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hk := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) ∞ ↦ f (k : ℕ)) hg
    have heval : ∀ s : Finset (Fin d),
        (∑ i ∈ s, g i • e i) (k : ℕ) = ∑ i ∈ s, g i * e i (k : ℕ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, ih]
    rw [heval, lp.coeFn_zero, Pi.zero_apply, Finset.sum_eq_single k] at hk
    · simpa [e, lp.single_apply_self] using hk
    · intro i _ hik
      have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hik (Fin.ext h.symm)
      simp [e, hne]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hliT : LinearIndependent 𝕜 (fun i : Fin d ↦ T (e i)) :=
    hli.map' T.toLinearMap hbot
  have hle : d ≤ Module.finrank 𝕜 Y := by
    simpa [d] using hliT.fintype_card_le_finrank
  omega

/-- Every bounded linear map from `c_0` into a finite-dimensional space `Y` has nontrivial
kernel. -/
theorem c0_ker_ne_bot_of_finiteDimensional {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (T : C₀(ℕ, 𝕜) →L[𝕜] Y) : LinearMap.ker T.toLinearMap ≠ ⊥ := by
  intro hbot
  let d := Module.finrank 𝕜 Y + 1
  have hli : LinearIndependent 𝕜
      (fun i : Fin d ↦ ZeroAtInftyContinuousMap.single (i : ℕ) (1 : 𝕜)) :=
    (ZeroAtInftyContinuousMap.linearIndependent_single_one (R := 𝕜) (I := ℕ)).comp
      (fun i : Fin d ↦ (i : ℕ)) Fin.val_injective
  have hliT : LinearIndependent 𝕜
      (fun i : Fin d ↦ T (ZeroAtInftyContinuousMap.single (i : ℕ) (1 : 𝕜))) :=
    hli.map' T.toLinearMap hbot
  have hle : d ≤ Module.finrank 𝕜 Y := by
    simpa [d] using hliT.fintype_card_le_finrank
  omega

/-- Every bounded linear map `T : ℓ_∞^n → Y` into a finite-dimensional space `Y` with
`finrank 𝕜 Y < n` has nontrivial kernel. -/
theorem piLpTop_ker_ne_bot_of_finrank_lt {𝕜 Y : Type*} [RCLike 𝕜] {n : ℕ}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (hdim : Module.finrank 𝕜 Y < n) (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y) :
    LinearMap.ker T.toLinearMap ≠ ⊥ := by
  intro hbot
  have hdom : Module.finrank 𝕜 (PiLp ∞ (fun _ : Fin n ↦ 𝕜)) = n := by
    simpa using (PiLp.continuousLinearEquiv ∞ 𝕜 (fun _ : Fin n ↦ 𝕜)).toLinearEquiv.finrank_eq
  have hrk := T.toLinearMap.finrank_range_add_finrank_ker
  have hker0 : Module.finrank 𝕜 (LinearMap.ker T.toLinearMap) = 0 := by
    rw [hbot, finrank_bot]
  have hrng : Module.finrank 𝕜 (LinearMap.range T.toLinearMap) ≤ Module.finrank 𝕜 Y :=
    Submodule.finrank_le _
  omega

/-- A bounded linear map `T : ℓ_∞ → Y` into a finite-dimensional space `Y` preserves parallel
pairs if and only if `rank(T) ≤ 1` (Table 1 row 6, `TEA_preserver-v4.tex:129`). -/
theorem lpTop_to_finiteDimensional_preservesParallelPairs_iff {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (T : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] Y) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 :=
  lpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot
    (lpTop_ker_ne_bot_of_finiteDimensional T)

/-- A bounded linear map `T : c_0 → Y` into a finite-dimensional space `Y` preserves parallel
pairs if and only if `rank(T) ≤ 1` (Table 1 row 6, `TEA_preserver-v4.tex:129`). -/
theorem c0_to_finiteDimensional_preservesParallelPairs_iff {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (T : C₀(ℕ, 𝕜) →L[𝕜] Y) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 :=
  c0_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot (c0_ker_ne_bot_of_finiteDimensional T)

/-- A bounded linear map `T : ℓ_∞^n → Y` (`2 ≤ n`) into a finite-dimensional space `Y` with
`finrank 𝕜 Y < n` preserves parallel pairs if and only if `rank(T) ≤ 1` (Table 1 row 7,
`TEA_preserver-v4.tex:131`). -/
theorem piLpTop_finrank_lt_preservesParallelPairs_iff {𝕜 Y : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    (hdim : Module.finrank 𝕜 Y < n) (T : PiLp ∞ (fun _ : Fin n ↦ 𝕜) →L[𝕜] Y) :
    PreservesParallelPairs 𝕜 T ↔ T.toLinearMap.rank ≤ 1 :=
  piLpTop_preservesParallelPairs_iff_rank_le_one_of_ker_ne_bot hn
    (piLpTop_ker_ne_bot_of_finrank_lt hdim T)

end IntroAndTable1

end Papers.arxiv_2606_03281
