module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Ben Daniel, "Constant-Probability
   Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$", arXiv:2609.29302,
   https://arxiv.org/abs/2609.29302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29302.ExplicitFamilies
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiscale Affine-Flag Sum, Constant Collapse, and Logarithmic Threshold (`§1.1`, `§3.5`)

This module formalizes Section 1.1 (`Theorems 1.1–1.2`) and the multiscale theorems of Section 3.5
(`Lemma 3.12`, `Theorem 3.13`, `Corollary 3.14`, and `Theorem 3.15`) of Sebastian Ben Daniel,
*"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`):

1. **Lemma 3.12 (`lem:scalesum`), Uniform Multiscale Family `ℱ_d`, Theorem 3.13 (`thm:constants`),
   Corollary 3.14 (`cor:constants`), and Theorem 1.1 (`thm:constantintro`)**: every constant
   `0 < ε ≤ 1` obstructs bounded-witness (`≤ 2^{⌊2/ε⌋}`) affine isolation unless `NP ⊆ P/poly`,
   giving the exact equivalence `Corollary 3.14`.
2. **Theorem 3.15 (`thm:logarithmic`), Theorem 1.2 (`thm:logintro`), and Witness-Length Corollary**:
   sampled polynomial-size multiscale region families `ℱ_ℓ` (`c(ℱ_ℓ) ≤ 3 / ⌊log₂ ℓ⌋`) yield
   `NP ⊆ P/poly` from `10 / log₂ L` isolation on affine inputs with at most `L^{1/3}` witnesses
   (and from witness-length guarantee `p_wit(n) ≥ 10 / log₂ n`).
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM PaperLib
open scoped BigOperators

/-! ### 1. Multiscale Affine-Flag Sum (`Lemma 3.12`), Constant-Success Collapse (`Theorem 3.13`,
`Corollary 3.14`, `Theorem 1.1`) -/

/-- **Lemma 3.12 (`lem:scalesum` — Multiscale affine-flag sum)**: For every `d : ℕ` and every fixed
`T ⊆ Fin d → ZMod 2`, summing the uniform singleton-intersection probabilities across dimensions
`0 ≤ s < d` gives at most `2 - 2 ^ (1 - (d : ℤ)) ≤ 2`. -/
theorem lem_scalesum (d : ℕ) (T : Finset (Fin d → ZMod 2)) :
    (∑ s ∈ Finset.range d,
      (((BinaryAffine.affineFlatsOfDim d s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
        ((BinaryAffine.affineFlatsOfDim d s).card : ℝ)) ≤
      2 - (2 : ℝ) ^ (1 - (d : ℤ)) ∧
    2 - (2 : ℝ) ^ (1 - (d : ℤ)) ≤ 2 :=
  ⟨BinaryAffine.sum_prob_inter_affineFlatsOfDim_eq_one_le d T,
    by have : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (d : ℤ)) := zpow_nonneg (by norm_num) _; linarith⟩

/-- **Uniform multiscale family `ℱ_d` (`Equation (3.7)`)**: For `d ≥ 1`, let
`A_s = |Aff_s(𝔽_2^d)|` and `M = lcm_{0 ≤ s < d} A_s`, and list each `s`-flat `M / A_s` times so
every dimension `0 ≤ s < d` has exact total weight `1 / d`. -/
@[expose]
noncomputable def multiscaleUniformFamily (d : ℕ) (hd : 1 ≤ d) : RegionFamily :=
  let A (s : ℕ) : ℕ := (BinaryAffine.affineFlatsOfDim d s).card
  let M : ℕ := (Finset.range d).lcm A
  let flatList : List (Finset (Fin d → ZMod 2)) :=
    (List.range d).flatMap fun s =>
      (BinaryAffine.affineFlatsOfDim d s).toList.flatMap fun K =>
        List.replicate (M / A s) K
  have hM_pos : 0 < M := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨s, hs_mem, hAs0⟩ := h0
    have hne := BinaryAffine.affineFlatsOfDim_nonempty (Finset.mem_range.mp hs_mem).le
    exact Finset.card_ne_zero.mpr hne hAs0
  have hlen_eq : flatList.length = d * M := by
    dsimp only [flatList]
    rw [List.length_flatMap]
    have hslice : ∀ s ∈ List.range d,
        (((BinaryAffine.affineFlatsOfDim d s).toList.flatMap fun K =>
          List.replicate (M / A s) K).length) = M := by
      intro s hs
      have hsd : s < d := List.mem_range.mp hs
      have hdvd : A s ∣ M := Finset.dvd_lcm (Finset.mem_range.mpr hsd)
      rw [List.length_flatMap]
      have hmap_rep : ((BinaryAffine.affineFlatsOfDim d s).toList.map
          (fun K => (List.replicate (M / A s) K).length)) =
          List.replicate (A s) (M / A s) :=
        List.ext_getElem (by simp [A]) fun _ _ _ => by simp
      rw [hmap_rep, List.sum_replicate, smul_eq_mul]
      exact Nat.mul_div_cancel' hdvd
    have hmap_M : ((List.range d).map
        (fun s => ((BinaryAffine.affineFlatsOfDim d s).toList.flatMap fun K =>
          List.replicate (M / A s) K).length)) = List.replicate d M :=
      List.ext_getElem (by simp) fun s hs _ => by
        simp only [List.length_map, List.length_range] at hs
        simpa using hslice s (List.mem_range.mpr hs)
    rw [hmap_M, List.sum_replicate, smul_eq_mul]
  RegionFamily.ofFlatList hd flatList (by rw [hlen_eq]; nlinarith) fun K hK => by
    obtain ⟨s, _, hKs⟩ := List.mem_flatMap.mp hK
    obtain ⟨K', hK'_mem, hrep⟩ := List.mem_flatMap.mp hKs
    rw [List.eq_of_mem_replicate hrep]
    exact ⟨s, BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_toList.mp hK'_mem)⟩

/-- Exact regional singleton frequency, `c(ℱ_d) ≤ 2 / d`, and `sMax ≤ d - 1` for
`multiscaleUniformFamily d hd` (`Equation (3.7)`). -/
theorem multiscaleUniformFamily_props {d : ℕ} (hd : 1 ≤ d) :
    let F := multiscaleUniformFamily d hd
    F.d = d ∧
    F.sMax ≤ d - 1 ∧
    (∀ T : Finset (Fin d → ZMod 2),
      F.singletonFreq T =
        (1 / (d : ℝ)) * ∑ s ∈ Finset.range d,
          (((BinaryAffine.affineFlatsOfDim d s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
            ((BinaryAffine.affineFlatsOfDim d s).card : ℝ)) ∧
    F.c ≤ 2 / (d : ℝ) := by
  classical
  intro F
  set A : ℕ → ℕ := fun s => (BinaryAffine.affineFlatsOfDim d s).card
  set M : ℕ := (Finset.range d).lcm A
  have hM_pos : 0 < M := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨s, hs_mem, hAs0⟩ := h0
    exact Finset.card_ne_zero.mpr
      (BinaryAffine.affineFlatsOfDim_nonempty (Finset.mem_range.mp hs_mem).le) hAs0
  let flatList : List (Finset (Fin d → ZMod 2)) :=
    (List.range d).flatMap fun s =>
      (BinaryAffine.affineFlatsOfDim d s).toList.flatMap fun K =>
        List.replicate (M / A s) K
  have hlen_eq : flatList.length = d * M := by
    dsimp only [flatList]
    rw [List.length_flatMap]
    have hslice : ∀ s ∈ List.range d,
        (((BinaryAffine.affineFlatsOfDim d s).toList.flatMap fun K =>
          List.replicate (M / A s) K).length) = M := by
      intro s hs
      have hdvd : A s ∣ M := Finset.dvd_lcm (Finset.mem_range.mpr (List.mem_range.mp hs))
      rw [List.length_flatMap]
      have hmap_rep : ((BinaryAffine.affineFlatsOfDim d s).toList.map
          (fun K => (List.replicate (M / A s) K).length)) =
          List.replicate (A s) (M / A s) :=
        List.ext_getElem (by simp [A]) fun _ _ _ => by simp
      rw [hmap_rep, List.sum_replicate, smul_eq_mul]
      exact Nat.mul_div_cancel' hdvd
    have hmap_M : ((List.range d).map
        (fun s => ((BinaryAffine.affineFlatsOfDim d s).toList.flatMap fun K =>
          List.replicate (M / A s) K).length)) = List.replicate d M :=
      List.ext_getElem (by simp) fun s hs _ => by
        simp only [List.length_map, List.length_range] at hs
        simpa using hslice s (List.mem_range.mpr hs)
    rw [hmap_M, List.sum_replicate, smul_eq_mul]
  have hflats_all : ∀ K ∈ flatList, ∃ s, BinaryAffine.IsAffineFlatOfDim d s K := fun K hK => by
    obtain ⟨s, _, hKs⟩ := List.mem_flatMap.mp hK
    obtain ⟨K', hK'_mem, hrep⟩ := List.mem_flatMap.mp hKs
    rw [List.eq_of_mem_replicate hrep]
    exact ⟨s, BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_toList.mp hK'_mem)⟩
  have hsMax : F.sMax ≤ d - 1 := by
    have hflat_idx : ∀ (idx : ℕ) (hidx : idx < flatList.length),
        ∃ s < d, BinaryAffine.IsAffineFlatOfDim d s (flatList[idx]'hidx) := by
      intro idx hidx
      have hmem : flatList[idx]'hidx ∈ flatList := List.getElem_mem hidx
      obtain ⟨s, hs_mem, hKs⟩ := List.mem_flatMap.mp hmem
      obtain ⟨K', hK'_mem, hrep⟩ := List.mem_flatMap.mp hKs
      have hK_eq : flatList[idx]'hidx = K' := List.eq_of_mem_replicate hrep
      exact ⟨s, List.mem_range.mp hs_mem,
        hK_eq ▸ BinaryAffine.mem_affineFlatsOfDim.mp (Finset.mem_toList.mp hK'_mem)⟩
    refine F.sMax_le_iff.mpr fun i => ?_
    obtain ⟨s, hsd, hflat⟩ := hflat_idx i.val i.isLt
    have hdim : F.dim i = s :=
      RegionFamily.dim_ofFlatList hd flatList (by rw [hlen_eq]; exact Nat.mul_pos hd hM_pos)
        hflats_all hflat
    omega
  have hf_eq : ∀ T : Finset (Fin d → ZMod 2),
      F.singletonFreq T =
        (1 / (d : ℝ)) * ∑ s ∈ Finset.range d,
          (((BinaryAffine.affineFlatsOfDim d s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
            ((BinaryAffine.affineFlatsOfDim d s).card : ℝ) := by
    intro T
    dsimp only [F, multiscaleUniformFamily]
    rw [RegionFamily.singletonFreq_ofFlatList, hlen_eq]
    have hcnt_outer : (flatList.countP fun K => decide ((T ∩ K).card = 1)) =
        ∑ s ∈ Finset.range d,
          (((BinaryAffine.affineFlatsOfDim d s).filter fun K => (T ∩ K).card = 1).card *
            (M / A s)) := by
      dsimp only [flatList]
      rw [List.countP_flatMap, ← List.sum_toFinset _ List.nodup_range]
      have htoFin : (List.range d).toFinset = Finset.range d := by
        ext s; simp
      rw [htoFin]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [Function.comp_apply]
      rw [List.countP_flatMap]
      dsimp only [Function.comp_def]
      have hrep_cnt : ∀ K : Finset (Fin d → ZMod 2),
          (List.replicate (M / A s) K).countP (fun K' => decide ((T ∩ K').card = 1)) =
            if (T ∩ K).card = 1 then M / A s else 0 := by
        intro K
        rw [List.countP_replicate]
        by_cases h1 : (T ∩ K).card = 1 <;> simp [h1]
      simp_rw [hrep_cnt]
      rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,
        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hcnt_outer, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsd : s < d := Finset.mem_range.mp hs
    have hdvd : A s ∣ M := Finset.dvd_lcm hs
    have hAM_nat : A s * (M / A s) = M := Nat.mul_div_cancel' hdvd
    have hAs_pos : (0 : ℝ) < A s :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (BinaryAffine.affineFlatsOfDim_nonempty hsd.le))
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hAM_real : (A s : ℝ) * ((M / A s : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hAM_nat
    rw [Nat.cast_mul, Nat.cast_mul]
    change (((BinaryAffine.affineFlatsOfDim d s).filter fun K => (T ∩ K).card = 1).card : ℝ) *
        ((M / A s : ℕ) : ℝ) / ((d : ℝ) * (M : ℝ)) =
      1 / (d : ℝ) *
        ((((BinaryAffine.affineFlatsOfDim d s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
          (A s : ℝ))
    rw [← hAM_real]
    have hMA_pos : 0 < M / A s := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hAM_nat; omega
    field_simp [ne_of_gt hAs_pos, ne_of_gt hd_pos,
      ne_of_gt (Nat.cast_pos.mpr hMA_pos : (0 : ℝ) < (M / A s : ℕ))]
  have hf_eq' : ∀ T : Finset (Fin F.d → ZMod 2),
      F.singletonFreq T =
        (1 / (d : ℝ)) * ∑ s ∈ Finset.range d,
          (((BinaryAffine.affineFlatsOfDim d s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
            ((BinaryAffine.affineFlatsOfDim d s).card : ℝ) := hf_eq
  have hc_le : F.c ≤ 2 / (d : ℝ) := by
    rw [RegionFamily.c_le_iff]
    intro T
    rw [hf_eq' T]
    have hsum_le := (lem_scalesum d T).1.trans (lem_scalesum d T).2
    calc (1 / (d : ℝ)) * ∑ s ∈ Finset.range d, _
        ≤ (1 / (d : ℝ)) * 2 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 / (d : ℝ) := by ring
  exact ⟨rfl, hsMax, hf_eq, hc_le⟩

/-- **Theorem 3.13 (`thm:constants` — Every positive constant)**: Fix `0 < ε ≤ 1` and put
`d = ⌊2 / ε⌋₊ + 1`. If `I : PruningTransformation` isolates every nonempty affine input with at
most `2 ^ (d - 1)` satisfying assignments with probability at least `ε` at every sufficiently large
description length, then `NP encBits ⊆ PPolyOn encBits`. -/
theorem thm_constants {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (I : PruningTransformation)
    (hguar : HasBoundedAffineIsolationGuarantee I
      (fun _ => ((2 ^ (Nat.floor (2 / ε) + 1 - 1) : ℕ) : ℝ))
      (fun _ => ε)) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  set d := Nat.floor (2 / ε) + 1
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  set F := multiscaleUniformFamily d hd1
  obtain ⟨_, hsMax, _, hc_le⟩ := multiscaleUniformFamily_props hd1
  have h2_lt : 2 / ε < (d : ℝ) := by
    dsimp only [d]
    push_cast
    exact Nat.lt_floor_add_one (2 / ε)
  have h2d_lt_ε : 2 / (d : ℝ) < ε := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    rw [div_lt_iff₀ hd_pos]
    have := (div_lt_iff₀ hε0).mp h2_lt
    linarith
  set η₀ : ℝ := ε - 2 / (d : ℝ)
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; linarith
  have hη_inv : IsEventuallyInvPolyBoundedBelow (fun _ => η₀) := by
    refine ⟨1, Nat.ceil (1 / η₀), fun L hL => ?_⟩
    rw [pow_one, div_le_iff₀ (by positivity)]
    have h1 : 1 / η₀ ≤ (L : ℝ) + 1 := by
      have := (Nat.le_ceil (1 / η₀)).trans (Nat.cast_le.mpr hL)
      linarith
    have h2 : 1 ≤ η₀ * ((L : ℝ) + 1) := by
      rwa [div_le_iff₀ hη₀_pos, mul_comm] at h1
    linarith
  obtain ⟨ℓ_pad, hpad⟩ := eventually_descLength_taggedGadget_le_sq F
  obtain ⟨L₀, hG⟩ := hguar
  refine thm_regional_one_no (fun _ => F) (.const F.d) (.const F.m) (.const (2 ^ F.sMax))
    (fun ℓ => ℓ ^ 2) (by fun_prop) I (fun _ => ε) (fun _ => η₀) hη_inv
    ⟨max ℓ_pad (max L₀ 1), fun ℓ hℓ => ?_⟩
  have hℓ_p : ℓ_pad ≤ ℓ := (le_max_left _ _).trans hℓ
  have hL₀ : L₀ ≤ ℓ ^ 2 := by
    have := (le_max_left _ _).trans ((le_max_right _ _).trans hℓ)
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
    nlinarith
  obtain ⟨hℓ_sq, hpad_Q⟩ := hpad ℓ hℓ_p
  refine ⟨hℓ_sq, hpad_Q, hε0.le, hε1, ?_, by dsimp only [η₀]; linarith⟩
  intro Q hQ hone
  set H_pad := (taggedGadget F ℓ Q hQ).padTo (ℓ ^ 2)
  obtain ⟨_, hlen_pad, j, hdim_j⟩ :=
    hone.exists_region_isAffineCircuitOfDim_padTo hQ (hpad_Q Q hQ)
  have hwit_le : (H_pad.solSet.card : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by
    rw [hdim_j.solSet_card_eq]
    have hpow : (2 : ℕ) ^ F.dim j ≤ 2 ^ (d - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ((F.dim_le_sMax j).trans hsMax)
    exact_mod_cast hpow
  exact hG H_pad (hlen_pad ▸ hL₀) hdim_j.isAffineCircuit hwit_le

/-- **Corollary 3.14 (`cor:constants` — Constant-success equivalence)**: For every fixed
`0 < ε ≤ 1`, a randomized nonuniform polynomial-size pruning transformation with affine-input
guarantee `ε` exists if and only if `NP encBits ⊆ PPolyOn encBits`. -/
theorem cor_constants {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∃ I : PruningTransformation, HasAffineIsolationGuarantee I (fun _ => ε)) ↔
      Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  constructor
  · rintro ⟨I, L₀, hG⟩
    exact thm_constants hε0 hε1 I ⟨L₀, fun H hL hAff _ => hG H hL hAff⟩
  · intro hNP
    obtain ⟨I, _, hiso⟩ := exists_pruningTransformation_of_NP_subset_PPoly hNP
    refine ⟨I, 0, fun H _ hAff => ?_⟩
    obtain ⟨s, _, hdim⟩ := hAff.exists_dim
    have hne : H.solSet.Nonempty :=
      Finset.card_pos.mp (by rw [hdim.solSet_card_eq]; positivity)
    rw [hiso H hne]
    exact hε1

/-- **Theorem 1.1 (`thm:constantintro` — Constant-witness obstruction to every constant
guarantee)**: Combines `Theorem 3.13` and `Corollary 3.14`. -/
theorem thm_constantintro {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((∃ I : PruningTransformation,
        HasBoundedAffineIsolationGuarantee I
          (fun _ => ((2 ^ (Nat.floor (2 / ε) + 1 - 1) : ℕ) : ℝ))
          (fun _ => ε)) →
      Complexity.NP encBits ⊆ Boolean.PPolyOn encBits) ∧
    ((∃ I : PruningTransformation, HasAffineIsolationGuarantee I (fun _ => ε)) ↔
      Complexity.NP encBits ⊆ Boolean.PPolyOn encBits) :=
  ⟨fun ⟨I, hG⟩ => thm_constants hε0 hε1 I hG, cor_constants hε0 hε1⟩

/-! ### 2. Sampled Multiscale Families and the Inverse-Logarithmic Threshold (`Theorem 3.15`,
`Theorem 1.2`) -/

/-- Existence of a polynomial-size multiscale region family `ℱ` of tag dimension `d ≥ 1` with
`m = 2 ^ d * d ^ 2` regions, `sMax ≤ d - 1`, and `c(ℱ) ≤ 3 / d` (`Theorem 3.15` proof, Hoeffding +
union bound over `2 ^ (2 ^ d)` tag subsets). -/
theorem exists_sampled_multiscale_family {d : ℕ} (hd : 1 ≤ d) :
    ∃ F : RegionFamily,
      F.d = d ∧
      F.m = 2 ^ d * d ^ 2 ∧
      F.sMax ≤ d - 1 ∧
      F.c ≤ 3 / (d : ℝ) := by
  classical
  set F_unif := multiscaleUniformFamily d hd
  obtain ⟨_, hsMax_unif, _, hc_unif⟩ := multiscaleUniformFamily_props hd
  set N := 2 ^ d
  set m := N * d ^ 2
  have hm1 : 1 ≤ m := by
    dsimp only [m, N]
    have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    nlinarith
  let Ω := Fin F_unif.m
  have hΩ_ne : Nonempty Ω := ⟨⟨0, F_unif.one_le_m⟩⟩
  set γ : ℝ := 1 / (d : ℝ)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let badFor (T : Finset (Fin d → ZMod 2)) (ω : Fin m → Ω) : Prop :=
    (m : ℝ) * (3 / (d : ℝ)) <
      (((Finset.univ : Finset (Fin m)).filter fun r =>
        (T ∩ F_unif.regionFinset (ω r)).card = 1).card : ℝ)
  have hbad_card : ∀ T : Finset (Fin d → ZMod 2),
      (((Finset.univ : Finset (Fin m → Ω)).filter (badFor T)).card : ℝ) ≤
        (Fintype.card Ω : ℝ) ^ m * Real.exp (-2 * (N : ℝ)) := by
    intro T
    let T' : Finset (Fin F_unif.d → ZMod 2) := T
    let scoreT (u : Ω) : ℝ := if (T' ∩ F_unif.regionFinset u).card = 1 then 1 else 0
    have hmean : (∑ u : Ω, (Cslib.Probability.PMF.uniformOfFintype Ω u).toReal * scoreT u) =
        F_unif.singletonFreq T' := by
      rw [Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul, Finset.expect_eq_sum_div_card,
        F_unif.singletonFreq_eq_card_div]
      simp only [scoreT, Ω, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
      (ι := Fin m) (α := fun _ => Ω) (fun _ => Cslib.Probability.PMF.uniformOfFintype Ω)
      (fun _ => scoreT)
      (fun _ u _ => by dsimp only [scoreT]; split_ifs <;> norm_num) hγ_pos.le
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hhoeff
    have hcount := Cslib.Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le
      (ι := Fin m) (β := Ω)
      (fun ω => (m : ℝ) * F_unif.singletonFreq T' + (m : ℝ) * γ ≤ ∑ r : Fin m, scoreT (ω r))
      hhoeff
    simp only [Fintype.card_fin] at hcount
    have hexp_eq : -2 * (m : ℝ) * γ ^ 2 = -2 * (N : ℝ) := by
      dsimp only [m, γ]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hd_ne]
    rw [hexp_eq] at hcount
    refine (Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_)).trans hcount
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, badFor] at hω ⊢
    have hsum_eq : (∑ r : Fin m, scoreT (ω r)) =
        (((Finset.univ : Finset (Fin m)).filter fun r =>
          (T ∩ F_unif.regionFinset (ω r)).card = 1).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ => by
        dsimp only [scoreT]
        have heq_p : ((T' ∩ F_unif.regionFinset (ω r)).card = 1) =
            ((T ∩ F_unif.regionFinset (ω r)).card = 1) := rfl
        by_cases hc : (T ∩ F_unif.regionFinset (ω r)).card = 1
        · have hc' : (T' ∩ F_unif.regionFinset (ω r)).card = 1 := heq_p.symm.mp hc
          simp [hc, hc']
        · have hc' : ¬ (T' ∩ F_unif.regionFinset (ω r)).card = 1 := fun h => hc (heq_p.mp h)
          simp [hc, hc']
    rw [hsum_eq]
    have hfreq_le : F_unif.singletonFreq T' ≤ 2 / (d : ℝ) :=
      (F_unif.singletonFreq_le_c T').trans hc_unif
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (m : ℝ) * F_unif.singletonFreq T' + (m : ℝ) * γ
        ≤ (m : ℝ) * (2 / (d : ℝ)) + (m : ℝ) * (1 / (d : ℝ)) := by
          dsimp only [γ]
          exact add_le_add (mul_le_mul_of_nonneg_left hfreq_le hm_nonneg) le_rfl
      _ = (m : ℝ) * (3 / (d : ℝ)) := by ring
      _ ≤ _ := hω.le
  let anyBad := (Finset.univ : Finset (Finset (Fin d → ZMod 2))).biUnion fun T =>
    (Finset.univ : Finset (Fin m → Ω)).filter (badFor T)
  have hanyBad_lt : (anyBad.card : ℝ) < (Fintype.card (Fin m → Ω) : ℝ) := by
    have hbi : (anyBad.card : ℝ) ≤
        ∑ T : Finset (Fin d → ZMod 2),
          (((Finset.univ : Finset (Fin m → Ω)).filter (badFor T)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le : ∑ T : Finset (Fin d → ZMod 2),
        (((Finset.univ : Finset (Fin m → Ω)).filter (badFor T)).card : ℝ) ≤
        (2 : ℝ) ^ N * ((Fintype.card Ω : ℝ) ^ m * Real.exp (-2 * (N : ℝ))) := by
      calc ∑ T : Finset (Fin d → ZMod 2), _
          ≤ ∑ _T : Finset (Fin d → ZMod 2),
              ((Fintype.card Ω : ℝ) ^ m * Real.exp (-2 * (N : ℝ))) :=
            Finset.sum_le_sum fun T _ => hbad_card T
        _ = (2 : ℝ) ^ N * ((Fintype.card Ω : ℝ) ^ m * Real.exp (-2 * (N : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fun,
              ZMod.card 2, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h3_le_exp2 : (3 : ℝ) ≤ Real.exp 2 := by
      linarith [Real.add_one_le_exp (2 : ℝ)]
    have hprod_lt1 : 2 * Real.exp (-2) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]
      linarith
    have hN_pos : 1 ≤ N := Nat.one_le_pow d 2 (by decide)
    have hpow_lt1 : (2 * Real.exp (-2)) ^ N < 1 :=
      pow_lt_one₀ (by positivity) hprod_lt1 (by omega)
    have hexp_rewrite : (2 : ℝ) ^ N * Real.exp (-2 * (N : ℝ)) = (2 * Real.exp (-2)) ^ N := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    have hΩm_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ m := by positivity
    calc (anyBad.card : ℝ)
        ≤ (2 : ℝ) ^ N * ((Fintype.card Ω : ℝ) ^ m * Real.exp (-2 * (N : ℝ))) :=
          hbi.trans hsum_le
      _ = ((2 : ℝ) ^ N * Real.exp (-2 * (N : ℝ))) * (Fintype.card Ω : ℝ) ^ m := by ring
      _ = (2 * Real.exp (-2)) ^ N * (Fintype.card Ω : ℝ) ^ m := by rw [hexp_rewrite]
      _ < 1 * (Fintype.card Ω : ℝ) ^ m := mul_lt_mul_of_pos_right hpow_lt1 hΩm_pos
      _ = (Fintype.card (Fin m → Ω) : ℝ) := by simp
  have hlt_nat : anyBad.card < (Finset.univ : Finset (Fin m → Ω)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hanyBad_lt
  obtain ⟨ω₀, _, hnot_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  let F_samp := RegionFamily.ofSubspaces hd hm1
    (fun r => F_unif.subspace (ω₀ r)) (fun r => F_unif.nonempty_subspace (ω₀ r))
  refine ⟨F_samp, rfl, rfl, ?_, ?_⟩
  · refine F_samp.sMax_le_iff.mpr fun r => ?_
    change F_unif.dim (ω₀ r) ≤ d - 1
    exact (F_unif.dim_le_sMax (ω₀ r)).trans hsMax_unif
  · refine F_samp.c_le_iff.mpr fun (T : Finset (Fin d → ZMod 2)) => ?_
    have hnb : ¬ badFor T ω₀ := fun hb =>
      hnot_bad (Finset.mem_biUnion.mpr ⟨T, Finset.mem_univ T,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
    dsimp only [badFor] at hnb
    rw [not_lt] at hnb
    rw [F_samp.singletonFreq_eq_card_div T]
    change (((Finset.univ : Finset (Fin m)).filter fun r =>
        (T ∩ F_samp.regionFinset r).card = 1).card : ℝ) / (m : ℝ) ≤ 3 / (d : ℝ)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    rw [div_le_iff₀ hm_pos]
    have hfilt_eq : ((Finset.univ : Finset (Fin m)).filter fun r =>
        (T ∩ F_samp.regionFinset r).card = 1).card =
        ((Finset.univ : Finset (Fin m)).filter fun r =>
          (T ∩ F_unif.regionFinset (ω₀ r)).card = 1).card := by
      refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
      have hreg_eq : F_samp.regionFinset r = F_unif.regionFinset (ω₀ r) := by
        ext x
        exact (RegionFamily.mem_regionFinset_ofSubspaces hd hm1 _ _).trans
          F_unif.mem_regionFinset.symm
      exact Eq.to_iff (congrArg (fun S : Finset (Fin d → ZMod 2) => (T ∩ S).card = 1) hreg_eq)
    rw [hfilt_eq, mul_comm]
    exact hnb

private theorem pow_five_le_two_pow {m : ℕ} (hm : 23 ≤ m) : m ^ 5 ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 23 := ⟨m - 23, by omega⟩
  clear hm
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 1 + 23) ^ 5 ≤ 2 * (k + 23) ^ 5 := by
      have hexp : 2 * (k + 23 : ℤ) ^ 5 - (k + 24 : ℤ) ^ 5 =
          (k : ℤ) ^ 5 + 110 * (k : ℤ) ^ 4 + 4820 * (k : ℤ) ^ 3 + 105100 * (k : ℤ) ^ 2 +
            1139530 * (k : ℤ) + 4910062 := by ring
      have hpos : (0 : ℤ) ≤ 2 * (k + 23 : ℤ) ^ 5 - (k + 24 : ℤ) ^ 5 := by
        rw [hexp]; positivity
      have hleZ : ((k + 1 + 23 : ℕ) : ℤ) ^ 5 ≤ 2 * ((k + 23 : ℕ) : ℤ) ^ 5 := by
        push_cast; linarith
      exact_mod_cast hleZ
    calc (k + 1 + 23) ^ 5
        ≤ 2 * (k + 23) ^ 5 := hstep
      _ ≤ 2 * 2 ^ (k + 23) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 23) := by
          rw [← pow_succ', show k + 23 + 1 = k + 1 + 23 by omega]

/-- Noncomputable family `sampledMultiscaleSeq ℓ` for `Theorem 3.15`: uses a sampled multiscale
family of tag dimension `d = Nat.log 2 ℓ` for `ℓ ≥ 2` and `pointsAndLinesF2Sq` for `ℓ < 2`. -/
noncomputable def sampledMultiscaleSeq (ℓ : ℕ) : RegionFamily :=
  if h : 2 ≤ ℓ then
    Classical.choose (exists_sampled_multiscale_family
      (d := Nat.log 2 ℓ) (Nat.le_log_of_pow_le (by decide) h))
  else pointsAndLinesF2Sq

private theorem exists_log_threshold (k : ℕ) (hk : 20 ≤ k) :
    ∃ ℓ_thr : ℕ, 2 ^ 20 ≤ ℓ_thr ∧ ∀ ℓ ≥ ℓ_thr, k ≤ Nat.log 2 ℓ :=
  ⟨2 ^ k, Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk,
    fun _ hℓ => Nat.le_log_of_pow_le (by decide : 1 < 2) hℓ⟩

/-- For `ℓ ≥ 2` with `73728 ≤ Nat.log 2 ℓ`, every `sampledMultiscaleSeq ℓ` tagged gadget on `m`
descriptions of length `ℓ` has unpadded description length at most `ℓ ^ 3`. -/
private theorem descLength_taggedGadget_sampledMultiscaleSeq_le_cube {ℓ : ℕ}
    (hℓ2 : 2 ≤ ℓ) (hd_big : 73728 ≤ Nat.log 2 ℓ)
    (Q : Finset CircuitDesc) (hQ : Q.card = (sampledMultiscaleSeq ℓ).m)
    (hsub : Q ⊆ circuitDescsOfLength ℓ) :
    (taggedGadget (sampledMultiscaleSeq ℓ) ℓ Q hQ).descLength ≤ ℓ ^ 3 := by
  set F_ℓ := sampledMultiscaleSeq ℓ
  set d := Nat.log 2 ℓ
  have hF_def : F_ℓ = Classical.choose (exists_sampled_multiscale_family
      (d := d) (Nat.le_log_of_pow_le (by decide) hℓ2)) :=
    dite_eq_left_of_eq_true (eq_true hℓ2)
  obtain ⟨hFd, hFm, -, -⟩ := Classical.choose_spec (exists_sampled_multiscale_family
    (d := d) (Nat.le_log_of_pow_le (by decide) hℓ2))
  rw [← hF_def] at hFd hFm
  have hdesc := descLength_taggedGadget_le F_ℓ ℓ Q hQ hsub
  set M := F_ℓ.d + F_ℓ.totalBlocks * (ℓ + F_ℓ.d) + 1
  have hd_le_ℓ : d ≤ ℓ := (Nat.log_lt_self 2 (by omega)).le
  have hN_le_ℓ : 2 ^ d ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
  have hR_le : F_ℓ.totalBlocks ≤ ℓ * d ^ 3 := by
    calc F_ℓ.totalBlocks ≤ F_ℓ.m * F_ℓ.d := F_ℓ.totalBlocks_le_mul
      _ = 2 ^ d * d ^ 3 := by rw [hFm, hFd]; ring
      _ ≤ ℓ * d ^ 3 := Nat.mul_le_mul_right _ hN_le_ℓ
  have hM_le : M ≤ 3 * ℓ ^ 2 * d ^ 3 := by
    dsimp only [M]
    rw [hFd]
    have hblock : F_ℓ.totalBlocks * (ℓ + d) ≤ 2 * (ℓ ^ 2 * d ^ 3) := by
      calc F_ℓ.totalBlocks * (ℓ + d)
          ≤ (ℓ * d ^ 3) * (2 * ℓ) := Nat.mul_le_mul hR_le (by omega)
        _ = 2 * (ℓ ^ 2 * d ^ 3) := by ring
    have hrem : d + 1 ≤ ℓ ^ 2 * d ^ 3 := by
      calc d + 1 ≤ d * d ^ 2 := by
            have : 2 ≤ d ^ 2 := by nlinarith
            nlinarith
        _ = 1 * d ^ 3 := by ring
        _ ≤ ℓ ^ 2 * d ^ 3 := Nat.mul_le_mul_right _ (Nat.one_le_pow 2 ℓ (by omega))
    linarith
  have hℓ_lt_pow : ℓ < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) ℓ
  have h32M_lt : 32 * M < 2 ^ (5 * d + 12) := by
    have hd_le_pow : d ^ 3 ≤ ℓ ^ 3 := Nat.pow_le_pow_left hd_le_ℓ 3
    calc 32 * M ≤ 32 * (3 * ℓ ^ 2 * d ^ 3) := Nat.mul_le_mul_left 32 hM_le
      _ ≤ 32 * (3 * ℓ ^ 2 * ℓ ^ 3) :=
          Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left _ hd_le_pow)
      _ = 96 * ℓ ^ 5 := by ring
      _ < 128 * ℓ ^ 5 :=
          Nat.mul_lt_mul_of_pos_right (by decide : 96 < 128) (Nat.pow_pos (by omega : 0 < ℓ))
      _ < 2 ^ 7 * (2 ^ (d + 1)) ^ 5 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hℓ_lt_pow (by decide)) (by decide)
      _ = 2 ^ (5 * d + 12) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
  have hlog_lt : Nat.log 2 (32 * M) < 5 * d + 12 :=
    Nat.log_lt_of_lt_pow (by dsimp only [M]; omega) h32M_lt
  have hlog_le : Nat.log 2 (32 * M) + 1 ≤ 6 * d := by omega
  have h73728 : 73728 * d ^ 4 ≤ ℓ := by
    calc 73728 * d ^ 4 ≤ d * d ^ 4 := Nat.mul_le_mul_right _ hd_big
      _ = d ^ 5 := by ring
      _ ≤ ℓ := (pow_five_le_two_pow (by omega : 23 ≤ d)).trans hN_le_ℓ
  refine hdesc.trans ?_
  calc 4096 * M * (Nat.log 2 (32 * M) + 1)
      ≤ 4096 * (3 * ℓ ^ 2 * d ^ 3) * (6 * d) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4096 hM_le) hlog_le
    _ = (73728 * d ^ 4) * ℓ ^ 2 := by ring
    _ ≤ ℓ * ℓ ^ 2 := Nat.mul_le_mul_right _ h73728
    _ = ℓ ^ 3 := by ring

/-- Core proof engine for `Theorem 3.15` (`thm:logarithmic`), `Theorem 1.2` (`thm:logintro`), and
the witness-length corollary: if eventually for `ℓ ≥ ℓ_init`, `I.isolationProb` is at least
`10 / Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ)` on every one-NO `ℓ ^ 3`-padded gadget of
`sampledMultiscaleSeq ℓ`, then `NP encBits ⊆ PPolyOn encBits`. -/
private theorem collapse_of_sampledMultiscaleSeq_one_no
    (I : PruningTransformation)
    (hprob : ∃ ℓ_init : ℕ, ∀ ℓ ≥ ℓ_init,
      ∀ (Q : Finset CircuitDesc) (hQ : Q.card = (sampledMultiscaleSeq ℓ).m),
        IsOneNoPool (sampledMultiscaleSeq ℓ) ℓ Q →
        10 / Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ) ≤
          I.isolationProb ((taggedGadget (sampledMultiscaleSeq ℓ) ℓ Q hQ).padTo (ℓ ^ 3))) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  set F := sampledMultiscaleSeq
  have hd_poly : PolynomiallyBounded fun ℓ => (F ℓ).d := by
    refine PolynomiallyBounded.mono_of_le (g := fun ℓ => ℓ + 2) (by fun_prop) fun ℓ => ?_
    dsimp only [F, sampledMultiscaleSeq]
    split_ifs with h2
    · have hspec := Classical.choose_spec (exists_sampled_multiscale_family
        (d := Nat.log 2 ℓ) (Nat.le_log_of_pow_le (by decide) h2))
      rw [hspec.1]
      have := Nat.log_lt_self 2 (by omega : ℓ ≠ 0)
      omega
    · change 2 ≤ ℓ + 2
      omega
  have hm_poly : PolynomiallyBounded fun ℓ => (F ℓ).m := by
    refine PolynomiallyBounded.mono_of_le (g := fun ℓ => ℓ ^ 3 + 10) (by fun_prop) fun ℓ => ?_
    dsimp only [F, sampledMultiscaleSeq]
    split_ifs with h2
    · have hspec := Classical.choose_spec (exists_sampled_multiscale_family
        (d := Nat.log 2 ℓ) (Nat.le_log_of_pow_le (by decide) h2))
      rw [hspec.2.1]
      have hpow : 2 ^ Nat.log 2 ℓ ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
      have hlog : Nat.log 2 ℓ ≤ ℓ := (Nat.log_lt_self 2 (by omega)).le
      have hprod : 2 ^ Nat.log 2 ℓ * (Nat.log 2 ℓ) ^ 2 ≤ ℓ * ℓ ^ 2 :=
        Nat.mul_le_mul hpow (Nat.pow_le_pow_left hlog 2)
      nlinarith
    · rw [prop_pointsandlines_params.1]
      omega
  have hsMax_poly : PolynomiallyBounded fun ℓ => 2 ^ (F ℓ).sMax := by
    refine PolynomiallyBounded.mono_of_le (g := fun ℓ => ℓ + 4) (by fun_prop) fun ℓ => ?_
    dsimp only [F, sampledMultiscaleSeq]
    split_ifs with h2
    · set G := Classical.choose (exists_sampled_multiscale_family
        (d := Nat.log 2 ℓ) (Nat.le_log_of_pow_le (by decide) h2))
      have hspec := Classical.choose_spec (exists_sampled_multiscale_family
        (d := Nat.log 2 ℓ) (Nat.le_log_of_pow_le (by decide) h2))
      calc 2 ^ G.sMax
          ≤ 2 ^ (Nat.log 2 ℓ - 1) :=
            Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hspec.2.2.1
        _ ≤ 2 ^ Nat.log 2 ℓ :=
            Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.sub_le _ _)
        _ ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
        _ ≤ ℓ + 4 := by omega
    · have hs_le : pointsAndLinesF2Sq.sMax ≤ 2 := pointsAndLinesF2Sq.sMax_le_d
      have : 2 ^ pointsAndLinesF2Sq.sMax ≤ 4 :=
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs_le).trans_eq (by decide)
      omega
  let η (ℓ : ℕ) : ℝ := 1 / (2 * Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ))
  have hη_inv : IsEventuallyInvPolyBoundedBelow η := by
    refine ⟨4, 2, fun ℓ hℓ => ?_⟩
    dsimp only [η]
    have hℓ_pos : (1 : ℝ) < ((ℓ ^ 3 : ℕ) : ℝ) := by
      have : 8 ≤ ℓ ^ 3 := Nat.pow_le_pow_left hℓ 3
      exact_mod_cast (by omega : 1 < ℓ ^ 3)
    have hlog_pos : 0 < Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ) :=
      Real.logb_pos (by norm_num) hℓ_pos
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hlt_pow : ((ℓ ^ 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ ^ 3) := by
      have hnat : ℓ ^ 3 ≤ 2 ^ (ℓ ^ 3) := (Nat.lt_two_pow_self (n := ℓ ^ 3)).le
      exact_mod_cast hnat
    have hlog_le : Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ) ≤ (ℓ ^ 3 : ℕ) := by
      calc Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (ℓ ^ 3)) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hlt_pow
        _ = (ℓ ^ 3 : ℕ) := by
            rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    have hpoly4 : 2 * ((ℓ ^ 3 : ℕ) : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 4 := by
      push_cast
      have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have hsub : 0 ≤ (ℓ : ℝ) - 2 := by linarith
      have hid4 : ((ℓ : ℝ) + 1) ^ 4 - 2 * (ℓ : ℝ) ^ 3 =
          ((ℓ : ℝ) - 2) * (ℓ : ℝ) ^ 3 + 4 * (ℓ : ℝ) ^ 3 + 6 * (ℓ : ℝ) ^ 2 +
            4 * (ℓ : ℝ) + 1 := by ring
      have hpos4 : 0 ≤ ((ℓ : ℝ) + 1) ^ 4 - 2 * (ℓ : ℝ) ^ 3 := by
        rw [hid4]; positivity
      linarith
    linarith
  obtain ⟨ℓ_init, hprob_ev⟩ := hprob
  obtain ⟨ℓ_thr, hthr20, hthr_log⟩ := exists_log_threshold 73728 (by decide)
  refine thm_regional_one_no F hd_poly hm_poly hsMax_poly (fun ℓ => ℓ ^ 3) (by fun_prop) I
    (fun ℓ => 10 / Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ)) η hη_inv
    ⟨max ℓ_init ℓ_thr, fun ℓ hℓ => ?_⟩
  have hℓ_in : ℓ_init ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ_thr : ℓ_thr ≤ ℓ := (le_max_right _ _).trans hℓ
  have hd_big : 73728 ≤ Nat.log 2 ℓ := hthr_log ℓ hℓ_thr
  set d := Nat.log 2 ℓ
  have hℓ20 : 2 ^ 20 ≤ ℓ := hthr20.trans hℓ_thr
  have hℓ2 : 2 ≤ ℓ := le_trans (by decide : 2 ≤ 2 ^ 20) hℓ20
  have hpad_cube : ∀ (Q : Finset CircuitDesc) (hQ : Q.card = (F ℓ).m),
      Q ⊆ circuitDescsOfLength ℓ → (taggedGadget (F ℓ) ℓ Q hQ).descLength ≤ ℓ ^ 3 :=
    descLength_taggedGadget_sampledMultiscaleSeq_le_cube hℓ2 hd_big
  have hF_def : F ℓ = Classical.choose (exists_sampled_multiscale_family
      (d := d) (Nat.le_log_of_pow_le (by decide) hℓ2)) :=
    dite_eq_left_of_eq_true (eq_true hℓ2)
  obtain ⟨-, -, -, hFc⟩ := Classical.choose_spec (exists_sampled_multiscale_family
    (d := d) (Nat.le_log_of_pow_le (by decide) hℓ2))
  rw [← hF_def] at hFc
  have hℓ_le_cube : ℓ ≤ ℓ ^ 3 := by
    calc ℓ = ℓ * 1 := by ring
      _ ≤ ℓ * ℓ ^ 2 := Nat.mul_le_mul_left ℓ (Nat.one_le_pow 2 ℓ (by omega))
      _ = ℓ ^ 3 := by ring
  set x := Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ)
  have hx_ge60 : 60 ≤ x := by
    have h2_60 : (2 : ℝ) ^ (60 : ℕ) ≤ ((ℓ ^ 3 : ℕ) : ℝ) := by
      have hnat : (2 ^ 20) ^ 3 ≤ ℓ ^ 3 := Nat.pow_le_pow_left hℓ20 3
      rw [← pow_mul] at hnat
      exact_mod_cast hnat
    calc (60 : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ (60 : ℕ)) := by
          rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
          norm_num
      _ ≤ x := Real.logb_le_logb_of_le (by norm_num) (by positivity) h2_60
  have hx_le_3d : x ≤ 3 * (d : ℝ) + 3 := by
    have hlt_real : ((ℓ ^ 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * (d + 1)) := by
      have hlt_nat : ℓ ^ 3 ≤ (2 ^ (d + 1)) ^ 3 :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) ℓ).le 3
      rw [← pow_mul, mul_comm] at hlt_nat
      exact_mod_cast hlt_nat
    calc x ≤ Real.logb 2 ((2 : ℝ) ^ (3 * (d + 1))) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hlt_real
      _ = ((3 * (d + 1) : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
      _ = 3 * (d : ℝ) + 3 := by push_cast; ring
  have hc_x : 3 / (d : ℝ) ≤ 9 / (x - 3) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hx3_pos : 0 < x - 3 := by linarith
    rw [div_le_div_iff₀ hd_pos hx3_pos]
    linarith
  have hmargin_x : 9 / (x - 3) + 1 / (2 * x) ≤ 10 / x := by
    have hx_pos : 0 < x := by linarith
    have hx3_pos : 0 < x - 3 := by linarith
    have h2x_pos : 0 < 2 * x := by linarith
    rw [div_add_div _ _ (ne_of_gt hx3_pos) (ne_of_gt h2x_pos),
      div_le_div_iff₀ (mul_pos hx3_pos h2x_pos) hx_pos]
    nlinarith
  refine ⟨hℓ_le_cube, hpad_cube, by positivity, ?_, hprob_ev ℓ hℓ_in, ?_⟩
  · rw [div_le_one (by linarith)]
    linarith
  · dsimp only [η]
    linarith [hFc.trans hc_x]

/-- **Theorem 3.15 (`thm:logarithmic` — Logarithmic threshold)**: If `I : PruningTransformation`
isolates every nonempty affine input with at most `L ^ (1 / 3)` satisfying assignments with
probability at least `10 / log₂ L` at every sufficiently large description length `L`, then
`NP encBits ⊆ PPolyOn encBits`. -/
theorem thm_logarithmic
    (I : PruningTransformation)
    (hguar : HasBoundedAffineIsolationGuarantee I
      (fun L => (L : ℝ) ^ ((1 : ℝ) / 3))
      (fun L => 10 / Real.logb 2 (L : ℝ))) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  obtain ⟨L₀, hG⟩ := hguar
  obtain ⟨ℓ_thr, hthr20, hthr_log⟩ := exists_log_threshold 73728 (by decide)
  refine collapse_of_sampledMultiscaleSeq_one_no I ⟨max L₀ ℓ_thr, fun ℓ hℓ Q hQ hone => ?_⟩
  have h1 : L₀ ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓ_thr : ℓ_thr ≤ ℓ := (le_max_right _ _).trans hℓ
  have hℓ2 : 2 ≤ ℓ := le_trans (by decide : 2 ≤ 2 ^ 20) (hthr20.trans hℓ_thr)
  have hd_big : 73728 ≤ Nat.log 2 ℓ := hthr_log ℓ hℓ_thr
  set F_ℓ := sampledMultiscaleSeq ℓ
  set H_pad := (taggedGadget F_ℓ ℓ Q hQ).padTo (ℓ ^ 3)
  obtain ⟨_, hlen_pad, j, hdim_j⟩ := hone.exists_region_isAffineCircuitOfDim_padTo hQ
    (descLength_taggedGadget_sampledMultiscaleSeq_le_cube hℓ2 hd_big Q hQ)
  have hL₀ : L₀ ≤ ℓ ^ 3 := by
    calc L₀ ≤ ℓ * 1 := by omega
      _ ≤ ℓ * ℓ ^ 2 := Nat.mul_le_mul_left ℓ (Nat.one_le_pow 2 ℓ (by omega))
      _ = ℓ ^ 3 := by ring
  have hF_def : F_ℓ = Classical.choose (exists_sampled_multiscale_family
      (d := Nat.log 2 ℓ) (Nat.le_log_of_pow_le (by decide) hℓ2)) :=
    dite_eq_left_of_eq_true (eq_true hℓ2)
  obtain ⟨-, -, hFsMax, -⟩ := Classical.choose_spec (exists_sampled_multiscale_family
    (d := Nat.log 2 ℓ) (Nat.le_log_of_pow_le (by decide) hℓ2))
  rw [← hF_def] at hFsMax
  have hwit_le : (H_pad.solSet.card : ℝ) ≤ ((ℓ ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [hdim_j.solSet_card_eq]
    have hnat_le : 2 ^ F_ℓ.dim j ≤ ℓ := by
      calc 2 ^ F_ℓ.dim j
          ≤ 2 ^ (Nat.log 2 ℓ - 1) :=
            Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ((F_ℓ.dim_le_sMax j).trans hFsMax)
        _ ≤ 2 ^ Nat.log 2 ℓ := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.sub_le _ _)
        _ ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
    have hrpow_eq : (((ℓ ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) = (ℓ : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (ℓ : ℝ) 3,
        ← Real.rpow_mul (Nat.cast_nonneg ℓ)]
      norm_num
    rw [hrpow_eq]
    exact_mod_cast hnat_le
  have hres := hG H_pad (hlen_pad ▸ hL₀) hdim_j.isAffineCircuit (hlen_pad ▸ hwit_le)
  dsimp only at hres
  rwa [hlen_pad] at hres

/-- **Theorem 1.2 (`thm:logintro` — An inverse-logarithmic collapse threshold)**: Exact alias of
`Theorem 3.15` (`thm_logarithmic`). -/
theorem thm_logintro
    (I : PruningTransformation)
    (hguar : HasBoundedAffineIsolationGuarantee I
      (fun L => (L : ℝ) ^ ((1 : ℝ) / 3))
      (fun L => 10 / Real.logb 2 (L : ℝ))) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits :=
  thm_logarithmic I hguar

/-- **Witness-Length Corollary (`§1.1`, `§3.5`, `p_wit(n) ≥ 10 / log₂ n`)**: Because compiled
tagged gadgets have witness arity `ℓ ≤ n(H) ≤ L(ℓ) = ℓ ^ 3`, a witness-length affine isolation
guarantee `p_wit(n) ≥ 10 / log₂ n` implies `NP encBits ⊆ PPolyOn encBits`. -/
theorem cor_logarithmic_witness_length
    (I : PruningTransformation) (pWit : ℕ → ℝ)
    (hguar : HasWitnessLengthAffineIsolationGuarantee I pWit)
    (hpWit : ∃ n₁ : ℕ, ∀ n ≥ n₁, 10 / Real.logb 2 (n : ℝ) ≤ pWit n) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  obtain ⟨n₀, L₀, hG⟩ := hguar
  obtain ⟨n₁, hp⟩ := hpWit
  obtain ⟨ℓ_thr, hthr20, hthr_log⟩ := exists_log_threshold 73728 (by decide)
  refine collapse_of_sampledMultiscaleSeq_one_no I
    ⟨max (max n₀ n₁) (max L₀ ℓ_thr), fun ℓ hℓ Q hQ hone => ?_⟩
  have hℓ_n₀ : n₀ ≤ ℓ := (le_max_left _ _).trans ((le_max_left _ _).trans hℓ)
  have hℓ_n₁ : n₁ ≤ ℓ := (le_max_right _ _).trans ((le_max_left _ _).trans hℓ)
  have hℓ_L₀ : L₀ ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hℓ)
  have hℓ_thr : ℓ_thr ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
  have hd_big : 73728 ≤ Nat.log 2 ℓ := hthr_log ℓ hℓ_thr
  have hℓ2 : 2 ≤ ℓ := le_trans (by decide : 2 ≤ 2 ^ 20) (hthr20.trans hℓ_thr)
  set F_ℓ := sampledMultiscaleSeq ℓ
  set H_pad := (taggedGadget F_ℓ ℓ Q hQ).padTo (ℓ ^ 3)
  obtain ⟨_, hlen_pad, _, hdim_j⟩ := hone.exists_region_isAffineCircuitOfDim_padTo hQ
    (descLength_taggedGadget_sampledMultiscaleSeq_le_cube hℓ2 hd_big Q hQ)
  have hL₀_cube : L₀ ≤ ℓ ^ 3 := by
    calc L₀ ≤ ℓ * 1 := by omega
      _ ≤ ℓ * ℓ ^ 2 := Nat.mul_le_mul_left ℓ (Nat.one_le_pow 2 ℓ (by omega))
      _ = ℓ ^ 3 := by ring
  have hF_def : F_ℓ = Classical.choose (exists_sampled_multiscale_family
      (d := Nat.log 2 ℓ) (Nat.le_log_of_pow_le (by decide) hℓ2)) :=
    dite_eq_left_of_eq_true (eq_true hℓ2)
  obtain ⟨hFd, -, hFsMax, -⟩ := Classical.choose_spec (exists_sampled_multiscale_family
    (d := Nat.log 2 ℓ) (Nat.le_log_of_pow_le (by decide) hℓ2))
  rw [← hF_def] at hFd hFsMax
  have hR_pos : 1 ≤ F_ℓ.totalBlocks := by
    rw [F_ℓ.totalBlocks_eq_sum]
    have hi0 : Fin F_ℓ.m := ⟨0, F_ℓ.one_le_m⟩
    have hcod_pos : 1 ≤ F_ℓ.codim hi0 := by
      rw [F_ℓ.codim_eq_sub]
      have hdim_le := (F_ℓ.dim_le_sMax hi0).trans hFsMax
      omega
    exact hcod_pos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ hi0))
  have har_ge_ℓ : ℓ ≤ H_pad.arity := by
    change ℓ ≤ F_ℓ.d + F_ℓ.totalBlocks * ℓ
    nlinarith
  have har_le_L : H_pad.arity ≤ ℓ ^ 3 := hlen_pad ▸ H_pad.arity_le_descLength
  have hlog_mono : Real.logb 2 (H_pad.arity : ℝ) ≤ Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < H_pad.arity))
      (by exact_mod_cast har_le_L)
  have hlog_pos : 0 < Real.logb 2 (H_pad.arity : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < H_pad.arity))
  calc 10 / Real.logb 2 ((ℓ ^ 3 : ℕ) : ℝ)
      ≤ 10 / Real.logb 2 (H_pad.arity : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_mono
    _ ≤ pWit H_pad.arity := hp H_pad.arity (hℓ_n₁.trans har_ge_ℓ)
    _ ≤ I.isolationProb H_pad :=
        hG H_pad (hℓ_n₀.trans har_ge_ℓ)
          (hlen_pad ▸ hL₀_cube) hdim_j.isAffineCircuit

end Papers.arxiv_2609_29302
