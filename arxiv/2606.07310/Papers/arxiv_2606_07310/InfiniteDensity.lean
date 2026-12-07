module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Hernández, Luke Hetzel, "On growth
   rates of infinite and finite sumsets", arXiv:2606.07310v1, https://arxiv.org/abs/2606.07310.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07310.Defs

import Papers.arxiv_2606_07310.ForbiddingPatterns
import Papers.arxiv_2606_07310.InfiniteColoring

/-!
# Infinite Sumset Growth Rate Failure for Density-One Sets

For any function `H : ℕ → ℕ` that is nondecreasing on `{1, 2, ...}` and tends to infinity, there
exists a set `A ⊆ Set.Ici 1` of lower asymptotic density `1` such that for all infinite sets
`B, C ⊆ Set.Ici 1` with `B + C ⊆ A`,
`min (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N` holds for infinitely many
`N`. Together with the two-coloring counterexample from `InfiniteColoring`, this establishes both
parts of the non-existence of infinite sumset growth rates and refutes `InfiniteDensityQuestion δ`
for every `δ ≤ 1`.

The density-one counterexample on `ℕ` (`no_growth_rate_density_nat0`) is built via
`concatBlocks` as a sequence of stages `ℓ = 0, 1, 2, ...`. Stage `ℓ` starts with an all-ones
padding block of length `thresholdIndex H K_ℓ` (ensuring `K_ℓ < H L_pad` for the padded prefix
length `L_pad`) and then appends, for every `P ⊆ [0, L_pad)` of cardinality `H L_pad`, a
modular-shift-avoiding sub-block of finite Schnirelmann density at least `1 - 1 / (ℓ + 2)` and
length at least `thresholdIndex H k + k + 1` (where `k` is the current cumulative offset), obtained
from `forbiddingFinitePatterns`. Shifting and translating the zero-based construction yields the
corresponding set inside `Set.Ici 1`.

## Main declarations

* `Papers.arxiv_2606_07310.no_growth_rate_density_nat0`: density-one set on `ℕ` (zero-based
  prefixes) without infinite sumsets obeying growth rate `H`.
* `Papers.arxiv_2606_07310.no_growth_rate_density`: density-one subset of `Set.Ici 1` without
  infinite sumsets obeying growth rate `H`.
* `Papers.arxiv_2606_07310.no_growth_rate_infinite_sumsets`: combined two-coloring and density-one
  counterexamples for any nondecreasing unbounded growth rate `H`.
* `Papers.arxiv_2606_07310.not_infiniteDensityQuestion`: negative answer to
  `InfiniteDensityQuestion δ` for every `δ ≤ 1`.

## Source correspondence

Corresponds to `main.tex`:
Question 1.1 (`main.tex:250-256`), Theorem A (`main.tex:258-271`),
and Theorem 3.4 (`main.tex:390-395`, both the `ℕ₀` and `ℕ` formulations).
-/

public section

namespace Papers.arxiv_2606_07310

open Filter Set
open scoped Pointwise Topology

/-! ### Part 1: Stagewise block construction and pattern-forbidding invariants -/

section DensityBlockConstruction

private lemma le_finiteSchnirelmannDensity_Iio {N : ℕ} (hN : 0 < N) {α : ℝ} (hα : α ≤ 1) :
    α ≤ finiteSchnirelmannDensity N (Set.Iio N) := by
  rw [le_finiteSchnirelmannDensity_iff hN]
  intro k hk1 hkN
  have hcard : Dynamics.prefixCard (Set.Iio N) k = k := by
    rw [Dynamics.prefixCard_def, Set.inter_eq_self_of_subset_right (Set.Iio_subset_Iio hkN),
      ← Set.univ_inter (Set.Iio k), ← Dynamics.prefixCard_def, Dynamics.prefixCard_univ]
  rw [hcard, div_self (Nat.cast_pos.mpr hk1).ne']
  exact hα

private noncomputable def forbidThreshold {ε : ℝ} (hε : 0 < ε) : ℕ :=
  Classical.choose (forbiddingFinitePatterns hε)

private noncomputable def forbidBlock {ε : ℝ} (hε : 0 < ε) (P : Finset ℕ) (N₀ : ℕ) :
    ℕ × Set ℕ :=
  if hP : forbidThreshold hε ≤ P.card then
    let ex := (Classical.choose_spec (forbiddingFinitePatterns hε)).2 P hP (max N₀ 1)
    let N := Classical.choose ex
    let exA := Classical.choose_spec ex
    (N, Classical.choose exA.2)
  else
    (1, Set.Iio 1)

private lemma forbidBlock_fst_pos {ε : ℝ} (hε : 0 < ε) (P : Finset ℕ) (N₀ : ℕ) :
    0 < (forbidBlock hε P N₀).1 := by
  rw [forbidBlock]
  split_ifs with hP
  · have hge := (Classical.choose_spec
      ((Classical.choose_spec (forbiddingFinitePatterns hε)).2 P hP (max N₀ 1))).1
    have hge1 : 1 ≤ Classical.choose
        ((Classical.choose_spec (forbiddingFinitePatterns hε)).2 P hP (max N₀ 1)) :=
      (le_max_right N₀ 1).trans hge
    exact hge1
  · exact zero_lt_one

private lemma forbidBlock_subset {ε : ℝ} (hε : 0 < ε) (P : Finset ℕ) (N₀ : ℕ) :
    (forbidBlock hε P N₀).2 ⊆ Set.Iio (forbidBlock hε P N₀).1 := by
  rw [forbidBlock]
  split_ifs with hP
  · exact (Classical.choose_spec (Classical.choose_spec
      ((Classical.choose_spec (forbiddingFinitePatterns hε)).2 P hP (max N₀ 1))).2).1
  · exact Set.Subset.rfl

private lemma le_finiteSchnirelmannDensity_forbidBlock {ε : ℝ} (hε : 0 < ε) (P : Finset ℕ)
    (N₀ : ℕ) :
    1 - ε ≤ finiteSchnirelmannDensity (forbidBlock hε P N₀).1 (forbidBlock hε P N₀).2 := by
  rw [forbidBlock]
  split_ifs with hP
  · exact (Classical.choose_spec (Classical.choose_spec
      ((Classical.choose_spec (forbiddingFinitePatterns hε)).2 P hP (max N₀ 1))).2).2.1
  · exact le_finiteSchnirelmannDensity_Iio zero_lt_one (by linarith)

private lemma forbidBlock_spec_of_le {ε : ℝ} (hε : 0 < ε) {P : Finset ℕ}
    (hP : forbidThreshold hε ≤ P.card) (N₀ : ℕ) :
    N₀ ≤ (forbidBlock hε P N₀).1 ∧
      ¬ HasModShift (forbidBlock hε P N₀).1 (P : Set ℕ) (forbidBlock hε P N₀).2 := by
  simp only [forbidBlock, hP, ↓reduceDIte]
  have h1 := (Classical.choose_spec
    ((Classical.choose_spec (forbiddingFinitePatterns hε)).2 P hP (max N₀ 1))).1
  have h2 := (Classical.choose_spec (Classical.choose_spec
    ((Classical.choose_spec (forbiddingFinitePatterns hε)).2 P hP (max N₀ 1))).2).2.2
  exact ⟨(le_max_left N₀ 1).trans h1, h2⟩

private noncomputable def appendForbidList {ε : ℝ} (hε : 0 < ε) (H : ℕ → ℕ) (baseOff : ℕ) :
    List (Finset ℕ) → ℕ × Set ℕ → ℕ × Set ℕ
  | [], acc => acc
  | P :: ps, acc =>
    let k := baseOff + acc.1
    let blk := forbidBlock hε P (thresholdIndex H k + k + 1)
    appendForbidList hε H baseOff ps (acc.1 + blk.1, concatSet acc.1 acc.2 blk.2)

private lemma appendForbidList_fst_ge {ε : ℝ} (hε : 0 < ε) (H : ℕ → ℕ) (baseOff : ℕ)
    (ps : List (Finset ℕ)) (acc : ℕ × Set ℕ) :
    acc.1 ≤ (appendForbidList hε H baseOff ps acc).1 := by
  induction ps generalizing acc with
  | nil => exact le_rfl
  | cons P ps ih =>
    rw [appendForbidList]
    exact (Nat.le_add_right acc.1 _).trans (ih (_, _))

private lemma le_finiteSchnirelmannDensity_appendForbidList {ε : ℝ} (hε : 0 < ε) (H : ℕ → ℕ)
    (baseOff : ℕ) (ps : List (Finset ℕ)) (acc : ℕ × Set ℕ)
    (hacc : 1 - ε ≤ finiteSchnirelmannDensity acc.1 acc.2) :
    1 - ε ≤ finiteSchnirelmannDensity (appendForbidList hε H baseOff ps acc).1
      (appendForbidList hε H baseOff ps acc).2 := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons P ps ih =>
    exact ih _ (le_finiteSchnirelmannDensity_concatSet hacc
      (le_finiteSchnirelmannDensity_forbidBlock hε P _))

private lemma mem_appendForbidList_of_lt {ε : ℝ} (hε : 0 < ε) (H : ℕ → ℕ) (baseOff : ℕ)
    (ps : List (Finset ℕ)) (acc : ℕ × Set ℕ) {x : ℕ} (hx : x < acc.1) :
    x ∈ (appendForbidList hε H baseOff ps acc).2 ↔ x ∈ acc.2 := by
  induction ps generalizing acc with
  | nil => exact Iff.rfl
  | cons P ps ih =>
    let k := baseOff + acc.1
    let blk := forbidBlock hε P (thresholdIndex H k + k + 1)
    have hx' : x < acc.1 + blk.1 := Nat.lt_of_lt_of_le hx (Nat.le_add_right acc.1 blk.1)
    rw [appendForbidList, ih (acc.1 + blk.1, concatSet acc.1 acc.2 blk.2) hx', mem_concatSet_iff]
    exact ⟨fun h ↦ h.elim And.left (fun ⟨hle, _⟩ ↦ by omega), fun h ↦ Or.inl ⟨h, hx⟩⟩

private lemma appendForbidList_forbids {ε : ℝ} (hε : 0 < ε) (H : ℕ → ℕ) (baseOff : ℕ)
    (ps : List (Finset ℕ)) (acc : ℕ × Set ℕ) {P : Finset ℕ} (hmem : P ∈ ps)
    (hP : forbidThreshold hε ≤ P.card) :
    ∃ r_off N : ℕ, ∃ S : Set ℕ,
      acc.1 ≤ r_off ∧
      r_off + N ≤ (appendForbidList hε H baseOff ps acc).1 ∧
      thresholdIndex H (baseOff + r_off) + (baseOff + r_off) + 1 ≤ N ∧
      0 < N ∧
      S ⊆ Set.Iio N ∧
      ¬ HasModShift N (P : Set ℕ) S ∧
      ∀ z < N, r_off + z ∈ (appendForbidList hε H baseOff ps acc).2 ↔ z ∈ S := by
  induction ps generalizing acc with
  | nil => cases hmem
  | cons Q ps ih =>
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem_ps
    · let k := baseOff + acc.1
      let blk := forbidBlock hε P (thresholdIndex H k + k + 1)
      have hspec := forbidBlock_spec_of_le hε hP (thresholdIndex H k + k + 1)
      refine ⟨acc.1, blk.1, blk.2, le_rfl, ?_, hspec.1, forbidBlock_fst_pos hε P _,
        forbidBlock_subset hε P _, hspec.2, fun z hz ↦ ?_⟩
      · exact appendForbidList_fst_ge hε H baseOff ps (acc.1 + blk.1, concatSet acc.1 acc.2 blk.2)
      · rw [appendForbidList,
          mem_appendForbidList_of_lt hε H baseOff ps (acc.1 + blk.1, concatSet acc.1 acc.2 blk.2)
            (Nat.add_lt_add_left hz acc.1),
          mem_concatSet_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨_, hlt⟩ ↦ by omega) (fun ⟨_, hzS⟩ ↦ by
            simpa only [Nat.add_sub_cancel_left] using hzS),
          fun hzS ↦ Or.inr ⟨Nat.le_add_right acc.1 z, by simpa only [Nat.add_sub_cancel_left]⟩⟩
    · obtain ⟨r_off, N, S, h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih (acc.1 + (forbidBlock hε Q _).1, concatSet acc.1 acc.2 (forbidBlock hε Q _).2) hmem_ps
      exact ⟨r_off, N, S, (Nat.le_add_right acc.1 _).trans h1, h2, h3, h4, h5, h6, h7⟩

private noncomputable def stageEps (ℓ : ℕ) : ℝ := 1 / ((ℓ : ℝ) + 2)

private lemma stageEps_pos (ℓ : ℕ) : 0 < stageEps ℓ := by
  dsimp only [stageEps]
  positivity

private noncomputable def stagePad (H : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  thresholdIndex H (forbidThreshold (stageEps_pos ℓ))

private noncomputable def stageStep (H : ℕ → ℕ) (ℓ L_prev : ℕ) : ℕ × Set ℕ :=
  let M_pad := stagePad H ℓ
  let L_pad := L_prev + M_pad
  let ps := ((Finset.range L_pad).powersetCard (H L_pad)).toList
  appendForbidList (stageEps_pos ℓ) H L_prev ps (M_pad, Set.Iio M_pad)

private noncomputable def prevLen (H : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | ℓ + 1 => prevLen H ℓ + (stageStep H ℓ (prevLen H ℓ)).1

private noncomputable def stageLen (H : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  (stageStep H ℓ (prevLen H ℓ)).1

private noncomputable def stageBlock (H : ℕ → ℕ) (ℓ : ℕ) : Set ℕ :=
  (stageStep H ℓ (prevLen H ℓ)).2

private noncomputable def densitySet (H : ℕ → ℕ) : Set ℕ :=
  concatBlocks (stageLen H) (stageBlock H)

private lemma prefixLen_stageLen_eq_prevLen (H : ℕ → ℕ) (ℓ : ℕ) :
    prefixLen (stageLen H) ℓ = prevLen H ℓ := by
  induction ℓ with
  | zero => rw [prefixLen_zero]; rfl
  | succ ℓ ih => rw [prefixLen_succ, ih]; rfl

private lemma stagePad_pos (H : ℕ → ℕ) (ℓ : ℕ) : 0 < stagePad H ℓ :=
  thresholdIndex_pos H _

private lemma stageLen_pos (H : ℕ → ℕ) (ℓ : ℕ) : 0 < stageLen H ℓ := by
  rw [stageLen, stageStep]
  exact lt_of_lt_of_le (stagePad_pos H ℓ)
    (appendForbidList_fst_ge _ _ _ _ (stagePad H ℓ, Set.Iio (stagePad H ℓ)))

private lemma le_finiteSchnirelmannDensity_stageBlock (H : ℕ → ℕ) (ℓ : ℕ) :
    1 - stageEps ℓ ≤ finiteSchnirelmannDensity (stageLen H ℓ) (stageBlock H ℓ) := by
  refine le_finiteSchnirelmannDensity_appendForbidList (stageEps_pos ℓ) H _ _ _ ?_
  exact le_finiteSchnirelmannDensity_Iio (stagePad_pos H ℓ) (by linarith [stageEps_pos ℓ])

private lemma tendsto_one_sub_stageEps :
    Filter.Tendsto (fun ℓ : ℕ ↦ 1 - stageEps ℓ) Filter.atTop (𝓝 1) := by
  have hdiv : Filter.Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / ((ℓ : ℝ) + 2)) Filter.atTop (𝓝 0) := by
    have hadd : Filter.Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hadd
  simpa only [stageEps, sub_zero] using tendsto_const_nhds.sub hdiv

private lemma lowerAsymptoticDensity_densitySet_eq_one (H : ℕ → ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity (densitySet H) = 1 :=
  lowerAsymptoticDensity_concatBlocks_eq_one (stageLen_pos H) (stageBlock H)
    (le_finiteSchnirelmannDensity_stageBlock H) tendsto_one_sub_stageEps

end DensityBlockConstruction

/-! ### Part 2: Non-existence of growth rates for density-one sets and infinite sumsets -/

section NoGrowthRateDensity

private lemma densitySet_frequently_min_prefixCard_lt {H : ℕ → ℕ}
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → H m ≤ H n)
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop)
    {B C : Set ℕ} (hBC : B + C ⊆ densitySet H) :
    ∃ᶠ N : ℕ in Filter.atTop,
      min (Dynamics.prefixCard B N) (Dynamics.prefixCard C N) < H N := by
  by_contra! hnot
  rw [Filter.eventually_atTop] at hnot
  obtain ⟨N', hN'⟩ := hnot
  let M' : ℕ := max N' 1
  obtain ⟨ℓ, hℓ⟩ :=
    ((tendsto_prefixLen_atTop (stageLen_pos H)).eventually_ge_atTop (max M' (H M'))).exists
  rw [prefixLen_stageLen_eq_prevLen] at hℓ
  let L_prev : ℕ := prevLen H ℓ
  let M_pad : ℕ := stagePad H ℓ
  let L_pad : ℕ := L_prev + M_pad
  have hM'L : M' ≤ L_prev := (le_max_left M' (H M')).trans hℓ
  have hHM'L : H M' ≤ L_prev := (le_max_right M' (H M')).trans hℓ
  have hN'L : N' ≤ L_pad := (le_max_left N' 1).trans (hM'L.trans (Nat.le_add_right L_prev M_pad))
  rcases lt_or_ge L_pad (H L_pad) with hlt | hle
  · have hmin := hN' L_pad hN'L
    have hB_le : Dynamics.prefixCard B L_pad ≤ L_pad := Dynamics.prefixCard_le B L_pad
    have hmin_le : min (Dynamics.prefixCard B L_pad) (Dynamics.prefixCard C L_pad) ≤ L_pad :=
      (min_le_left _ _).trans hB_le
    omega
  · classical
    have hB_ge : H L_pad ≤ ((Finset.range L_pad).filter (· ∈ B)).card := by
      rw [← Dynamics.prefixCard_eq_card_filter]
      exact (hN' L_pad hN'L).trans (min_le_left _ _)
    obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hB_ge
    have hP_range : P ⊆ Finset.range L_pad := hP_sub.trans (Finset.filter_subset _ _)
    have hP_mem : P ∈ ((Finset.range L_pad).powersetCard (H L_pad)).toList := by
      rw [Finset.mem_toList, Finset.mem_powersetCard]
      exact ⟨hP_range, hP_card⟩
    have hK_le : forbidThreshold (stageEps_pos ℓ) ≤ P.card := by
      have hK_lt : forbidThreshold (stageEps_pos ℓ) < H M_pad :=
        lt_apply_thresholdIndex htend (forbidThreshold (stageEps_pos ℓ))
      have hM_le : M_pad ≤ L_pad := Nat.le_add_left M_pad L_prev
      have hH_le : H M_pad ≤ H L_pad := hmono M_pad L_pad (stagePad_pos H ℓ) hM_le
      omega
    obtain ⟨r_off, N, S, hr_ge, hrN_le, hI_le, hN_pos, hS_sub, hS_no, hS_iff⟩ :=
      appendForbidList_forbids (stageEps_pos ℓ) H L_prev
        ((Finset.range L_pad).powersetCard (H L_pad)).toList (M_pad, Set.Iio M_pad)
        hP_mem hK_le
    let k : ℕ := L_prev + r_off
    have hrN_le' : r_off + N ≤ stageLen H ℓ := hrN_le
    have hsub_A : densitySet H ∩ Set.Ico k (k + N) ⊆ (· + k) '' (S ∩ Set.Iio N) := by
      intro x ⟨hxA, hxk_lo, hxk_hi⟩
      refine ⟨x - k, ⟨?_, Set.mem_Iio.mpr (by dsimp only [k] at hxk_lo hxk_hi; omega)⟩,
        Nat.sub_add_cancel hxk_lo⟩
      have hzx : r_off + (x - k) < stageLen H ℓ :=
        lt_of_lt_of_le (by dsimp only [k] at hxk_lo hxk_hi ⊢; omega) hrN_le'
      have hx_eq : x = prefixLen (stageLen H) ℓ + (r_off + (x - k)) := by
        rw [prefixLen_stageLen_eq_prevLen]
        dsimp only [L_prev, k] at hxk_lo ⊢
        omega
      rw [hx_eq, densitySet, prefixLen_add_mem_concatBlocks_iff hzx] at hxA
      exact (hS_iff (x - k) (by omega)).mp hxA
    have hno_int : ¬ HasIntShift (P : Set ℕ) (densitySet H ∩ Set.Ico k (k + N)) :=
      not_hasIntShift_of_not_hasModShift hN_pos hS_no hsub_A
    let I_k : ℕ := thresholdIndex H k
    have hC_sub : C ∩ Set.Iio I_k ⊆ Set.Iio k := by
      intro c ⟨hcC, hcI⟩
      rw [Set.mem_Iio] at hcI ⊢
      by_contra! hkc
      apply hno_int
      rw [hasIntShift_iff]
      refine ⟨(c : ℤ), fun p hp ↦ ?_⟩
      have hpB : p ∈ B := (Finset.mem_filter.mp (hP_sub (Finset.mem_coe.mp hp))).2
      have hp_lt : p < L_pad := Finset.mem_range.mp (hP_range (Finset.mem_coe.mp hp))
      have hcp_mem : c + p ∈ densitySet H := by
        rw [add_comm]
        exact hBC (Set.add_mem_add hpB hcC)
      have hcp_lo : k ≤ c + p := Nat.le_trans hkc (Nat.le_add_right c p)
      have hcp_hi : c + p < k + N := by
        dsimp only [I_k, k, L_pad] at hcI hp_lt ⊢
        omega
      refine ⟨c + p, ⟨hcp_mem, hcp_lo, hcp_hi⟩, ?_⟩
      push_cast
      rfl
    have hC_card : Dynamics.prefixCard C I_k ≤ k := by
      calc Dynamics.prefixCard C I_k
          = (C ∩ Set.Iio I_k).ncard := Dynamics.prefixCard_def C I_k
        _ ≤ (Set.Iio k).ncard := Set.ncard_le_ncard hC_sub (Set.finite_Iio k)
        _ = Dynamics.prefixCard Set.univ k := by rw [Dynamics.prefixCard_def, Set.univ_inter]
        _ = k := Dynamics.prefixCard_univ k
    have hk_lt_H : k < H I_k := lt_apply_thresholdIndex htend k
    have hM'_lt_Ik : M' < I_k := by
      by_contra! hIk_le
      have h1 : H I_k ≤ H M' := hmono I_k M' (one_le_thresholdIndex H k) hIk_le
      have h2 : H M' ≤ k := hHM'L.trans (Nat.le_add_right L_prev r_off)
      omega
    have hN'_le_Ik : N' ≤ I_k := (le_max_left N' 1).trans hM'_lt_Ik.le
    have hIk_ge : H I_k ≤ Dynamics.prefixCard C I_k :=
      (hN' I_k hN'_le_Ik).trans (min_le_right _ _)
    omega

/-- **No growth rate for infinite sumsets in density-one subsets of `ℕ₀`**: for any function
`H : ℕ → ℕ` nondecreasing on `{1, 2, ...}` with `H N → ∞`, there exists `A ⊆ ℕ` with
`ProbabilityTheory.lowerAsymptoticDensity A = 1` such that for all infinite sets `B, C ⊆ ℕ` with
`B + C ⊆ A`, `min (Dynamics.prefixCard B N) (Dynamics.prefixCard C N) < H N` holds for infinitely
many `N`. -/
theorem no_growth_rate_density_nat0 {H : ℕ → ℕ}
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → H m ≤ H n)
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop) :
    ∃ A : Set ℕ, ProbabilityTheory.lowerAsymptoticDensity A = 1 ∧
      ∀ B C : Set ℕ, B.Infinite → C.Infinite → (B : Set ℕ) + (C : Set ℕ) ⊆ A →
        ∃ᶠ N : ℕ in Filter.atTop,
          min (Dynamics.prefixCard B N) (Dynamics.prefixCard C N) < H N :=
  ⟨densitySet H, lowerAsymptoticDensity_densitySet_eq_one H, fun _ _ _ _ hBC ↦
    densitySet_frequently_min_prefixCard_lt hmono htend hBC⟩

private lemma lowerAsymptoticDensity_shiftTwo_eq_one {A₀ : Set ℕ}
    (hA₀ : ProbabilityTheory.lowerAsymptoticDensity A₀ = 1) :
    ProbabilityTheory.lowerAsymptoticDensity ({x : ℕ | 2 ≤ x ∧ x - 2 ∈ A₀} ∪ {1}) = 1 := by
  let A : Set ℕ := {x : ℕ | 2 ≤ x ∧ x - 2 ∈ A₀} ∪ {1}
  let r₀ : ℕ → ℝ := fun n ↦ (Dynamics.prefixCard A₀ n : ℝ) / (n : ℝ)
  let r : ℕ → ℝ := fun n ↦ (Dynamics.prefixCard A n : ℝ) / (n : ℝ)
  have hliminf₀ : Filter.liminf r₀ Filter.atTop = 1 := by
    rw [← lowerAsymptoticDensity_eq_liminf_prefixCard]
    exact hA₀
  have hlimsup₀ : Filter.limsup r₀ Filter.atTop ≤ 1 :=
    Filter.limsup_le_of_le (Dynamics.isCoboundedUnder_prefixCard_div A₀)
      (Filter.Eventually.of_forall (Dynamics.prefixCard_div_le_one A₀))
  have htend₀ : Filter.Tendsto r₀ Filter.atTop (𝓝 1) :=
    tendsto_of_le_liminf_of_limsup_le hliminf₀.symm.le hlimsup₀
      (Dynamics.isBoundedUnder_prefixCard_div A₀)
      (Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCard_div_nonneg A₀⟩)
  have hsub_tend : Filter.Tendsto (fun n : ℕ ↦ n - 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b + 2, fun n hn ↦ by omega⟩
  have hcomp : Filter.Tendsto (fun n : ℕ ↦ r₀ (n - 2)) Filter.atTop (𝓝 1) :=
    htend₀.comp hsub_tend
  have hratio : Filter.Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 1) := by
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have h1sub : Filter.Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h2
    have heq : ∀ᶠ n : ℕ in Filter.atTop,
        1 - (2 : ℝ) / (n : ℝ) = ((n - 2 : ℕ) : ℝ) / (n : ℝ) := by
      refine (Filter.eventually_ge_atTop 2).mono fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_sub hn, Nat.cast_ofNat, sub_div, div_self hn_pos.ne']
    exact h1sub.congr' heq
  have hprod : Filter.Tendsto (fun n : ℕ ↦ r₀ (n - 2) * (((n - 2 : ℕ) : ℝ) / (n : ℝ)))
      Filter.atTop (𝓝 1) := by
    simpa only [mul_one] using hcomp.mul hratio
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
      r₀ (n - 2) * (((n - 2 : ℕ) : ℝ) / (n : ℝ)) ≤ r n := by
    refine (Filter.eventually_ge_atTop 3).mono fun n hn ↦ ?_
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [r₀, r]
    rw [div_mul_div_cancel₀ hn2_pos.ne']
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg n)
    rw [Dynamics.prefixCard_def, Dynamics.prefixCard_def]
    have himg : (· + 2) '' (A₀ ∩ Set.Iio (n - 2)) ⊆ A ∩ Set.Iio n := by
      rintro y ⟨x, ⟨hxA, hxlt⟩, rfl⟩
      rw [Set.mem_Iio] at hxlt
      exact ⟨Or.inl ⟨by dsimp only; omega, by simpa only [Nat.add_sub_cancel] using hxA⟩,
        Set.mem_Iio.mpr (by dsimp only; omega)⟩
    calc (A₀ ∩ Set.Iio (n - 2)).ncard
        = ((· + 2) '' (A₀ ∩ Set.Iio (n - 2))).ncard :=
          (Set.ncard_image_of_injective _ (add_left_injective 2)).symm
      _ ≤ (A ∩ Set.Iio n).ncard :=
          Set.ncard_le_ncard himg ((Set.finite_Iio n).subset Set.inter_subset_right)
  have htend : Filter.Tendsto r Filter.atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod tendsto_const_nhds hle_ev
      (Filter.Eventually.of_forall (Dynamics.prefixCard_div_le_one A))
  rw [lowerAsymptoticDensity_eq_liminf_prefixCard]
  exact htend.liminf_eq

private lemma prefixCardIcc_eq_prefixCard_shiftOne {S : Set ℕ} (hS : S ⊆ Set.Ici 1) (N : ℕ) :
    Dynamics.prefixCardIcc S N = Dynamics.prefixCard ((· - 1) '' S) N := by
  let f : ℕ → ℕ := fun x ↦ x - 1
  have hinj : Set.InjOn f (S ∩ Set.Icc 1 N) := fun a ha b hb hab ↦ by
    have ha1 : 1 ≤ a := ha.2.1
    have hb1 : 1 ≤ b := hb.2.1
    dsimp only [f] at hab
    omega
  have himg : f '' (S ∩ Set.Icc 1 N) = ((· - 1) '' S) ∩ Set.Iio N := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, f]
    constructor
    · rintro ⟨x, ⟨hxS, hx1, hxN⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, by omega⟩
    · rintro ⟨⟨x, hxS, rfl⟩, hlt⟩
      have hx1 : 1 ≤ x := hS hxS
      exact ⟨x, ⟨hxS, hx1, by omega⟩, rfl⟩
  rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCard_def, ← himg, hinj.ncard_image]

/-- **No growth rate for infinite sumsets in density-one subsets of `ℕ = Set.Ici 1`**: for any
function `H : ℕ → ℕ` nondecreasing on `{1, 2, ...}` with `H N → ∞`, there exists a set
`A ⊆ Set.Ici 1` with `ProbabilityTheory.lowerAsymptoticDensity A = 1` such that for all infinite
sets `B, C ⊆ Set.Ici 1` with `B + C ⊆ A`,
`min (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N` holds for infinitely many `N`.
-/
theorem no_growth_rate_density {H : ℕ → ℕ}
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → H m ≤ H n)
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop) :
    ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ ProbabilityTheory.lowerAsymptoticDensity A = 1 ∧
      ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
        (B : Set ℕ) + (C : Set ℕ) ⊆ A →
        ∃ᶠ N : ℕ in Filter.atTop,
          min (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N := by
  obtain ⟨A₀, hA₀_dens, hA₀_no⟩ := no_growth_rate_density_nat0 hmono htend
  let A : Set ℕ := {x : ℕ | 2 ≤ x ∧ x - 2 ∈ A₀} ∪ {1}
  refine ⟨A, ?_, lowerAsymptoticDensity_shiftTwo_eq_one hA₀_dens, ?_⟩
  · intro x hx
    rcases hx with ⟨hx2, _⟩ | hx1
    · exact (by omega : 1 ≤ x)
    · exact le_of_eq (Set.mem_singleton_iff.mp hx1).symm
  · intro B C hB_sub hC_sub hB_inf hC_inf hBC
    let B₀ : Set ℕ := (· - 1) '' B
    let C₀ : Set ℕ := (· - 1) '' C
    have hB_inj : Set.InjOn (· - 1) B := fun a ha b hb hab ↦ by
      have ha1 : 1 ≤ a := hB_sub ha
      have hb1 : 1 ≤ b := hB_sub hb
      dsimp only at hab
      omega
    have hC_inj : Set.InjOn (· - 1) C := fun a ha b hb hab ↦ by
      have ha1 : 1 ≤ a := hC_sub ha
      have hb1 : 1 ≤ b := hC_sub hb
      dsimp only at hab
      omega
    have hB₀_inf : B₀.Infinite := hB_inf.image hB_inj
    have hC₀_inf : C₀.Infinite := hC_inf.image hC_inj
    have hBC₀ : B₀ + C₀ ⊆ A₀ := by
      rintro x ⟨b₀, ⟨b, hbB, rfl⟩, c₀, ⟨c, hcC, rfl⟩, rfl⟩
      have hb1 : 1 ≤ b := hB_sub hbB
      have hc1 : 1 ≤ c := hC_sub hcC
      have hsum : b + c ∈ A := hBC (Set.add_mem_add hbB hcC)
      rcases hsum with ⟨_, hmem⟩ | h1
      · change b - 1 + (c - 1) ∈ A₀
        rwa [show (b - 1) + (c - 1) = (b + c) - 2 by omega]
      · exfalso
        rw [Set.mem_singleton_iff] at h1
        omega
    have hfreq := hA₀_no B₀ C₀ hB₀_inf hC₀_inf hBC₀
    refine hfreq.mono fun N hN ↦ ?_
    rwa [prefixCardIcc_eq_prefixCard_shiftOne hB_sub N,
      prefixCardIcc_eq_prefixCard_shiftOne hC_sub N]

/-- **No growth rate for infinite sumsets** (both the two-coloring and density-one formulations):
for any function `H : ℕ → ℕ` nondecreasing on `{1, 2, ...}` with `H N → ∞`, both a two-coloring of
`Set.Ici 1` and a density-one subset of `Set.Ici 1` witness the failure of `H` as a guaranteed
sumset growth rate. -/
theorem no_growth_rate_infinite_sumsets {H : ℕ → ℕ}
    (hmono : ∀ m n, 1 ≤ m → m ≤ n → H m ≤ H n)
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop) :
    (∃ A₀ A₁ : Set ℕ, A₀ ⊆ Set.Ici 1 ∧ A₁ ⊆ Set.Ici 1 ∧ Disjoint A₀ A₁ ∧
      A₀ ∪ A₁ = Set.Ici 1 ∧
      ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
        ((B : Set ℕ) + (C : Set ℕ) ⊆ A₀ ∨ (B : Set ℕ) + (C : Set ℕ) ⊆ A₁) →
        ∃ᶠ N : ℕ in Filter.atTop,
          max (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N) ∧
    (∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧ ProbabilityTheory.lowerAsymptoticDensity A = 1 ∧
      ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 → B.Infinite → C.Infinite →
        (B : Set ℕ) + (C : Set ℕ) ⊆ A →
        ∃ᶠ N : ℕ in Filter.atTop,
          min (Dynamics.prefixCardIcc B N) (Dynamics.prefixCardIcc C N) < H N) :=
  ⟨no_growth_rate_coloring hmono htend, no_growth_rate_density hmono htend⟩

private lemma infinite_of_eventually_le_prefixCardIcc {H : ℕ → ℕ}
    (htend : Filter.Tendsto H Filter.atTop Filter.atTop) {S : Set ℕ}
    (hev : ∀ᶠ N : ℕ in Filter.atTop, H N ≤ Dynamics.prefixCardIcc S N) :
    S.Infinite := by
  intro hfin
  obtain ⟨N, hN_gt, hN_le⟩ := ((htend.eventually_gt_atTop S.ncard).and hev).exists
  have hcard : Dynamics.prefixCardIcc S N ≤ S.ncard := by
    rw [Dynamics.prefixCardIcc_def]
    exact Set.ncard_le_ncard Set.inter_subset_left hfin
  omega

/-- Negative resolution of `InfiniteDensityQuestion δ` for every `δ ≤ 1`. -/
theorem not_infiniteDensityQuestion {δ : ℝ} (hδ : δ ≤ 1) : ¬ InfiniteDensityQuestion δ := by
  rw [infiniteDensityQuestion_iff]
  rintro ⟨H, hHmono, hHtend, hfor⟩
  obtain ⟨A, hA_sub, hA_dens, hA_no⟩ :=
    no_growth_rate_density (fun _ _ _ hmn ↦ hHmono hmn) hHtend
  obtain ⟨B, C, hB_sub, hC_sub, hBC, hev⟩ := hfor A hA_sub (hA_dens.symm ▸ hδ)
  have hB_inf : B.Infinite :=
    infinite_of_eventually_le_prefixCardIcc hHtend (hev.mono fun _ hN ↦ hN.trans (min_le_left _ _))
  have hC_inf : C.Infinite :=
    infinite_of_eventually_le_prefixCardIcc hHtend (hev.mono fun _ hN ↦ hN.trans (min_le_right _ _))
  have hfreq := hA_no B C hB_sub hC_sub hB_inf hC_inf hBC
  obtain ⟨N, hlt, hle⟩ := (hfreq.and_eventually hev).exists
  omega

end NoGrowthRateDensity

end Papers.arxiv_2606_07310
