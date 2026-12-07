module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan
   Zhou, Jose Blanchet, "Robust Assortment Optimization from Observational Data",
   arXiv:2602.10696 (v3), https://arxiv.org/abs/2602.10696. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10696.AlgorithmDefs

import PaperLib.Statistics.HighDimensional.MetricFano
import PaperLib.Statistics.HighDimensional.SparsePacking
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Packing Construction, Hard Instances, KL Bounds, and Fano Minimax Rates

This module formalizes the packing-number lemma, the hard problem instance classes and offline
observational dataset, the single-step and product-measure KL divergence bounds, Fano's lemma, and
the minimax symmetric-difference lower bounds for Lu, Han, Zhong, Zhou, and Blanchet,
*Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.packingConst`, `Papers.arxiv_2602_10696.packingMinK`,
  `Papers.arxiv_2602_10696.exists_sparse_packing`: Gilbert–Varshamov packing of `K`-sized
  assortments inside `[4K]` (`lem-packing-number`).
* `Papers.arxiv_2602_10696.hardDivParams`, `Papers.arxiv_2602_10696.hardUniParams`,
  `Papers.arxiv_2602_10696.hardDatasetAssortments`: non-uniform and uniform hard instance
  classes and balanced offline dataset construction.
* `Papers.arxiv_2602_10696.klDiv_hardDiv_le`, `Papers.arxiv_2602_10696.klDiv_hardUni_le`,
  `Papers.arxiv_2602_10696.klDiv_datasetMeasure_eq_sum`: single-assortment KL bounds
  (`lem-KL-new-upper-bound-non-uniform`, `lem-KL-new-upper-bound-uniform`) and product
  factorization.
* `Papers.arxiv_2602_10696.fano_finite_lower_bound`: finite Fano lower bound (`lem-fano`).
* `Papers.arxiv_2602_10696.minimax_symmDiff_nonuniform`,
  `Papers.arxiv_2602_10696.minimax_symmDiff_uniform`: minimax symmetric-difference lower
  bounds (`lem: minimax rate 1`, `lem: minimax rate 2`).

## Source correspondence

* `tex/appendix/proof_main_jin.tex`: Appendix B.3 (`lem-packing-number`,
  `eq:_proof_lower_bound_0`, `eq: offline dataset proof`, `lem: minimax rate 1`,
  `lem-KL-new-upper-bound-non-uniform`, `eq:_proof_lower_bound_2`, `lem: minimax rate 2`,
  `lem-KL-new-upper-bound-uniform`).
* `tex/appendix/lemmas.tex`: Appendix D (`lem-fano`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped ENNReal BigOperators
open MeasureTheory InformationTheory

section PackingNumber

/-- Absolute packing-rate constant `C₁ = (1 / 2) * log (3 / 2) > 0` for `lem-packing-number`. -/
noncomputable def packingConst : ℝ :=
  (1 / 2 : ℝ) * Real.log (3 / 2 : ℝ)

lemma packingConst_def : packingConst = (1 / 2 : ℝ) * Real.log (3 / 2 : ℝ) := by rfl

lemma packingConst_pos : 0 < packingConst := by
  rw [packingConst_def]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

lemma packingConst_le_quarter : packingConst ≤ (1 / 4 : ℝ) := by
  rw [packingConst_def]
  have hlog : Real.log (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

/-- Threshold cardinality `C₂ = max 1 ⌈2 * log 2 / C₁⌉₊` ensuring `log |ℱ| ≥ 2 log 2`. -/
noncomputable def packingMinK : ℕ :=
  max 1 (Nat.ceil (2 * Real.log 2 / packingConst))

lemma packingMinK_def :
    packingMinK = max 1 (Nat.ceil (2 * Real.log 2 / packingConst)) := by rfl

lemma one_le_packingMinK : 1 ≤ packingMinK := by
  rw [packingMinK_def]
  exact le_max_left _ _

lemma two_mul_log_two_le_packingConst_mul {K : ℕ} (hK : packingMinK ≤ K) :
    2 * Real.log 2 ≤ packingConst * (K : ℝ) := by
  rw [packingMinK_def] at hK
  have hceil : (Nat.ceil (2 * Real.log 2 / packingConst) : ℝ) ≤ (K : ℝ) :=
    Nat.cast_le.mpr (le_trans (le_max_right _ _) hK)
  have hdiv : 2 * Real.log 2 / packingConst ≤ (K : ℝ) := le_trans (Nat.le_ceil _) hceil
  exact ((div_le_iff₀ packingConst_pos).mp hdiv).trans_eq (mul_comm _ _)

private lemma fin2_ne_zero_iff (x : Fin 2) : x ≠ 0 ↔ x = 1 := by
  rw [ne_eq, Fin.ext_iff, Fin.ext_iff]
  have hx := x.isLt
  omega

private def binaryVecToSubset (d : ℕ) (u : Fin d → Fin 2) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ u i = 1

private lemma binaryVecToSubset_injective (d : ℕ) :
    Function.Injective (binaryVecToSubset d) := by
  intro u v huv
  funext i
  have hi : i ∈ binaryVecToSubset d u ↔ i ∈ binaryVecToSubset d v := by rw [huv]
  simp only [binaryVecToSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_cases hu : u i = 1
  · rw [hu, hi.mp hu]
  · have hu0 : u i = 0 := by have := (fin2_ne_zero_iff (u i)).not.mpr hu; tauto
    have hv0 : v i = 0 := by have := (fin2_ne_zero_iff (v i)).not.mpr (hi.not.mp hu); tauto
    rw [hu0, hv0]

private lemma card_binaryVecToSubset {d : ℕ} (u : Fin d → Fin 2) :
    (binaryVecToSubset d u).card = hammingNorm u := by
  rw [binaryVecToSubset, hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, fin2_ne_zero_iff]

private lemma symmDiffCard_binaryVecToSubset {d : ℕ} (u v : Fin d → Fin 2) :
    symmDiffCard (binaryVecToSubset d u) (binaryVecToSubset d v) = hammingDist u v := by
  rw [symmDiffCard_def, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_symmDiff, binaryVecToSubset, Finset.mem_filter, Finset.mem_univ,
    true_and, ne_eq]
  by_cases hu : u i = 1 <;> by_cases hv : v i = 1
  · simp [hu, hv]
  · have hv0 : v i = 0 := by have := (fin2_ne_zero_iff (v i)).not.mpr hv; tauto
    simp [hu, hv0]
  · have hu0 : u i = 0 := by have := (fin2_ne_zero_iff (u i)).not.mpr hu; tauto
    simp [hu0, hv]
  · have hu0 : u i = 0 := by have := (fin2_ne_zero_iff (u i)).not.mpr hu; tauto
    have hv0 : v i = 0 := by have := (fin2_ne_zero_iff (v i)).not.mpr hv; tauto
    simp [hu0, hv0]

/-- Packing lemma on `Fin (4 * K)` (`lem-packing-number`): for every `K ≥ 1`, there exists a
collection `ℱ` of `K`-element subsets of `Fin (4 * K)` with `symmDiffCard S T > K / 2` for
distinct `S, T ∈ ℱ` and `packingConst * K ≤ Real.log ℱ.card`. -/
theorem exists_sparse_packing_finFourK {K : ℕ} (hK : 1 ≤ K) :
    ∃ ℱ : Finset (Finset (Fin (4 * K))),
      (∀ S ∈ ℱ, S.card = K) ∧
      (∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → K / 2 < symmDiffCard S T) ∧
      1 ≤ ℱ.card ∧
      packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ) := by
  obtain ⟨A, hA_sub, hA_sep, hA_card, hA_log⟩ :=
    ProbabilityTheory.exists_sparsePacking_log_card_ge (d := 4 * K) (s := K) (N := 1)
      hK (by omega) le_rfl
  let ℱ := A.image (binaryVecToSubset (4 * K))
  have hℱ_card : ℱ.card = A.card :=
    Finset.card_image_of_injective A (binaryVecToSubset_injective (4 * K))
  refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨u, huA, rfl⟩
    have hu_norm : hammingNorm u = K := ProbabilityTheory.mem_sparseVectors.mp (hA_sub huA)
    rw [card_binaryVecToSubset, hu_norm]
  · intro S hS T hT hne
    rcases Finset.mem_image.mp hS with ⟨u, huA, rfl⟩
    rcases Finset.mem_image.mp hT with ⟨v, hvA, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (by rw [h])
    rw [symmDiffCard_binaryVecToSubset]
    exact hA_sep u huA v hvA huv
  · simpa [hℱ_card] using hA_card
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hratio : (((4 * K - K : ℕ) : ℝ) / (K : ℝ)) = 3 := by
      have h4 : (4 * K - K : ℕ) = 3 * K := by omega
      rw [h4, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hK_pos.ne']
    have hsub_cast : ((K - K / 2 : ℕ) : ℝ) = (K : ℝ) - ((K / 2 : ℕ) : ℝ) :=
      Nat.cast_sub (Nat.div_le_self K 2)
    have hhalf_cast : ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) / 2 := by
      have : 2 * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 * (K / 2) ≤ K)
      linarith
    have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    rw [hratio, Nat.cast_one, Real.log_one, mul_zero, add_zero, hsub_cast] at hA_log
    have hlog_step : packingConst * (K : ℝ) ≤
        ((K : ℝ) - ((K / 2 : ℕ) : ℝ)) * Real.log 3 - ((K / 2 : ℕ) : ℝ) * Real.log 2 := by
      have hlog_eq : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
        Real.log_div (by norm_num) (by norm_num)
      rw [packingConst_def, hlog_eq]
      nlinarith
    simpa [hℱ_card] using le_trans hlog_step hA_log

private lemma symmDiffCard_map_castLE {m N : ℕ} (hm : m ≤ N) (A B : Finset (Fin m)) :
    symmDiffCard (A.map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩)
      (B.map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩) = symmDiffCard A B := by
  let f : Fin m ↪ Fin N := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  rw [symmDiffCard_def, symmDiffCard_def]
  have heq : symmDiff (A.map f) (B.map f) = (symmDiff A B).map f := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_map]
    constructor
    · rintro (⟨⟨a, ha, rfl⟩, hxB⟩ | ⟨⟨b, hb, rfl⟩, hxA⟩)
      · exact ⟨a, Or.inl ⟨ha, fun h ↦ hxB ⟨a, h, rfl⟩⟩, rfl⟩
      · exact ⟨b, Or.inr ⟨hb, fun h ↦ hxA ⟨b, h, rfl⟩⟩, rfl⟩
    · rintro ⟨a, (⟨ha, hna⟩ | ⟨ha, hna⟩), rfl⟩
      · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hab⟩ ↦ hna (f.injective hab ▸ hb)⟩
      · exact Or.inr ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hab⟩ ↦ hna (f.injective hab ▸ hb)⟩
  rw [heq, Finset.card_map]

/-- Packing lemma on `Fin N` (`lem-packing-number`): for `1 ≤ K` and `4 * K ≤ N`, there exists a
collection `ℱ` of `K`-element subsets of `{i : Fin N | i.1 < 4 * K}` with
`K / 2 < symmDiffCard S T` (hence `K / 4 ≤ symmDiffCard S T`) for distinct `S, T ∈ ℱ` and
`packingConst * K ≤ Real.log ℱ.card`. -/
theorem exists_sparse_packing {N K : ℕ} (hK : 1 ≤ K) (hN : 4 * K ≤ N) :
    ∃ ℱ : Finset (Finset (Fin N)),
      (∀ S ∈ ℱ, S.card = K) ∧
      (∀ S ∈ ℱ, ∀ i ∈ S, i.1 < 4 * K) ∧
      (∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → K / 2 < symmDiffCard S T) ∧
      1 ≤ ℱ.card ∧
      packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ) := by
  obtain ⟨ℱ₀, hcard₀, hsep₀, h1₀, hlog₀⟩ := exists_sparse_packing_finFourK hK
  let f : Fin (4 * K) ↪ Fin N := ⟨Fin.castLE hN, Fin.castLE_injective hN⟩
  let mapSet : Finset (Fin (4 * K)) → Finset (Fin N) := fun S ↦ S.map f
  have hinj : Function.Injective mapSet := fun A B hAB ↦ by
    ext x
    have : f x ∈ mapSet A ↔ f x ∈ mapSet B := by rw [hAB]
    simpa [mapSet] using this
  let ℱ := ℱ₀.image mapSet
  have hℱ_card : ℱ.card = ℱ₀.card := Finset.card_image_of_injective ℱ₀ hinj
  refine ⟨ℱ, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨A, hA, rfl⟩
    rw [Finset.card_map, hcard₀ A hA]
  · intro S hS i hi
    rcases Finset.mem_image.mp hS with ⟨A, _, rfl⟩
    rcases Finset.mem_map.mp hi with ⟨a, _, rfl⟩
    exact a.2
  · intro S hS T hT hne
    rcases Finset.mem_image.mp hS with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp hT with ⟨B, hB, rfl⟩
    have hAB : A ≠ B := fun h ↦ hne (by rw [h])
    rw [symmDiffCard_map_castLE hN A B]
    exact hsep₀ A hA B hB hAB
  · simpa [hℱ_card] using h1₀
  · simpa [hℱ_card] using hlog₀

lemma card_packing_ge_four_of_ge {N K : ℕ} {ℱ : Finset (Finset (Fin N))}
    (hK : packingMinK ≤ K) (hlog : packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ)) :
    4 ≤ ℱ.card := by
  have h2log : 2 * Real.log 2 ≤ Real.log (ℱ.card : ℝ) :=
    le_trans (two_mul_log_two_le_packingConst_mul hK) hlog
  have hℱ_pos : 0 < ℱ.card := by
    by_contra h0
    have hcard0 : ℱ.card = 0 := by omega
    rw [hcard0, Nat.cast_zero, Real.log_zero] at h2log
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hlog4 : Real.log (4 : ℝ) ≤ Real.log (ℱ.card : ℝ) := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow, Nat.cast_ofNat]
    exact h2log
  have hcast : (4 : ℝ) ≤ (ℱ.card : ℝ) :=
    (Real.log_le_log_iff (by norm_num) (Nat.cast_pos.mpr hℱ_pos)).mp hlog4
  exact_mod_cast hcast

end PackingNumber

section HardInstances

/-- Attraction parameters `v` for the non-uniform hard instance class `𝒱`
(`eq:_proof_lower_bound_0`): `1/K + eps` on `S_star`, `1/K` on `[4K] \ S_star`, and `1` on
`[N] \ [4K]`. -/
noncomputable def hardDivAttr (N K : ℕ) (eps : ℝ) (S_star : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ S_star then 1 / (K : ℝ) + eps else if i.1 < 4 * K then 1 / (K : ℝ) else 1

lemma hardDivAttr_def (N K : ℕ) (eps : ℝ) (S_star : Finset (Fin N)) (i : Fin N) :
    hardDivAttr N K eps S_star i =
      if i ∈ S_star then 1 / (K : ℝ) + eps else if i.1 < 4 * K then 1 / (K : ℝ) else 1 := by
  rfl

lemma hardDivAttr_of_mem {N K : ℕ} {eps : ℝ} {S_star : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ S_star) : hardDivAttr N K eps S_star i = 1 / (K : ℝ) + eps := by
  rw [hardDivAttr_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

lemma hardDivAttr_of_notMem_lt {N K : ℕ} {eps : ℝ} {S_star : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ S_star) (h4 : i.1 < 4 * K) :
    hardDivAttr N K eps S_star i = 1 / (K : ℝ) := by
  rw [hardDivAttr_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
    ite_eq_left_iff.mpr fun h ↦ absurd h4 h]

lemma hardDivAttr_of_notMem_ge {N K : ℕ} {eps : ℝ} {S_star : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ S_star) (h4 : 4 * K ≤ i.1) :
    hardDivAttr N K eps S_star i = 1 := by
  rw [hardDivAttr_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h4)]

lemma hardDivAttr_nonneg {N K : ℕ} {eps : ℝ} (heps : 0 ≤ eps) (S_star : Finset (Fin N))
    (i : Fin N) : 0 ≤ hardDivAttr N K eps S_star i := by
  rw [hardDivAttr_def]
  split_ifs <;> positivity

lemma hardDivAttr_pos {N K : ℕ} (hK : 0 < K) {eps : ℝ} (heps : 0 ≤ eps)
    (S_star : Finset (Fin N)) (i : Fin N) : 0 < hardDivAttr N K eps S_star i := by
  rw [hardDivAttr_def]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  split_ifs <;> positivity

/-- Revenue parameters `r` for the non-uniform hard instance class `𝒱`
(`eq:_proof_lower_bound_0`): `rMax` on `S_star ∪ [4K]` and `0` outside. -/
def hardDivRev (N K : ℕ) (rMax : ℝ) (S_star : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ S_star then rMax else if i.1 < 4 * K then rMax else 0

lemma hardDivRev_def (N K : ℕ) (rMax : ℝ) (S_star : Finset (Fin N)) (i : Fin N) :
    hardDivRev N K rMax S_star i =
      if i ∈ S_star then rMax else if i.1 < 4 * K then rMax else 0 := by rfl

lemma hardDivRev_nonneg {N K : ℕ} {rMax : ℝ} (hrMax : 0 ≤ rMax) (S_star : Finset (Fin N))
    (i : Fin N) : 0 ≤ hardDivRev N K rMax S_star i := by
  rw [hardDivRev_def]
  split_ifs <;> linarith

lemma hardDivRev_le {N K : ℕ} {rMax : ℝ} (hrMax : 0 ≤ rMax) (S_star : Finset (Fin N))
    (i : Fin N) : hardDivRev N K rMax S_star i ≤ rMax := by
  rw [hardDivRev_def]
  split_ifs <;> linarith

/-- Non-uniform hard problem instance `(v, r)` associated with target assortment `S_star`. -/
noncomputable def hardDivParams (N K : ℕ) (rMax eps : ℝ) (S_star : Finset (Fin N)) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  (hardDivAttr N K eps S_star, hardDivRev N K rMax S_star)

@[simp]
lemma fst_hardDivParams (N K : ℕ) (rMax eps : ℝ) (S_star : Finset (Fin N)) :
    (hardDivParams N K rMax eps S_star).1 = hardDivAttr N K eps S_star := by rfl

@[simp]
lemma snd_hardDivParams (N K : ℕ) (rMax eps : ℝ) (S_star : Finset (Fin N)) :
    (hardDivParams N K rMax eps S_star).2 = hardDivRev N K rMax S_star := by rfl

/-- Attraction parameters `v` for the uniform hard instance class `𝒱_uni`
(`eq:_proof_lower_bound_2`): `1/K + eps'` on `S_star` and `1/K` on `S_starᶜ`. -/
noncomputable def hardUniAttr (N K : ℕ) (eps' : ℝ) (S_star : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i ∈ S_star then 1 / (K : ℝ) + eps' else 1 / (K : ℝ)

lemma hardUniAttr_def (N K : ℕ) (eps' : ℝ) (S_star : Finset (Fin N)) (i : Fin N) :
    hardUniAttr N K eps' S_star i = if i ∈ S_star then 1 / (K : ℝ) + eps' else 1 / (K : ℝ) := by
  rfl

lemma hardUniAttr_of_mem {N K : ℕ} {eps' : ℝ} {S_star : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ S_star) : hardUniAttr N K eps' S_star i = 1 / (K : ℝ) + eps' := by
  rw [hardUniAttr_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

lemma hardUniAttr_of_notMem {N K : ℕ} {eps' : ℝ} {S_star : Finset (Fin N)} {i : Fin N}
    (hi : i ∉ S_star) : hardUniAttr N K eps' S_star i = 1 / (K : ℝ) := by
  rw [hardUniAttr_def, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

lemma hardUniAttr_nonneg {N K : ℕ} {eps' : ℝ} (heps : 0 ≤ eps') (S_star : Finset (Fin N))
    (i : Fin N) : 0 ≤ hardUniAttr N K eps' S_star i := by
  rw [hardUniAttr_def]
  split_ifs <;> positivity

lemma hardUniAttr_pos {N K : ℕ} (hK : 0 < K) {eps' : ℝ} (heps : 0 ≤ eps')
    (S_star : Finset (Fin N)) (i : Fin N) : 0 < hardUniAttr N K eps' S_star i := by
  rw [hardUniAttr_def]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  split_ifs <;> positivity

/-- Uniform revenue vector assigning `rMax` to every item. -/
def hardUniRev (N : ℕ) (rMax : ℝ) (_ : Fin N) : ℝ := rMax

lemma hardUniRev_def (N : ℕ) (rMax : ℝ) (i : Fin N) : hardUniRev N rMax i = rMax := by rfl

/-- Uniform hard problem instance `(v, r)` associated with target assortment `S_star`. -/
noncomputable def hardUniParams (N K : ℕ) (rMax eps' : ℝ) (S_star : Finset (Fin N)) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  (hardUniAttr N K eps' S_star, hardUniRev N rMax)

@[simp]
lemma fst_hardUniParams (N K : ℕ) (rMax eps' : ℝ) (S_star : Finset (Fin N)) :
    (hardUniParams N K rMax eps' S_star).1 = hardUniAttr N K eps' S_star := by rfl

@[simp]
lemma snd_hardUniParams (N K : ℕ) (rMax eps' : ℝ) (S_star : Finset (Fin N)) :
    (hardUniParams N K rMax eps' S_star).2 = hardUniRev N rMax := by rfl

/-- The `(K - 1)`-element dummy block `{4K + 1, ..., 5K - 1}` in `Fin N` (corresponding to
`{4K + 2, ..., 5K}` in 1-indexed notation). -/
def hardDatasetTail (N K : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j : Fin N ↦ 4 * K + 1 ≤ j.1 ∧ j.1 < 5 * K

lemma hardDatasetTail_def (N K : ℕ) :
    hardDatasetTail N K =
      Finset.univ.filter fun j : Fin N ↦ 4 * K + 1 ≤ j.1 ∧ j.1 < 5 * K := by rfl

@[simp]
lemma mem_hardDatasetTail {N K : ℕ} {j : Fin N} :
    j ∈ hardDatasetTail N K ↔ 4 * K + 1 ≤ j.1 ∧ j.1 < 5 * K := by
  simp [hardDatasetTail_def]

lemma card_hardDatasetTail {N K : ℕ} (hK : 0 < K) (hN : 5 * K ≤ N) :
    (hardDatasetTail N K).card = K - 1 := by
  have hbij : (hardDatasetTail N K).card = (Finset.Ico (4 * K + 1) (5 * K)).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Ico.mpr (mem_hardDatasetTail.mp hj)
    · intro _ _ _ _ heq
      exact Fin.ext heq
    · intro m hm
      exact ⟨⟨m, by rw [Finset.mem_Ico] at hm; omega⟩,
        mem_hardDatasetTail.mpr (Finset.mem_Ico.mp hm), rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

/-- Block assortment `S^(ℓ) = {ℓ} ∪ {4K + 1, ..., 5K - 1}` for `ℓ : Fin (4 * K)`. -/
def hardBlockAssortment (N K : ℕ) (hN : 5 * K ≤ N) (ℓ : Fin (4 * K)) : Finset (Fin N) :=
  insert ⟨ℓ.1, by omega⟩ (hardDatasetTail N K)

lemma hardBlockAssortment_def (N K : ℕ) (hN : 5 * K ≤ N) (ℓ : Fin (4 * K)) :
    hardBlockAssortment N K hN ℓ = insert ⟨ℓ.1, by omega⟩ (hardDatasetTail N K) := by rfl

lemma head_notMem_hardDatasetTail {N K : ℕ} (hN : 5 * K ≤ N) (ℓ : Fin (4 * K)) :
    (⟨ℓ.1, by omega⟩ : Fin N) ∉ hardDatasetTail N K := by
  simp only [mem_hardDatasetTail]
  have hℓ : ℓ.1 < 4 * K := ℓ.isLt
  omega

lemma card_hardBlockAssortment {N K : ℕ} (hK : 0 < K) (hN : 5 * K ≤ N) (ℓ : Fin (4 * K)) :
    (hardBlockAssortment N K hN ℓ).card = K := by
  rw [hardBlockAssortment_def, Finset.card_insert_of_notMem (head_notMem_hardDatasetTail hN ℓ),
    card_hardDatasetTail hK hN]
  omega

/-- Offline dataset assortments `S_k = {⌊k / nMin⌋} ∪ {4K + 1, ..., 5K - 1}` for
`k : Fin (4 * K * nMin)` (`eq: offline dataset proof`). -/
def hardDatasetAssortments (N K nMin : ℕ) (_hK : 0 < K) (hN : 5 * K ≤ N) (hn : 0 < nMin) :
    Fin (4 * K * nMin) → Finset (Fin N) :=
  fun k ↦ hardBlockAssortment N K hN ⟨(k : ℕ) / nMin, Nat.div_lt_iff_lt_mul hn |>.mpr k.isLt⟩

lemma hardDatasetAssortments_def (N K nMin : ℕ) (hK : 0 < K) (hN : 5 * K ≤ N) (hn : 0 < nMin)
    (k : Fin (4 * K * nMin)) :
    hardDatasetAssortments N K nMin hK hN hn k =
      hardBlockAssortment N K hN ⟨(k : ℕ) / nMin, Nat.div_lt_iff_lt_mul hn |>.mpr k.isLt⟩ := by
  rfl

lemma card_hardDatasetAssortments (N K nMin : ℕ) (hK : 0 < K) (hN : 5 * K ≤ N) (hn : 0 < nMin)
    (k : Fin (4 * K * nMin)) : (hardDatasetAssortments N K nMin hK hN hn k).card = K :=
  card_hardBlockAssortment hK hN _

lemma obsCount_hardDatasetAssortments (N K nMin : ℕ) (hK : 0 < K) (hN : 5 * K ≤ N)
    (hn : 0 < nMin) {i : Fin N} (hi : i.1 < 4 * K) :
    obsCount (hardDatasetAssortments N K nMin hK hN hn) i = nMin := by
  rw [obsCount_def]
  have hbij : (Finset.univ.filter fun k : Fin (4 * K * nMin) ↦
      i ∈ hardDatasetAssortments N K nMin hK hN hn k).card =
      (Finset.univ : Finset (Fin nMin)).card := by
    refine Finset.card_bij (fun k _ ↦ ⟨(k : ℕ) % nMin, Nat.mod_lt k.1 hn⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_filter] at hk₁ hk₂
      have hmem₁ : i ∈ hardBlockAssortment N K hN ⟨k₁.1 / nMin, _⟩ := hk₁.2
      have hmem₂ : i ∈ hardBlockAssortment N K hN ⟨k₂.1 / nMin, _⟩ := hk₂.2
      rw [hardBlockAssortment_def, Finset.mem_insert, mem_hardDatasetTail] at hmem₁ hmem₂
      have hdiv₁ : k₁.1 / nMin = i.1 := by
        rcases hmem₁ with he | htail
        · rw [Fin.ext_iff] at he; dsimp only at he; exact he.symm
        · omega
      have hdiv₂ : k₂.1 / nMin = i.1 := by
        rcases hmem₂ with he | htail
        · rw [Fin.ext_iff] at he; dsimp only at he; exact he.symm
        · omega
      have hmod : k₁.1 % nMin = k₂.1 % nMin := Fin.ext_iff.mp heq
      apply Fin.ext
      rw [← Nat.div_add_mod k₁.1 nMin, ← Nat.div_add_mod k₂.1 nMin, hdiv₁, hdiv₂, hmod]
    · intro r _
      have hk_lt : i.1 * nMin + r.1 < 4 * K * nMin := by
        have hr : r.1 < nMin := r.isLt
        nlinarith
      refine ⟨⟨i.1 * nMin + r.1, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hardDatasetAssortments_def, hardBlockAssortment_def, Finset.mem_insert]
        left
        apply Fin.ext
        dsimp only
        rw [mul_comm i.1 nMin, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, add_zero]
      · apply Fin.ext
        dsimp only
        rw [mul_comm i.1 nMin, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  simpa using hbij

end HardInstances

section KLBounds

private lemma mnlWeight_pos_of_mem {N : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 < v i)
    {S : Finset (Fin N)} {x : Fin (N + 1)} (hx : x ∈ assortmentSupport S) :
    0 < mnlWeight v S x := by
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ (hv i).le
  have htot : 0 < totalAttr v S := totalAttr_pos hv0 S
  refine Fin.cases (fun _ ↦ ?_) (fun i hi ↦ ?_) x hx
  · rw [mnlWeight_zero]
    exact div_pos zero_lt_one htot
  · rw [succ_mem_assortmentSupport] at hi
    rw [mnlWeight_succ_of_mem v hi]
    exact div_pos (hv i) htot

private lemma klDiv_mnlPMF_eq_zero_of_eqOn {N : ℕ} {v v' : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i) {S : Finset (Fin N)}
    (heq : ∀ i ∈ S, v i = v' i) :
    klDiv (mnlPMF v hv S).toMeasure (mnlPMF v' hv' S).toMeasure = 0 := by
  have hpmf : mnlPMF v hv S = mnlPMF v' hv' S := by
    refine PMF.ext fun x ↦ ?_
    rw [mnlPMF_apply, mnlPMF_apply]
    congr 1
    have htot : totalAttr v S = totalAttr v' S := by
      rw [totalAttr_def, totalAttr_def, Finset.sum_congr rfl heq]
    rw [mnlWeight_def, mnlWeight_def]
    split_ifs with hx
    · congr 1
      refine Fin.cases (fun _ ↦ by simp) (fun i hi ↦ ?_) x hx
      rw [succ_mem_assortmentSupport] at hi
      simp [heq i hi]
    · rfl
  rw [hpmf, klDiv_self]

private lemma klDiv_mnlPMF_le_chiSq {N : ℕ} {v v' : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 < v' i) (S : Finset (Fin N)) :
    klDiv (mnlPMF v hv S).toMeasure (mnlPMF v' (fun i ↦ (hv' i).le) S).toMeasure ≤
      ENNReal.ofReal (∑ x ∈ assortmentSupport S,
        mnlWeight v' S x * (mnlWeight v S x / mnlWeight v' S x - 1) ^ 2) := by
  let hv'0 : ∀ i, 0 ≤ v' i := fun i ↦ (hv' i).le
  let μ := (mnlPMF v hv S).toMeasure
  let ν := (mnlPMF v' hv'0 S).toMeasure
  have hsing_μ : ∀ x, μ {x} = ENNReal.ofReal (mnlWeight v S x) := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mnlPMF_apply]
  have hsing_ν : ∀ x, ν {x} = ENNReal.ofReal (mnlWeight v' S x) := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mnlPMF_apply]
  have hsupp_pos : ∀ x ∈ assortmentSupport S, ν {x} ≠ 0 := fun x hx ↦ by
    rw [hsing_ν]
    exact (ENNReal.ofReal_pos.mpr (mnlWeight_pos_of_mem hv' hx)).ne'
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    apply Finset.sum_eq_zero
    intro x hx
    have hxs : x ∈ s := (Set.toFinite s).mem_toFinset.mp hx
    have hνx : ν {x} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hxs) hs
    have hxnot : x ∉ assortmentSupport S := fun hmem ↦ hsupp_pos x hmem hνx
    have hw0 : mnlWeight v S x = 0 := by
      rw [mnlWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hxnot]
    rw [hsing_μ, hw0, ENNReal.ofReal_zero]
  refine (klDiv_le_chiSqDiv μ ν).trans ?_
  rw [chiSqDiv_of_ac hac, lintegral_fintype]
  have hsum_sub :
      (∑ x : Fin (N + 1), ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) * ν {x}) =
        ∑ x ∈ assortmentSupport S,
          ENNReal.ofReal (mnlWeight v' S x * (mnlWeight v S x / mnlWeight v' S x - 1) ^ 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ (assortmentSupport S))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Measure.rnDeriv_eq_measure_singleton_div (hsupp_pos x hx) (measure_ne_top ν _),
        ENNReal.toReal_div, hsing_μ, hsing_ν,
        ENNReal.toReal_ofReal (mnlWeight_nonneg hv S x),
        ENNReal.toReal_ofReal (mnlWeight_nonneg hv'0 S x),
        mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (mnlWeight_nonneg hv'0 S x)]
    · intro x _ hx
      have hw0 : mnlWeight v' S x = 0 := by
        rw [mnlWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      rw [hsing_ν, hw0, ENNReal.ofReal_zero, mul_zero]
  rw [hsum_sub, ENNReal.ofReal_sum_of_nonneg]
  intro x _
  exact mul_nonneg (mnlWeight_nonneg hv'0 S x) (sq_nonneg _)

private lemma chiSq_hardBlock_eq {N K : ℕ} (hK : 0 < K) (hN : 5 * K ≤ N)
    (ℓ : Fin (4 * K)) {v v' : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 < v' i)
    {vTail : ℝ} (hvTail : vTail ≠ 0)
    (htail : ∀ j ∈ hardDatasetTail N K, v j = vTail ∧ v' j = vTail) :
    ∑ x ∈ assortmentSupport (hardBlockAssortment N K hN ℓ),
        mnlWeight v' (hardBlockAssortment N K hN ℓ) x *
          (mnlWeight v (hardBlockAssortment N K hN ℓ) x /
            mnlWeight v' (hardBlockAssortment N K hN ℓ) x - 1) ^ 2 =
      let head : Fin N := ⟨ℓ.1, by omega⟩
      let T := totalAttr v (hardBlockAssortment N K hN ℓ)
      let T' := totalAttr v' (hardBlockAssortment N K hN ℓ)
      (1 + ((K : ℝ) - 1) * vTail) / T' * (T' / T - 1) ^ 2 +
        (v' head / T') * ((v head * T') / (v' head * T) - 1) ^ 2 := by
  let head : Fin N := ⟨ℓ.1, by omega⟩
  let S := hardBlockAssortment N K hN ℓ
  have hnot0 : (0 : Fin (N + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    simp [Fin.succ_ne_zero]
  have hS_map : S.map ⟨Fin.succ, Fin.succ_injective _⟩ =
      insert head.succ ((hardDatasetTail N K).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
    rw [show S = insert head (hardDatasetTail N K) from rfl, Finset.map_insert]
    rfl
  have hnot_head : head.succ ∉ (hardDatasetTail N K).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, not_exists, not_and]
    intro j hj heq
    rw [heq] at hj
    exact head_notMem_hardDatasetTail hN ℓ hj
  rw [assortmentSupport_def, Finset.sum_insert hnot0, hS_map, Finset.sum_insert hnot_head,
    Finset.sum_map]
  have hhead_mem : head ∈ S := by
    dsimp only [S]; rw [hardBlockAssortment_def]; exact Finset.mem_insert_self _ _
  have htail_mem : ∀ j ∈ hardDatasetTail N K, j ∈ S := fun j hj ↦ by
    dsimp only [S]; rw [hardBlockAssortment_def]; exact Finset.mem_insert_of_mem hj
  have hT : totalAttr v S ≠ 0 := (totalAttr_pos hv S).ne'
  have hT' : totalAttr v' S ≠ 0 := (totalAttr_pos (fun i ↦ (hv' i).le) S).ne'
  have hvhead : v' head ≠ 0 := (hv' head).ne'
  have h0 : mnlWeight v' S 0 * (mnlWeight v S 0 / mnlWeight v' S 0 - 1) ^ 2 =
      (1 / totalAttr v' S) * (totalAttr v' S / totalAttr v S - 1) ^ 2 := by
    rw [mnlWeight_zero, mnlWeight_zero]
    field_simp [hT, hT']
  have hhead_term : mnlWeight v' S head.succ *
      (mnlWeight v S head.succ / mnlWeight v' S head.succ - 1) ^ 2 =
      (v' head / totalAttr v' S) *
        ((v head * totalAttr v' S) / (v' head * totalAttr v S) - 1) ^ 2 := by
    rw [mnlWeight_succ_of_mem v hhead_mem, mnlWeight_succ_of_mem v' hhead_mem]
    field_simp [hT, hT', hvhead]
  have htail_term : ∑ j ∈ hardDatasetTail N K, mnlWeight v' S j.succ *
      (mnlWeight v S j.succ / mnlWeight v' S j.succ - 1) ^ 2 =
      (((K : ℝ) - 1) * vTail) / totalAttr v' S * (totalAttr v' S / totalAttr v S - 1) ^ 2 := by
    have hcon : ∀ j ∈ hardDatasetTail N K, mnlWeight v' S j.succ *
        (mnlWeight v S j.succ / mnlWeight v' S j.succ - 1) ^ 2 =
        (vTail / totalAttr v' S) * (totalAttr v' S / totalAttr v S - 1) ^ 2 := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := htail j hj
      rw [mnlWeight_succ_of_mem v (htail_mem j hj),
        mnlWeight_succ_of_mem v' (htail_mem j hj), hj1, hj2]
      field_simp [hT, hT', hvTail]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, card_hardDatasetTail hK hN, nsmul_eq_mul,
      Nat.cast_sub hK, Nat.cast_one]
    ring
  simp only [Function.Embedding.coeFn_mk] at htail_term ⊢
  rw [h0, hhead_term, htail_term]
  ring

private lemma totalAttr_hardBlock_hardDiv {N K : ℕ} (hK : 0 < K) (hN : 5 * K ≤ N)
    {eps : ℝ} {S_star : Finset (Fin N)} (hS : ∀ i ∈ S_star, i.1 < 4 * K)
    (ℓ : Fin (4 * K)) :
    totalAttr (hardDivAttr N K eps S_star) (hardBlockAssortment N K hN ℓ) =
      (K : ℝ) + 1 / (K : ℝ) + if (⟨ℓ.1, by omega⟩ : Fin N) ∈ S_star then eps else 0 := by
  let head : Fin N := ⟨ℓ.1, by omega⟩
  rw [totalAttr_def, hardBlockAssortment_def,
    Finset.sum_insert (head_notMem_hardDatasetTail hN ℓ)]
  have htail : ∑ j ∈ hardDatasetTail N K, hardDivAttr N K eps S_star j = (K : ℝ) - 1 := by
    have hconst : ∀ j ∈ hardDatasetTail N K, hardDivAttr N K eps S_star j = 1 := by
      intro j hj
      rw [mem_hardDatasetTail] at hj
      exact hardDivAttr_of_notMem_ge (fun hm ↦ by linarith [hS j hm, hj.1]) (by omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_hardDatasetTail hK hN, nsmul_eq_mul,
      mul_one, Nat.cast_sub hK, Nat.cast_one]
  rw [htail]
  by_cases hmem : head ∈ S_star
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hardDivAttr_of_mem hmem]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, hardDivAttr_of_notMem_lt hmem ℓ.isLt]
    ring

private lemma totalAttr_hardBlock_hardUni {N K : ℕ} (hK : 0 < K) (hN : 5 * K ≤ N)
    {eps' : ℝ} {S_star : Finset (Fin N)} (hS : ∀ i ∈ S_star, i.1 < 4 * K)
    (ℓ : Fin (4 * K)) :
    totalAttr (hardUniAttr N K eps' S_star) (hardBlockAssortment N K hN ℓ) =
      2 + if (⟨ℓ.1, by omega⟩ : Fin N) ∈ S_star then eps' else 0 := by
  let head : Fin N := ⟨ℓ.1, by omega⟩
  have hKpos : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  rw [totalAttr_def, hardBlockAssortment_def,
    Finset.sum_insert (head_notMem_hardDatasetTail hN ℓ)]
  have htail : ∑ j ∈ hardDatasetTail N K, hardUniAttr N K eps' S_star j =
      ((K : ℝ) - 1) / (K : ℝ) := by
    have hconst : ∀ j ∈ hardDatasetTail N K, hardUniAttr N K eps' S_star j = 1 / (K : ℝ) := by
      intro j hj
      rw [mem_hardDatasetTail] at hj
      exact hardUniAttr_of_notMem (fun hm ↦ by linarith [hS j hm, hj.1])
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_hardDatasetTail hK hN, nsmul_eq_mul,
      Nat.cast_sub hK, Nat.cast_one, mul_one_div]
  rw [htail]
  by_cases hmem : head ∈ S_star
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hardUniAttr_of_mem hmem]
    field_simp [hKpos]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem, hardUniAttr_of_notMem hmem]
    field_simp [hKpos]
    ring

/-- Single-assortment KL upper bound for the non-uniform hard class
(`lem-KL-new-upper-bound-non-uniform`). -/
theorem klDiv_hardDiv_le {N K : ℕ} (hN : 5 * K ≤ N) {eps : ℝ} (heps : 0 ≤ eps)
    {S_star S_star' : Finset (Fin N)}
    (hS : ∀ i ∈ S_star, i.1 < 4 * K) (hS' : ∀ i ∈ S_star', i.1 < 4 * K)
    (ℓ : Fin (4 * K))
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i}
    {hv' : ∀ i, 0 ≤ hardDivAttr N K eps S_star' i} :
    klDiv (mnlPMF (hardDivAttr N K eps S_star) hv (hardBlockAssortment N K hN ℓ)).toMeasure
      (mnlPMF (hardDivAttr N K eps S_star') hv' (hardBlockAssortment N K hN ℓ)).toMeasure ≤
      ENNReal.ofReal
        (if (⟨ℓ.1, by omega⟩ ∈ S_star ↔ ⟨ℓ.1, by omega⟩ ∉ S_star') then 5 * eps ^ 2 else 0) := by
  have hK : 0 < K := by have := ℓ.isLt; omega
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let head : Fin N := ⟨ℓ.1, by omega⟩
  let v := hardDivAttr N K eps S_star
  let v' := hardDivAttr N K eps S_star'
  have htail_eq : ∀ j ∈ hardDatasetTail N K, v j = 1 ∧ v' j = 1 := fun j hj ↦ by
    rw [mem_hardDatasetTail] at hj
    exact ⟨hardDivAttr_of_notMem_ge (fun hm ↦ by linarith [hS j hm, hj.1]) (by omega),
      hardDivAttr_of_notMem_ge (fun hm ↦ by linarith [hS' j hm, hj.1]) (by omega)⟩
  by_cases hsame : (head ∈ S_star ↔ head ∈ S_star')
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by tauto), ENNReal.ofReal_zero]
    refine le_of_eq (klDiv_mnlPMF_eq_zero_of_eqOn hv hv' fun i hi ↦ ?_)
    rw [hardBlockAssortment_def, Finset.mem_insert] at hi
    rcases hi with rfl | htail
    · by_cases hm : head ∈ S_star
      · rw [hardDivAttr_of_mem hm, hardDivAttr_of_mem (hsame.mp hm)]
      · rw [hardDivAttr_of_notMem_lt hm ℓ.isLt,
          hardDivAttr_of_notMem_lt (fun h' ↦ hm (hsame.mpr h')) ℓ.isLt]
    · exact (htail_eq i htail).1.trans (htail_eq i htail).2.symm
  · have hdiff : (head ∈ S_star ↔ head ∉ S_star') := by tauto
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiff h]
    have hv'_pos : ∀ i, 0 < v' i := hardDivAttr_pos hK heps S_star'
    refine (klDiv_mnlPMF_le_chiSq hv hv'_pos (hardBlockAssortment N K hN ℓ)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [chiSq_hardBlock_eq hK hN ℓ hv hv'_pos one_ne_zero htail_eq]
    dsimp only
    set A : ℝ := (K : ℝ) + 1 / (K : ℝ)
    have hA_ge : (K : ℝ) ≤ A := by simp only [A]; linarith [div_nonneg zero_le_one hKpos.le]
    have hA_pos : 0 < A := lt_of_lt_of_le hKpos hA_ge
    have hAeps_pos : 0 < A + eps := by linarith
    have htot1 := totalAttr_hardBlock_hardDiv hK hN (eps := eps) hS ℓ
    have htot2 := totalAttr_hardBlock_hardDiv hK hN (eps := eps) hS' ℓ
    by_cases h1 : head ∈ S_star
    · have h2 : head ∉ S_star' := hdiff.mp h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at htot1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at htot2
      dsimp only [v, v']
      rw [htot1, htot2, add_zero, hardDivAttr_of_mem h1, hardDivAttr_of_notMem_lt h2 ℓ.isLt]
      have hchi : (1 + ((K : ℝ) - 1) * 1) / A * (A / (A + eps) - 1) ^ 2 +
          1 / (K : ℝ) / A * ((1 / (K : ℝ) + eps) * A / (1 / (K : ℝ) * (A + eps)) - 1) ^ 2 =
          (K : ℝ) ^ 2 * eps ^ 2 / (A + eps) ^ 2 := by
        simp only [A]
        field_simp [hKpos.ne', hA_pos.ne', hAeps_pos.ne']
        ring
      rw [hchi]
      have hden : (K : ℝ) ^ 2 ≤ (A + eps) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hle1 : (K : ℝ) ^ 2 * eps ^ 2 / (A + eps) ^ 2 ≤ eps ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hAeps_pos)]
        exact (mul_le_mul_of_nonneg_right hden (sq_nonneg eps)).trans_eq (mul_comm _ _)
      linarith [sq_nonneg eps]
    · have h2 : head ∈ S_star' := by tauto
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at htot1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at htot2
      dsimp only [v, v']
      rw [htot1, htot2, add_zero, hardDivAttr_of_notMem_lt h1 ℓ.isLt, hardDivAttr_of_mem h2]
      have hkeps_pos : 0 < 1 / (K : ℝ) + eps := by positivity
      have hchi : (1 + ((K : ℝ) - 1) * 1) / (A + eps) * ((A + eps) / A - 1) ^ 2 +
          (1 / (K : ℝ) + eps) / (A + eps) *
            (1 / (K : ℝ) * (A + eps) / ((1 / (K : ℝ) + eps) * A) - 1) ^ 2 =
          (K : ℝ) * eps ^ 2 / (A ^ 2 * (A + eps)) +
            (K : ℝ) ^ 2 * eps ^ 2 / (A ^ 2 * (A + eps) * (1 / (K : ℝ) + eps)) := by
        simp only [A]
        field_simp [hKpos.ne', hA_pos.ne', hAeps_pos.ne', hkeps_pos.ne']
        ring
      rw [hchi]
      have hinv : 1 / (1 / (K : ℝ) + eps) ≤ (K : ℝ) := by
        rw [div_le_iff₀ hkeps_pos]
        have hkk : 1 = (K : ℝ) * (1 / (K : ℝ)) := by field_simp [hKpos.ne']
        nlinarith
      have hterm2 : (K : ℝ) ^ 2 * eps ^ 2 / (A ^ 2 * (A + eps) * (1 / (K : ℝ) + eps)) ≤
          (K : ℝ) ^ 3 * eps ^ 2 / (A ^ 2 * (A + eps)) := by
        calc (K : ℝ) ^ 2 * eps ^ 2 / (A ^ 2 * (A + eps) * (1 / (K : ℝ) + eps))
            = ((K : ℝ) ^ 2 * eps ^ 2 / (A ^ 2 * (A + eps))) * (1 / (1 / (K : ℝ) + eps)) := by
              rw [div_mul_div_comm, mul_one]
          _ ≤ ((K : ℝ) ^ 2 * eps ^ 2 / (A ^ 2 * (A + eps))) * (K : ℝ) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (K : ℝ) ^ 3 * eps ^ 2 / (A ^ 2 * (A + eps)) := by ring
      have hsum_bound : (K : ℝ) * eps ^ 2 / (A ^ 2 * (A + eps)) +
          (K : ℝ) ^ 3 * eps ^ 2 / (A ^ 2 * (A + eps)) =
          (K : ℝ) ^ 2 * eps ^ 2 / (A * (A + eps)) := by
        simp only [A]
        field_simp [hKpos.ne', hA_pos.ne', hAeps_pos.ne']
        ring
      have hden : (K : ℝ) ^ 2 ≤ A * (A + eps) := by nlinarith [hA_ge]
      have hle1 : (K : ℝ) ^ 2 * eps ^ 2 / (A * (A + eps)) ≤ eps ^ 2 := by
        rw [div_le_iff₀ (mul_pos hA_pos hAeps_pos)]
        exact (mul_le_mul_of_nonneg_right hden (sq_nonneg eps)).trans_eq (mul_comm _ _)
      linarith [sq_nonneg eps]

/-- Single-assortment KL upper bound for the uniform hard class
(`lem-KL-new-upper-bound-uniform`). -/
theorem klDiv_hardUni_le {N K : ℕ} (hN : 5 * K ≤ N) {eps' : ℝ} (heps : 0 ≤ eps')
    {S_star S_star' : Finset (Fin N)}
    (hS : ∀ i ∈ S_star, i.1 < 4 * K) (hS' : ∀ i ∈ S_star', i.1 < 4 * K)
    (ℓ : Fin (4 * K))
    {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i}
    {hv' : ∀ i, 0 ≤ hardUniAttr N K eps' S_star' i} :
    klDiv (mnlPMF (hardUniAttr N K eps' S_star) hv (hardBlockAssortment N K hN ℓ)).toMeasure
      (mnlPMF (hardUniAttr N K eps' S_star') hv' (hardBlockAssortment N K hN ℓ)).toMeasure ≤
      ENNReal.ofReal
        (if (⟨ℓ.1, by omega⟩ ∈ S_star ↔ ⟨ℓ.1, by omega⟩ ∉ S_star')
          then 5 * (K : ℝ) * eps' ^ 2 else 0) := by
  have hK : 0 < K := by have := ℓ.isLt; omega
  have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let head : Fin N := ⟨ℓ.1, by omega⟩
  let v := hardUniAttr N K eps' S_star
  let v' := hardUniAttr N K eps' S_star'
  have htail_eq : ∀ j ∈ hardDatasetTail N K, v j = 1 / (K : ℝ) ∧ v' j = 1 / (K : ℝ) :=
    fun j hj ↦ by
      rw [mem_hardDatasetTail] at hj
      exact ⟨hardUniAttr_of_notMem (fun hm ↦ by linarith [hS j hm, hj.1]),
        hardUniAttr_of_notMem (fun hm ↦ by linarith [hS' j hm, hj.1])⟩
  by_cases hsame : (head ∈ S_star ↔ head ∈ S_star')
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by tauto), ENNReal.ofReal_zero]
    refine le_of_eq (klDiv_mnlPMF_eq_zero_of_eqOn hv hv' fun i hi ↦ ?_)
    rw [hardBlockAssortment_def, Finset.mem_insert] at hi
    rcases hi with rfl | htail
    · by_cases hm : head ∈ S_star
      · rw [hardUniAttr_of_mem hm, hardUniAttr_of_mem (hsame.mp hm)]
      · rw [hardUniAttr_of_notMem hm,
          hardUniAttr_of_notMem (fun h' ↦ hm (hsame.mpr h'))]
    · exact (htail_eq i htail).1.trans (htail_eq i htail).2.symm
  · have hdiff : (head ∈ S_star ↔ head ∉ S_star') := by tauto
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiff h]
    have hv'_pos : ∀ i, 0 < v' i := hardUniAttr_pos hK heps S_star'
    refine (klDiv_mnlPMF_le_chiSq hv hv'_pos (hardBlockAssortment N K hN ℓ)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [chiSq_hardBlock_eq hK hN ℓ hv hv'_pos (by positivity) htail_eq]
    dsimp only
    have h2eps_pos : 0 < 2 + eps' := by linarith
    have htot1 := totalAttr_hardBlock_hardUni hK hN (eps' := eps') hS ℓ
    have htot2 := totalAttr_hardBlock_hardUni hK hN (eps' := eps') hS' ℓ
    by_cases h1 : head ∈ S_star
    · have h2 : head ∉ S_star' := hdiff.mp h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h] at htot1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at htot2
      dsimp only [v, v']
      rw [htot1, htot2, add_zero, hardUniAttr_of_mem h1, hardUniAttr_of_notMem h2]
      have hchi : (1 + ((K : ℝ) - 1) * (1 / (K : ℝ))) / 2 * (2 / (2 + eps') - 1) ^ 2 +
          1 / (K : ℝ) / 2 * ((1 / (K : ℝ) + eps') * 2 / (1 / (K : ℝ) * (2 + eps')) - 1) ^ 2 =
          ((2 - 1 / (K : ℝ)) / 2 + (K : ℝ) * (2 - 1 / (K : ℝ)) ^ 2 / 2) *
            eps' ^ 2 / (2 + eps') ^ 2 := by
        field_simp [hKpos.ne', h2eps_pos.ne']
        ring
      rw [hchi]
      have hnum : (2 - 1 / (K : ℝ)) / 2 + (K : ℝ) * (2 - 1 / (K : ℝ)) ^ 2 / 2 =
          2 * (K : ℝ) - 1 := by
        field_simp [hKpos.ne']
        ring
      have hden : (4 : ℝ) ≤ (2 + eps') ^ 2 := by nlinarith
      have hle : ((2 - 1 / (K : ℝ)) / 2 + (K : ℝ) * (2 - 1 / (K : ℝ)) ^ 2 / 2) *
          eps' ^ 2 / (2 + eps') ^ 2 ≤ (2 * (K : ℝ) - 1) * eps' ^ 2 / 4 := by
        rw [hnum]
        exact div_le_div_of_nonneg_left (mul_nonneg (by linarith [hK_ge1]) (sq_nonneg eps'))
          (by norm_num) hden
      nlinarith [sq_nonneg eps']
    · have h2 : head ∈ S_star' := by tauto
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1] at htot1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at htot2
      dsimp only [v, v']
      rw [htot1, htot2, add_zero, hardUniAttr_of_notMem h1, hardUniAttr_of_mem h2]
      have hkeps_pos : 0 < 1 / (K : ℝ) + eps' := by positivity
      have hchi : (1 + ((K : ℝ) - 1) * (1 / (K : ℝ))) / (2 + eps') *
            ((2 + eps') / 2 - 1) ^ 2 +
          (1 / (K : ℝ) + eps') / (2 + eps') *
            (1 / (K : ℝ) * (2 + eps') / ((1 / (K : ℝ) + eps') * 2) - 1) ^ 2 =
          ((2 - 1 / (K : ℝ)) / (4 * (2 + eps'))) * eps' ^ 2 +
            ((2 - 1 / (K : ℝ)) ^ 2 / (4 * (2 + eps') * (1 / (K : ℝ) + eps'))) * eps' ^ 2 := by
        field_simp [hKpos.ne', h2eps_pos.ne', hkeps_pos.ne']
        ring
      rw [hchi]
      have hle1 : (2 - 1 / (K : ℝ)) / (4 * (2 + eps')) ≤ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        have h1K : 0 ≤ 1 / (K : ℝ) := by positivity
        linarith
      have hle2 : (2 - 1 / (K : ℝ)) ^ 2 / (4 * (2 + eps') * (1 / (K : ℝ) + eps')) ≤
          (K : ℝ) / 2 := by
        have hden : 8 / (K : ℝ) ≤ 4 * (2 + eps') * (1 / (K : ℝ) + eps') := by
          calc 8 / (K : ℝ) = (4 * 2) * (1 / (K : ℝ)) := by ring
            _ ≤ 4 * (2 + eps') * (1 / (K : ℝ) + eps') :=
              mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have hnum : (2 - 1 / (K : ℝ)) ^ 2 ≤ 4 := by
          have h1K : 0 ≤ 1 / (K : ℝ) := by positivity
          have h1K1 : 1 / (K : ℝ) ≤ 1 := div_le_one_of_le₀ hK_ge1 hKpos.le
          nlinarith
        calc (2 - 1 / (K : ℝ)) ^ 2 / (4 * (2 + eps') * (1 / (K : ℝ) + eps'))
            ≤ 4 / (8 / (K : ℝ)) := div_le_div₀ (by norm_num) hnum (by positivity) hden
          _ = (K : ℝ) / 2 := by field_simp [hKpos.ne']; ring
      have hsum : (2 - 1 / (K : ℝ)) / (4 * (2 + eps')) +
          (2 - 1 / (K : ℝ)) ^ 2 / (4 * (2 + eps') * (1 / (K : ℝ) + eps')) ≤ 5 * (K : ℝ) := by
        linarith
      nlinarith [sq_nonneg eps']

/-- Tensorization of KL divergence for `datasetMeasure` over finite product trajectories. -/
theorem klDiv_datasetMeasure_eq_sum {N n : ℕ} {v v' : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i) (S_seq : Fin n → Finset (Fin N)) :
    klDiv (datasetMeasure v hv S_seq) (datasetMeasure v' hv' S_seq) =
      ∑ k : Fin n, klDiv (mnlPMF v hv (S_seq k)).toMeasure
        (mnlPMF v' hv' (S_seq k)).toMeasure := by
  rw [datasetMeasure_def, datasetMeasure_def, klDiv_pi_eq_sum]

private def blockIndexEquiv (m n : ℕ) (hn : 0 < n) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.1 * n + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun k := (⟨k.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩, ⟨k.1 % n, Nat.mod_lt k.1 hn⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [mul_comm p.1.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [mul_comm p.1.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    ext
    dsimp only
    rw [mul_comm (k.1 / n) n, Nat.div_add_mod]

/-- Grouping of the product KL divergence over the `nMin` identical copies of each block
assortment `hardBlockAssortment N K hN ℓ`. -/
theorem klDiv_datasetMeasure_hardDataset_eq {N K nMin : ℕ} (hK : 0 < K) (hN : 5 * K ≤ N)
    (hn : 0 < nMin) {v v' : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i) :
    klDiv (datasetMeasure v hv (hardDatasetAssortments N K nMin hK hN hn))
        (datasetMeasure v' hv' (hardDatasetAssortments N K nMin hK hN hn)) =
      (nMin : ℝ≥0∞) * ∑ ℓ : Fin (4 * K),
        klDiv (mnlPMF v hv (hardBlockAssortment N K hN ℓ)).toMeasure
          (mnlPMF v' hv' (hardBlockAssortment N K hN ℓ)).toMeasure := by
  rw [klDiv_datasetMeasure_eq_sum]
  let f : Fin (4 * K) → ℝ≥0∞ := fun ℓ ↦
    klDiv (mnlPMF v hv (hardBlockAssortment N K hN ℓ)).toMeasure
      (mnlPMF v' hv' (hardBlockAssortment N K hN ℓ)).toMeasure
  have hreidx :
      (∑ k : Fin (4 * K * nMin), klDiv
        (mnlPMF v hv (hardDatasetAssortments N K nMin hK hN hn k)).toMeasure
        (mnlPMF v' hv' (hardDatasetAssortments N K nMin hK hN hn k)).toMeasure) =
        ∑ p : Fin (4 * K) × Fin nMin, f p.1 := by
    symm
    refine Fintype.sum_equiv (blockIndexEquiv (4 * K) nMin hn) _ _ fun ⟨ℓ, r⟩ ↦ ?_
    have hdiv : ((blockIndexEquiv (4 * K) nMin hn (ℓ, r)).1) / nMin = ℓ.1 := by
      change (ℓ.1 * nMin + r.1) / nMin = ℓ.1
      rw [mul_comm ℓ.1 nMin, Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, add_zero]
    have hfin : (⟨(blockIndexEquiv (4 * K) nMin hn (ℓ, r)).1 / nMin,
        Nat.div_lt_iff_lt_mul hn |>.mpr (blockIndexEquiv (4 * K) nMin hn (ℓ, r)).isLt⟩ :
        Fin (4 * K)) = ℓ := Fin.ext hdiv
    simp only [f, hardDatasetAssortments_def, hfin]
  rw [hreidx, Fintype.sum_prod_type]
  simp [f, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

theorem klDiv_datasetMeasure_hardDiv_le {N K nMin : ℕ} (hK : 0 < K) (hN : 5 * K ≤ N)
    (hn : 0 < nMin) {eps : ℝ} (heps : 0 ≤ eps) {S_star S_star' : Finset (Fin N)}
    (hS : ∀ i ∈ S_star, i.1 < 4 * K) (hS' : ∀ i ∈ S_star', i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardDivAttr N K eps S_star i}
    {hv' : ∀ i, 0 ≤ hardDivAttr N K eps S_star' i} :
    klDiv (datasetMeasure (hardDivAttr N K eps S_star) hv
          (hardDatasetAssortments N K nMin hK hN hn))
        (datasetMeasure (hardDivAttr N K eps S_star') hv'
          (hardDatasetAssortments N K nMin hK hN hn)) ≤
      ENNReal.ofReal (20 * (K : ℝ) * (nMin : ℝ) * eps ^ 2) := by
  rw [klDiv_datasetMeasure_hardDataset_eq hK hN hn]
  have hsum : (∑ ℓ : Fin (4 * K),
      klDiv (mnlPMF (hardDivAttr N K eps S_star) hv (hardBlockAssortment N K hN ℓ)).toMeasure
        (mnlPMF (hardDivAttr N K eps S_star') hv' (hardBlockAssortment N K hN ℓ)).toMeasure) ≤
      (4 * K : ℕ) • ENNReal.ofReal (5 * eps ^ 2) := by
    calc (∑ ℓ : Fin (4 * K), _)
        ≤ ∑ _ℓ : Fin (4 * K), ENNReal.ofReal (5 * eps ^ 2) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ (klDiv_hardDiv_le hN heps hS hS' ℓ).trans ?_
          exact ENNReal.ofReal_le_ofReal (by split_ifs <;> first | exact le_rfl | positivity)
      _ = (4 * K : ℕ) • ENNReal.ofReal (5 * eps ^ 2) := by simp
  refine (mul_le_mul_of_nonneg_left hsum (by simp)).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast nMin, ← ENNReal.ofReal_natCast (4 * K),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  ring_nf
  exact le_rfl

theorem klDiv_datasetMeasure_hardUni_le {N K nMin : ℕ} (hK : 0 < K) (hN : 5 * K ≤ N)
    (hn : 0 < nMin) {eps' : ℝ} (heps : 0 ≤ eps') {S_star S_star' : Finset (Fin N)}
    (hS : ∀ i ∈ S_star, i.1 < 4 * K) (hS' : ∀ i ∈ S_star', i.1 < 4 * K)
    {hv : ∀ i, 0 ≤ hardUniAttr N K eps' S_star i}
    {hv' : ∀ i, 0 ≤ hardUniAttr N K eps' S_star' i} :
    klDiv (datasetMeasure (hardUniAttr N K eps' S_star) hv
          (hardDatasetAssortments N K nMin hK hN hn))
        (datasetMeasure (hardUniAttr N K eps' S_star') hv'
          (hardDatasetAssortments N K nMin hK hN hn)) ≤
      ENNReal.ofReal (20 * (K : ℝ) ^ 2 * (nMin : ℝ) * eps' ^ 2) := by
  rw [klDiv_datasetMeasure_hardDataset_eq hK hN hn]
  have hsum : (∑ ℓ : Fin (4 * K),
      klDiv (mnlPMF (hardUniAttr N K eps' S_star) hv (hardBlockAssortment N K hN ℓ)).toMeasure
        (mnlPMF (hardUniAttr N K eps' S_star') hv' (hardBlockAssortment N K hN ℓ)).toMeasure) ≤
      (4 * K : ℕ) • ENNReal.ofReal (5 * (K : ℝ) * eps' ^ 2) := by
    calc (∑ ℓ : Fin (4 * K), _)
        ≤ ∑ _ℓ : Fin (4 * K), ENNReal.ofReal (5 * (K : ℝ) * eps' ^ 2) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ (klDiv_hardUni_le hN heps hS hS' ℓ).trans ?_
          exact ENNReal.ofReal_le_ofReal (by split_ifs <;> first | exact le_rfl | positivity)
      _ = (4 * K : ℕ) • ENNReal.ofReal (5 * (K : ℝ) * eps' ^ 2) := by simp
  refine (mul_le_mul_of_nonneg_left hsum (by simp)).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast nMin, ← ENNReal.ofReal_natCast (4 * K),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  ring_nf
  exact le_rfl

end KLBounds

section FanoAndMinimax

/-- Finite Fano minimax lower bound (`lem-fano`, Lemma D.8, Appendix D): for any `M ≥ 2` probability
measures `ν : Fin M → Measure X` on a finite space `X` with finite pairwise KL divergences and
any `2 * δ`-separated points `θ : Fin M → Θ` under a nonnegative symmetric triangle-inequality
loss `ρ`, every estimator `π : X → Θ` satisfies the Fano lower bound. -/
theorem fano_finite_lower_bound {X Θ : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {M : ℕ} (hM : 2 ≤ M)
    {ν : Fin M → Measure X} [∀ k, IsProbabilityMeasure (ν k)]
    {θ : Fin M → Θ} {ρ : Θ → Θ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hnonneg : ∀ x y, 0 ≤ ρ x y) (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ ρ (θ j) (θ k))
    (hkl : ∀ j k : Fin M, klDiv (ν j) (ν k) ≠ ⊤)
    (π : X → Θ) :
    δ * (1 - ((∑ j : Fin M, ∑ k : Fin M, (klDiv (ν j) (ν k)).toReal) / (M : ℝ) ^ 2 +
      Real.log 2) / Real.log (M : ℝ)) ≤
      ⨆ k : Fin M, ∑ x : X, (ν k {x}).toReal * ρ (π x) (θ k) := by
  let _ : MeasurableSpace Θ := ⊤
  let ρ' : Θ → Θ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (ρ x y)
  have hsymm' : ∀ x y, ρ' x y = ρ' y x := fun x y ↦ by simp only [ρ', hsymm x y]
  have htri' : ∀ x y z, ρ' x z ≤ ρ' x y + ρ' y z := fun x y z ↦ by
    simp only [ρ']
    rw [← ENNReal.ofReal_add (hnonneg x y) (hnonneg y z)]
    exact ENNReal.ofReal_le_ofReal (htri x y z)
  have hmeas' : ∀ k, Measurable fun y ↦ ρ' (θ k) y := fun _ _ _ ↦ trivial
  have hsep' : ∀ j k, j ≠ k → ENNReal.ofReal (2 * δ) ≤ ρ' (θ j) (θ k) :=
    fun j k hjk ↦ ENNReal.ofReal_le_ofReal (hsep j k hjk)
  have hπ : Measurable π := fun s _ ↦ (Set.toFinite (π ⁻¹' s)).measurableSet
  have hfano := ProbabilityTheory.fano_fin_pairwise_avg_klDiv_kernel_max_erisk_ge hM hsymm' htri'
    hmeas' (mul_nonneg (by norm_num) hδ) hsep' hkl (ProbabilityTheory.Kernel.deterministic π hπ)
  have hdiv2 : (2 * δ) / 2 = δ := by ring
  rw [hdiv2] at hfano
  let risk : Fin M → ℝ := fun k ↦ ∑ x : X, (ν k {x}).toReal * ρ (π x) (θ k)
  have hrisk_eq : ∀ k : Fin M,
      ∫⁻ x, (∫⁻ y, ρ' (θ k) y ∂(ProbabilityTheory.Kernel.deterministic π hπ x)) ∂(ν k) =
        ENNReal.ofReal (risk k) := fun k ↦ by
    have hdet : (fun x ↦ ∫⁻ y, ρ' (θ k) y ∂(ProbabilityTheory.Kernel.deterministic π hπ x)) =
        fun x ↦ ρ' (θ k) (π x) := funext fun x ↦ by
      rw [ProbabilityTheory.Kernel.deterministic_apply, lintegral_dirac' _ (hmeas' k)]
    rw [hdet, lintegral_fintype]
    simp only [ρ', hsymm (θ k)]
    have hterm : ∀ x : X, ENNReal.ofReal (ρ (π x) (θ k)) * ν k {x} =
        ENNReal.ofReal ((ν k {x}).toReal * ρ (π x) (θ k)) := fun x ↦ by
      conv_lhs => rw [mul_comm, ← ENNReal.ofReal_toReal (measure_ne_top (ν k) {x})]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    simp only [hterm, risk]
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hnonneg _ _)]
  simp only [hrisk_eq] at hfano
  have hbdd : BddAbove (Set.range risk) := Set.Finite.bddAbove (Set.finite_range risk)
  have hsup_le : (⨆ k : Fin M, ENNReal.ofReal (risk k)) ≤ ENNReal.ofReal (⨆ k : Fin M, risk k) :=
    iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd k)
  have hsup_nn : 0 ≤ ⨆ k : Fin M, risk k := by
    have hk0 : Fin M := ⟨0, by omega⟩
    exact le_trans (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hnonneg _ _))
      (le_ciSup hbdd hk0)
  have hbound : δ * max (1 - ((∑ j : Fin M, ∑ k : Fin M, (klDiv (ν j) (ν k)).toReal) /
      (M : ℝ) ^ 2 + Real.log 2) / Real.log (M : ℝ)) 0 ≤ ⨆ k : Fin M, risk k :=
    (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp (hfano.trans hsup_le)
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hδ) hbound

/-- Finite Fano minimax lower bound for PMF-indexed distributions (`lem-fano`). -/
theorem fano_pmf_lower_bound {X Θ : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {M : ℕ} (hM : 2 ≤ M)
    {P : Fin M → PMF X} {θ : Fin M → Θ} {ρ : Θ → Θ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hnonneg : ∀ x y, 0 ≤ ρ x y) (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ ρ (θ j) (θ k))
    (hkl : ∀ j k : Fin M, klDiv (P j).toMeasure (P k).toMeasure ≠ ⊤)
    (π : X → Θ) :
    δ * (1 - ((∑ j : Fin M, ∑ k : Fin M,
        (klDiv (P j).toMeasure (P k).toMeasure).toReal) / (M : ℝ) ^ 2 +
      Real.log 2) / Real.log (M : ℝ)) ≤
      ⨆ k : Fin M, ∑ x : X, (P k x).toReal * ρ (π x) (θ k) := by
  have hres := fano_finite_lower_bound hM (ν := fun k ↦ (P k).toMeasure) hδ hnonneg hsymm htri
    hsep hkl π
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hres

private lemma finite_fano_minimax_helper {X Θ : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {M : ℕ} (hM : 2 ≤ M)
    {ν : Fin M → Measure X} [∀ k, IsProbabilityMeasure (ν k)]
    {θ : Fin M → Θ} {ρ : Θ → Θ → ℝ} {δ B : ℝ} (hδ : 0 ≤ δ)
    (hnonneg : ∀ x y, 0 ≤ ρ x y) (hsymm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ ρ (θ j) (θ k))
    (hkl : ∀ j k : Fin M, klDiv (ν j) (ν k) ≤ ENNReal.ofReal B)
    (hB : 0 ≤ B)
    (hlog : Real.log 2 / Real.log (M : ℝ) + B / Real.log (M : ℝ) ≤ 3 / 4)
    (π : X → Θ) :
    ∃ k : Fin M, δ / 4 ≤ ∑ x : X, (ν k {x}).toReal * ρ (π x) (θ k) := by
  have hkl_ne_top : ∀ j k, klDiv (ν j) (ν k) ≠ ⊤ := fun j k ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl j k)
  have hfano := fano_finite_lower_bound hM hδ hnonneg hsymm htri hsep hkl_ne_top π
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have havg : (∑ j : Fin M, ∑ k : Fin M, (klDiv (ν j) (ν k)).toReal) / (M : ℝ) ^ 2 ≤ B := by
    have hsum_le : ∑ j : Fin M, ∑ k : Fin M, (klDiv (ν j) (ν k)).toReal ≤ (M : ℝ) ^ 2 * B := by
      calc ∑ j : Fin M, ∑ k : Fin M, (klDiv (ν j) (ν k)).toReal
          ≤ ∑ _j : Fin M, ∑ _k : Fin M, B :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
              ENNReal.toReal_le_of_le_ofReal hB (hkl j k)
        _ = (M : ℝ) ^ 2 * B := by simp [sq]; ring
    exact (div_le_iff₀ (sq_pos_of_pos hMpos)).mpr (by linarith)
  have hfac : 1 / 4 ≤ 1 - ((∑ j : Fin M, ∑ k : Fin M, (klDiv (ν j) (ν k)).toReal) /
      (M : ℝ) ^ 2 + Real.log 2) / Real.log (M : ℝ) := by
    have hdiv_le : ((∑ j : Fin M, ∑ k : Fin M, (klDiv (ν j) (ν k)).toReal) / (M : ℝ) ^ 2 +
        Real.log 2) / Real.log (M : ℝ) ≤ (B + Real.log 2) / Real.log (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hlogM_pos.le
    have hsum_frac : (B + Real.log 2) / Real.log (M : ℝ) =
        Real.log 2 / Real.log (M : ℝ) + B / Real.log (M : ℝ) := by ring
    linarith
  have hsup : δ / 4 ≤ ⨆ k : Fin M, ∑ x : X, (ν k {x}).toReal * ρ (π x) (θ k) :=
    le_trans (by linarith [mul_le_mul_of_nonneg_left hfac hδ]) hfano
  let _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let risk : Fin M → ℝ := fun k ↦ ∑ x : X, (ν k {x}).toReal * ρ (π x) (θ k)
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ risk
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact ⟨k₀, le_trans hsup (ciSup_le fun k ↦ hk₀ k (Finset.mem_univ k))⟩

private lemma minimax_symmDiff_of_packing_core {N K nMin : ℕ}
    (hK : packingMinK ≤ K) (hN : 5 * K ≤ N) (hn : 0 < nMin)
    {ℱ : Finset (Finset (Fin N))}
    (hℱ_sep : ∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → K / 2 < symmDiffCard S T)
    (hℱ_log : packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ))
    (attr : Finset (Fin N) → Fin N → ℝ)
    (hattr_nn : ∀ S i, 0 ≤ attr S i)
    (hkl_bound : ∀ S ∈ ℱ, ∀ S' ∈ ℱ,
      klDiv (datasetMeasure (attr S) (hattr_nn S)
          (hardDatasetAssortments N K nMin (lt_of_lt_of_le one_le_packingMinK hK) hN hn))
        (datasetMeasure (attr S') (hattr_nn S')
          (hardDatasetAssortments N K nMin (lt_of_lt_of_le one_le_packingMinK hK) hN hn)) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) * (packingConst * (K : ℝ))))
    (π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N)) :
    ∃ S_star ∈ ℱ,
      (K : ℝ) / 32 ≤
        ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
          (datasetMeasure (attr S_star) (hattr_nn S_star)
              (hardDatasetAssortments N K nMin (lt_of_lt_of_le one_le_packingMinK hK)
                hN hn) {D}).toReal *
            (symmDiffCard S_star (π D) : ℝ) := by
  have hKpos : 0 < K := lt_of_lt_of_le one_le_packingMinK hK
  have h4 : 4 ≤ ℱ.card := card_packing_ge_four_of_ge hK hℱ_log
  have hM : 2 ≤ ℱ.card := by omega
  let e : Fin ℱ.card ≃ ↥ℱ := (Finset.equivFin ℱ).symm
  let θ : Fin ℱ.card → Finset (Fin N) := fun k ↦ (e k).1
  let S_seq := hardDatasetAssortments N K nMin hKpos hN hn
  let ν : Fin ℱ.card → Measure (Fin (4 * K * nMin) → Fin (N + 1)) :=
    fun k ↦ datasetMeasure (attr (θ k)) (hattr_nn (θ k)) S_seq
  let ρ : Finset (Fin N) → Finset (Fin N) → ℝ := fun A B ↦ (symmDiffCard A B : ℝ)
  have hnonneg : ∀ A B, 0 ≤ ρ A B := fun _ _ ↦ Nat.cast_nonneg _
  have hsymm : ∀ A B, ρ A B = ρ B A := fun A B ↦ by simp only [ρ, symmDiffCard_comm]
  have htri : ∀ A B C, ρ A C ≤ ρ A B + ρ B C := fun A B C ↦ by
    dsimp only [ρ]; exact_mod_cast symmDiffCard_triangle A B C
  have hsep : ∀ j k : Fin ℱ.card, j ≠ k → 2 * ((K : ℝ) / 8) ≤ ρ (θ j) (θ k) := by
    intro j k hjk
    have hθ : θ j ≠ θ k := fun h ↦ hjk (e.injective (Subtype.ext h))
    have hlt : K / 2 < symmDiffCard (θ j) (θ k) :=
      hℱ_sep (θ j) (e j).2 (θ k) (e k).2 hθ
    have hnat : K < 2 * symmDiffCard (θ j) (θ k) := by omega
    have hreal : (K : ℝ) / 2 < ρ (θ j) (θ k) := by
      have : (K : ℝ) < 2 * ρ (θ j) (θ k) := by dsimp only [ρ]; exact_mod_cast hnat
      linarith
    linarith
  have hB_nn : 0 ≤ (1 / 4 : ℝ) * (packingConst * (K : ℝ)) :=
    mul_nonneg (by norm_num) (mul_nonneg packingConst_pos.le (Nat.cast_nonneg _))
  have hkl : ∀ j k : Fin ℱ.card,
      klDiv (ν j) (ν k) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (packingConst * (K : ℝ))) :=
    fun j k ↦ hkl_bound (θ j) (e j).2 (θ k) (e k).2
  have hlog2 : Real.log 2 / Real.log (ℱ.card : ℝ) +
      ((1 / 4 : ℝ) * (packingConst * (K : ℝ))) / Real.log (ℱ.card : ℝ) ≤ 3 / 4 := by
    have h2log : 2 * Real.log 2 ≤ Real.log (ℱ.card : ℝ) :=
      le_trans (two_mul_log_two_le_packingConst_mul hK) hℱ_log
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogM_pos : 0 < Real.log (ℱ.card : ℝ) := by linarith
    have h1 : Real.log 2 / Real.log (ℱ.card : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogM_pos]; linarith
    have h2 : ((1 / 4 : ℝ) * (packingConst * (K : ℝ))) / Real.log (ℱ.card : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hlogM_pos]; linarith
    linarith
  obtain ⟨k, hk⟩ := finite_fano_minimax_helper hM (δ := (K : ℝ) / 8)
    (by positivity) hnonneg hsymm htri hsep hkl hB_nn hlog2 π
  refine ⟨θ k, (e k).2, ?_⟩
  calc (K : ℝ) / 32 = ((K : ℝ) / 8) / 4 := by ring
    _ ≤ ∑ D, (ν k {D}).toReal * ρ (π D) (θ k) := hk
    _ = ∑ D, (ν k {D}).toReal * (symmDiffCard (θ k) (π D) : ℝ) := by
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [hsymm (π D) (θ k)]

/-- Minimax symmetric-difference lower bound 1 (`lem: minimax rate 1`, non-uniform class `𝒱`)
for any packing `ℱ` satisfying `lem-packing-number`. -/
theorem minimax_symmDiff_nonuniform_of_packing {N K nMin : ℕ}
    (hK : packingMinK ≤ K) (hN : 5 * K ≤ N) (hn : 0 < nMin)
    {ℱ : Finset (Finset (Fin N))}
    (hℱ_sub : ∀ S ∈ ℱ, ∀ i ∈ S, i.1 < 4 * K)
    (hℱ_sep : ∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → K / 2 < symmDiffCard S T)
    (hℱ_log : packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ))
    {eps : ℝ} (heps : eps = Real.sqrt (packingConst / (80 * (nMin : ℝ))))
    (π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N)) :
    ∃ S_star ∈ ℱ,
      (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * (K : ℝ) / (eps * Real.sqrt (nMin : ℝ)) ≤
        ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
          (datasetMeasure (hardDivAttr N K eps S_star)
              (hardDivAttr_nonneg (heps ▸ Real.sqrt_nonneg _) S_star)
              (hardDatasetAssortments N K nMin (lt_of_lt_of_le one_le_packingMinK hK)
                hN hn) {D}).toReal *
            (symmDiffCard S_star (π D) : ℝ) := by
  have hKpos : 0 < K := lt_of_lt_of_le one_le_packingMinK hK
  have heps_nn : 0 ≤ eps := heps ▸ Real.sqrt_nonneg _
  have hn_pos : (0 : ℝ) < nMin := Nat.cast_pos.mpr hn
  have hB_eq : 20 * (K : ℝ) * (nMin : ℝ) * eps ^ 2 =
      (1 / 4 : ℝ) * (packingConst * (K : ℝ)) := by
    rw [heps, Real.sq_sqrt (div_nonneg packingConst_pos.le (by positivity))]
    field_simp [hn_pos.ne']
    ring
  have hconst : (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * (K : ℝ) /
      (eps * Real.sqrt (nMin : ℝ)) = (K : ℝ) / 32 := by
    have hCpos : 0 < packingConst := packingConst_pos
    have heps_mul : eps * Real.sqrt (nMin : ℝ) = Real.sqrt (packingConst / 5) / 4 := by
      rw [heps, ← Real.sqrt_mul (div_nonneg hCpos.le (by positivity))]
      have harg : packingConst / (80 * (nMin : ℝ)) * (nMin : ℝ) =
          (packingConst / 5) / 16 := by
        field_simp [hn_pos.ne']; ring
      rw [harg, Real.sqrt_div (div_nonneg hCpos.le (by norm_num)),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [heps_mul]
    have hsq_pos : 0 < Real.sqrt (packingConst / 5) :=
      Real.sqrt_pos.mpr (div_pos hCpos (by norm_num))
    field_simp [hsq_pos.ne']
    ring
  rw [hconst]
  exact minimax_symmDiff_of_packing_core hK hN hn hℱ_sep hℱ_log (hardDivAttr N K eps)
    (hardDivAttr_nonneg heps_nn)
    (fun S hS S' hS' ↦ by
      rw [← hB_eq]
      exact klDiv_datasetMeasure_hardDiv_le hKpos hN hn heps_nn (hℱ_sub S hS) (hℱ_sub S' hS'))
    π

/-- Minimax symmetric-difference lower bound 1 (`lem: minimax rate 1`, existential `ℱ` and `sInf`
form). -/
theorem minimax_symmDiff_nonuniform {N K nMin : ℕ}
    (hK : packingMinK ≤ K) (hN : 5 * K ≤ N) (hn : 0 < nMin)
    {eps : ℝ} (heps : eps = Real.sqrt (packingConst / (80 * (nMin : ℝ)))) :
    ∃ ℱ : Finset (Finset (Fin N)),
      (∀ S ∈ ℱ, S.card = K) ∧
      (∀ S ∈ ℱ, ∀ i ∈ S, i.1 < 4 * K) ∧
      (∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → K / 2 < symmDiffCard S T) ∧
      4 ≤ ℱ.card ∧
      packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ) ∧
      (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * (K : ℝ) / (eps * Real.sqrt (nMin : ℝ)) ≤
        sInf {M : ℝ | ∃ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N),
          M = sSup ((fun S_star ↦
            ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardDivAttr N K eps S_star)
                  (hardDivAttr_nonneg (heps ▸ Real.sqrt_nonneg _) S_star)
                  (hardDatasetAssortments N K nMin (lt_of_lt_of_le one_le_packingMinK hK)
                    hN hn) {D}).toReal *
                (symmDiffCard S_star (π D) : ℝ)) '' (ℱ : Set (Finset (Fin N))))} := by
  have hKpos : 0 < K := lt_of_lt_of_le one_le_packingMinK hK
  obtain ⟨ℱ, hcard, hsub, hsep, _, hlog⟩ :=
    exists_sparse_packing (N := N) (K := K) hKpos (by omega)
  have h4 : 4 ≤ ℱ.card := card_packing_ge_four_of_ge hK hlog
  refine ⟨ℱ, hcard, hsub, hsep, h4, hlog, ?_⟩
  let risk : ((Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N)) →
      Finset (Fin N) → ℝ := fun π S_star ↦
    ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
      (datasetMeasure (hardDivAttr N K eps S_star)
          (hardDivAttr_nonneg (heps ▸ Real.sqrt_nonneg _) S_star)
          (hardDatasetAssortments N K nMin hKpos hN hn) {D}).toReal *
        (symmDiffCard S_star (π D) : ℝ)
  have hne : {M : ℝ | ∃ π, M = sSup (risk π '' (ℱ : Set (Finset (Fin N))))}.Nonempty :=
    ⟨sSup (risk (fun _ ↦ ∅) '' (ℱ : Set (Finset (Fin N)))), fun _ ↦ ∅, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨π, rfl⟩
  obtain ⟨S_star, hS_mem, hS_ge⟩ :=
    minimax_symmDiff_nonuniform_of_packing hK hN hn hsub hsep hlog heps π
  have hbdd : BddAbove (risk π '' (ℱ : Set (Finset (Fin N)))) :=
    (Set.Finite.image _ ℱ.finite_toSet).bddAbove
  exact le_trans hS_ge (le_csSup hbdd ⟨S_star, hS_mem, rfl⟩)

/-- Integral-form minimax symmetric-difference lower bound 1 (`lem: minimax rate 1`). -/
theorem minimax_symmDiff_nonuniform_integral {N K nMin : ℕ}
    (hK : packingMinK ≤ K) (hN : 5 * K ≤ N) (hn : 0 < nMin)
    {ℱ : Finset (Finset (Fin N))}
    (hℱ_sub : ∀ S ∈ ℱ, ∀ i ∈ S, i.1 < 4 * K)
    (hℱ_sep : ∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → K / 2 < symmDiffCard S T)
    (hℱ_log : packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ))
    {eps : ℝ} (heps : eps = Real.sqrt (packingConst / (80 * (nMin : ℝ))))
    (π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N)) :
    ∃ S_star ∈ ℱ,
      (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * (K : ℝ) / (eps * Real.sqrt (nMin : ℝ)) ≤
        ∫ D : Fin (4 * K * nMin) → Fin (N + 1), (symmDiffCard S_star (π D) : ℝ)
          ∂(datasetMeasure (hardDivAttr N K eps S_star)
              (hardDivAttr_nonneg (heps ▸ Real.sqrt_nonneg _) S_star)
              (hardDatasetAssortments N K nMin (lt_of_lt_of_le one_le_packingMinK hK)
                hN hn)) := by
  obtain ⟨S_star, hS_mem, hge⟩ :=
    minimax_symmDiff_nonuniform_of_packing hK hN hn hℱ_sub hℱ_sep hℱ_log heps π
  refine ⟨S_star, hS_mem, ?_⟩
  rw [integral_fintype Integrable.of_finite]
  simpa [Measure.real_def, smul_eq_mul] using hge

/-- Minimax symmetric-difference lower bound 2 (`lem: minimax rate 2`, uniform class `𝒱_uni`)
for any packing `ℱ` satisfying `lem-packing-number`. -/
theorem minimax_symmDiff_uniform_of_packing {N K nMin : ℕ}
    (hK : packingMinK ≤ K) (hN : 5 * K ≤ N) (hn : 0 < nMin)
    {ℱ : Finset (Finset (Fin N))}
    (hℱ_sub : ∀ S ∈ ℱ, ∀ i ∈ S, i.1 < 4 * K)
    (hℱ_sep : ∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → K / 2 < symmDiffCard S T)
    (hℱ_log : packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ))
    {eps' : ℝ} (heps : eps' = Real.sqrt (packingConst / (80 * (K : ℝ) * (nMin : ℝ))))
    (π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N)) :
    ∃ S_star ∈ ℱ,
      (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * Real.sqrt (K : ℝ) /
          (eps' * Real.sqrt (nMin : ℝ)) ≤
        ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
          (datasetMeasure (hardUniAttr N K eps' S_star)
              (hardUniAttr_nonneg (heps ▸ Real.sqrt_nonneg _) S_star)
              (hardDatasetAssortments N K nMin (lt_of_lt_of_le one_le_packingMinK hK)
                hN hn) {D}).toReal *
            (symmDiffCard S_star (π D) : ℝ) := by
  have hKpos : 0 < K := lt_of_lt_of_le one_le_packingMinK hK
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  have heps_nn : 0 ≤ eps' := heps ▸ Real.sqrt_nonneg _
  have hn_pos : (0 : ℝ) < nMin := Nat.cast_pos.mpr hn
  have hB_eq : 20 * (K : ℝ) ^ 2 * (nMin : ℝ) * eps' ^ 2 =
      (1 / 4 : ℝ) * (packingConst * (K : ℝ)) := by
    rw [heps, Real.sq_sqrt (div_nonneg packingConst_pos.le (by positivity))]
    field_simp [hK_real_pos.ne', hn_pos.ne']
    ring
  have hconst : (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * Real.sqrt (K : ℝ) /
      (eps' * Real.sqrt (nMin : ℝ)) = (K : ℝ) / 32 := by
    have hCpos : 0 < packingConst := packingConst_pos
    have heps_mul : eps' * Real.sqrt (nMin : ℝ) =
        Real.sqrt (packingConst / 5) / (4 * Real.sqrt (K : ℝ)) := by
      rw [heps, ← Real.sqrt_mul (div_nonneg hCpos.le (by positivity))]
      have harg : packingConst / (80 * (K : ℝ) * (nMin : ℝ)) * (nMin : ℝ) =
          (packingConst / 5) / (16 * (K : ℝ)) := by
        field_simp [hK_real_pos.ne', hn_pos.ne']; ring
      rw [harg, Real.sqrt_div (div_nonneg hCpos.le (by norm_num)),
        Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [heps_mul]
    have hsq_pos : 0 < Real.sqrt (packingConst / 5) :=
      Real.sqrt_pos.mpr (div_pos hCpos (by norm_num))
    have hsqK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_real_pos
    calc (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * Real.sqrt (K : ℝ) /
          (Real.sqrt (packingConst / 5) / (4 * Real.sqrt (K : ℝ)))
        = (4 / 128) * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) := by
          field_simp [hsq_pos.ne', hsqK_pos.ne']
      _ = (K : ℝ) / 32 := by rw [Real.mul_self_sqrt hK_real_pos.le]; ring
  rw [hconst]
  exact minimax_symmDiff_of_packing_core hK hN hn hℱ_sep hℱ_log (hardUniAttr N K eps')
    (hardUniAttr_nonneg heps_nn)
    (fun S hS S' hS' ↦ by
      rw [← hB_eq]
      exact klDiv_datasetMeasure_hardUni_le hKpos hN hn heps_nn (hℱ_sub S hS) (hℱ_sub S' hS'))
    π

/-- Minimax symmetric-difference lower bound 2 (`lem: minimax rate 2`, existential `ℱ` and `sInf`
form). -/
theorem minimax_symmDiff_uniform {N K nMin : ℕ}
    (hK : packingMinK ≤ K) (hN : 5 * K ≤ N) (hn : 0 < nMin)
    {eps' : ℝ} (heps : eps' = Real.sqrt (packingConst / (80 * (K : ℝ) * (nMin : ℝ)))) :
    ∃ ℱ : Finset (Finset (Fin N)),
      (∀ S ∈ ℱ, S.card = K) ∧
      (∀ S ∈ ℱ, ∀ i ∈ S, i.1 < 4 * K) ∧
      (∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → K / 2 < symmDiffCard S T) ∧
      4 ≤ ℱ.card ∧
      packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ) ∧
      (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * Real.sqrt (K : ℝ) /
          (eps' * Real.sqrt (nMin : ℝ)) ≤
        sInf {M : ℝ | ∃ π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N),
          M = sSup ((fun S_star ↦
            ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
              (datasetMeasure (hardUniAttr N K eps' S_star)
                  (hardUniAttr_nonneg (heps ▸ Real.sqrt_nonneg _) S_star)
                  (hardDatasetAssortments N K nMin (lt_of_lt_of_le one_le_packingMinK hK)
                    hN hn) {D}).toReal *
                (symmDiffCard S_star (π D) : ℝ)) '' (ℱ : Set (Finset (Fin N))))} := by
  have hKpos : 0 < K := lt_of_lt_of_le one_le_packingMinK hK
  obtain ⟨ℱ, hcard, hsub, hsep, _, hlog⟩ :=
    exists_sparse_packing (N := N) (K := K) hKpos (by omega)
  have h4 : 4 ≤ ℱ.card := card_packing_ge_four_of_ge hK hlog
  refine ⟨ℱ, hcard, hsub, hsep, h4, hlog, ?_⟩
  let risk : ((Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N)) →
      Finset (Fin N) → ℝ := fun π S_star ↦
    ∑ D : Fin (4 * K * nMin) → Fin (N + 1),
      (datasetMeasure (hardUniAttr N K eps' S_star)
          (hardUniAttr_nonneg (heps ▸ Real.sqrt_nonneg _) S_star)
          (hardDatasetAssortments N K nMin hKpos hN hn) {D}).toReal *
        (symmDiffCard S_star (π D) : ℝ)
  have hne : {M : ℝ | ∃ π, M = sSup (risk π '' (ℱ : Set (Finset (Fin N))))}.Nonempty :=
    ⟨sSup (risk (fun _ ↦ ∅) '' (ℱ : Set (Finset (Fin N)))), fun _ ↦ ∅, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨π, rfl⟩
  obtain ⟨S_star, hS_mem, hS_ge⟩ :=
    minimax_symmDiff_uniform_of_packing hK hN hn hsub hsep hlog heps π
  have hbdd : BddAbove (risk π '' (ℱ : Set (Finset (Fin N)))) :=
    (Set.Finite.image _ ℱ.finite_toSet).bddAbove
  exact le_trans hS_ge (le_csSup hbdd ⟨S_star, hS_mem, rfl⟩)

/-- Integral-form minimax symmetric-difference lower bound 2 (`lem: minimax rate 2`). -/
theorem minimax_symmDiff_uniform_integral {N K nMin : ℕ}
    (hK : packingMinK ≤ K) (hN : 5 * K ≤ N) (hn : 0 < nMin)
    {ℱ : Finset (Finset (Fin N))}
    (hℱ_sub : ∀ S ∈ ℱ, ∀ i ∈ S, i.1 < 4 * K)
    (hℱ_sep : ∀ S ∈ ℱ, ∀ T ∈ ℱ, S ≠ T → K / 2 < symmDiffCard S T)
    (hℱ_log : packingConst * (K : ℝ) ≤ Real.log (ℱ.card : ℝ))
    {eps' : ℝ} (heps : eps' = Real.sqrt (packingConst / (80 * (K : ℝ) * (nMin : ℝ))))
    (π : (Fin (4 * K * nMin) → Fin (N + 1)) → Finset (Fin N)) :
    ∃ S_star ∈ ℱ,
      (1 / 128 : ℝ) * Real.sqrt (packingConst / 5) * Real.sqrt (K : ℝ) /
          (eps' * Real.sqrt (nMin : ℝ)) ≤
        ∫ D : Fin (4 * K * nMin) → Fin (N + 1), (symmDiffCard S_star (π D) : ℝ)
          ∂(datasetMeasure (hardUniAttr N K eps' S_star)
              (hardUniAttr_nonneg (heps ▸ Real.sqrt_nonneg _) S_star)
              (hardDatasetAssortments N K nMin (lt_of_lt_of_le one_le_packingMinK hK)
                hN hn)) := by
  obtain ⟨S_star, hS_mem, hge⟩ :=
    minimax_symmDiff_uniform_of_packing hK hN hn hℱ_sub hℱ_sep hℱ_log heps π
  refine ⟨S_star, hS_mem, ?_⟩
  rw [integral_fintype Integrable.of_finite]
  simpa [Measure.real_def, smul_eq_mul] using hge

end FanoAndMinimax

end Papers.arxiv_2602_10696
