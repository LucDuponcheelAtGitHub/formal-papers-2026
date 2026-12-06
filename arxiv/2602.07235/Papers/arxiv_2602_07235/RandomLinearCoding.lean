module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Sajani Vithana, Carol Xuan
   Long, Oliver Kosut, Lalitha Sankar, Flavio P. Calmon, "ArcMark: Distortion-Free Multi-Byte
   LLM Watermark via Optimal Transport", arXiv:2602.07235 (v2),
   https://arxiv.org/abs/2602.07235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2602_07235.ArcMarkScheme

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Random Linear Coding Capacity Achievability over `ZMod p`

Formalizes random linear coding (Eq. (2), `mydraft.tex:291-293, 945`) over
`ZMod p` for `k`-bit messages `Fin k → ZMod 2` (identified with `Fin (2 ^ k)` via
`finPowTwoEquivBitVec k`) and uniform generator matrices `G : Matrix (Fin k) (Fin n) (ZMod p)`,
establishing Polyanskiy–Wu Theorem 18.13: every rate `0 ≤ R < I(U_p; W)` is achievable by random
linear codes with maximum-likelihood (ML) decoding.

- **Pairwise independence**: `uniformGeneratorPMF`, `map_arcMarkCodeword_uniformGeneratorPMF`,
  `map_pair_arcMarkCodeword_uniformGeneratorPMF` (over `ZMod p` for any `[NeZero p]`).
- **ML optimality & non-asymptotic bound**: `linearMLBlockCode`, `avgBlockError_le_of_isMLDecoder`,
  `avgBlockError_linearMLBlockCode_le`, `expected_avgBlockError_linearMLBlockCode_le`,
  `exists_generatorMatrix_avgBlockError_le`.
- **Asymptotic achievability**: `tendsto_expected_avgBlockError_linearMLBlockCode`,
  `exists_linearMLBlockCode_tendsto_zero`, `isAchievableAvgRate_of_lt_channelMutualInfo_uniform`.

Source discrepancies: none in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_07235

open InformationTheory
open scoped BigOperators ENNReal NNReal

section UniformGeneratorMatrix

/-- Uniform probability distribution over `k × n` generator matrices
`G : Matrix (Fin k) (Fin n) (ZMod p)`. -/
@[nolint defsWithUnderscore]
noncomputable def uniformGeneratorPMF (p k n : ℕ) [NeZero p] :
    PMF (Matrix (Fin k) (Fin n) (ZMod p)) :=
  PMF.uniformFintype (Matrix (Fin k) (Fin n) (ZMod p))

theorem uniformGeneratorPMF_def (p k n : ℕ) [NeZero p] :
    uniformGeneratorPMF p k n =
      PMF.uniformFintype (Matrix (Fin k) (Fin n) (ZMod p)) := by rfl

private lemma card_matrix_fin_zmod (p k n : ℕ) [NeZero p] :
    Fintype.card (Matrix (Fin k) (Fin n) (ZMod p)) = p ^ (k * n) := by
  rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]

@[simp]
theorem uniformGeneratorPMF_apply (p k n : ℕ) [NeZero p]
    (G : Matrix (Fin k) (Fin n) (ZMod p)) :
    uniformGeneratorPMF p k n G = ((p : ℝ≥0∞) ^ (k * n))⁻¹ := by
  rw [uniformGeneratorPMF_def, PMF.uniformFintype_apply, card_matrix_fin_zmod, Nat.cast_pow]

theorem toReal_uniformGeneratorPMF_apply (p k n : ℕ) [NeZero p]
    (G : Matrix (Fin k) (Fin n) (ZMod p)) :
    (uniformGeneratorPMF p k n G).toReal = ((p : ℝ) ^ (k * n))⁻¹ := by
  simp

end UniformGeneratorMatrix

section PairwiseIndependence

private lemma map_uniformFintype_of_equiv_prod {α β γ : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Finite γ] [Nonempty γ]
    (e : α ≃ β × γ) (f : α → β) (hf : ∀ b c, f (e.symm (b, c)) = b) :
    (PMF.uniformFintype α).map f = PMF.uniformFintype β := by
  classical
  let _ : Fintype γ := Fintype.ofFinite γ
  ext b
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, ← e.symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [PMF.uniformFintype_apply, hf, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card α : ℝ≥0∞) = (Fintype.card β : ℝ≥0∞) * (Fintype.card γ : ℝ≥0∞) := by
    have h := Fintype.card_congr e; rw [Fintype.card_prod] at h; exact_mod_cast h
  have hγ0 : (Fintype.card γ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
    ENNReal.mul_inv_cancel hγ0 (ENNReal.natCast_ne_top _), mul_one]

private lemma bind_map_prod_mk_uniformFintype (β : Type*) [Fintype β] [Nonempty β] :
    (PMF.uniformFintype β).bind (fun x₁ ↦ (PMF.uniformFintype β).map (Prod.mk x₁)) =
      PMF.uniformFintype (β × β) := by
  classical
  ext ⟨x₁, x₂⟩
  rw [PMF.bind_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_prod]
  have hmap : ∀ a : β, ((PMF.uniformFintype β).map (Prod.mk a)) (x₁, x₂) =
      if x₁ = a then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := fun a ↦ by
    rw [PMF.map_apply, tsum_fintype]
    by_cases ha : x₁ = a
    · subst ha
      rw [Finset.sum_eq_single x₂ (fun b _ hb ↦ by simp [hb.symm])
        (fun h ↦ absurd (Finset.mem_univ x₂) h)]
      simp [PMF.uniformFintype_apply]
    · simp [ha]
  simp_rw [hmap, PMF.uniformFintype_apply]
  rw [Finset.sum_eq_single x₁ (fun a _ ha ↦ by simp [ha.symm])
    (fun h ↦ absurd (Finset.mem_univ x₁) h)]
  simp [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma zmod_two_val_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x.val = 1 := by
  rcases zmod_two_eq_zero_or_one x with h0 | rfl <;> [exact absurd h0 hx; rfl]

private lemma exists_coord_eq_one_of_ne_zero {k : ℕ} {b : Fin k → ZMod 2} (hb : b ≠ 0) :
    ∃ j : Fin k, b j = 1 := by
  by_contra hno; push Not at hno; apply hb; ext j
  rcases zmod_two_eq_zero_or_one (b j) with h0 | h1 <;> [exact h0; exact absurd h1 (hno j)]

private lemma sum_eq_add_sum_ne {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (a₀ : α) (f : α → M) :
    ∑ a : α, f a = f a₀ + ∑ a : {a : α // a ≠ a₀}, f a.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
  congr 1
  exact (Finset.sum_coe_sort (Finset.univ.erase a₀) f).symm.trans
    (Finset.sum_equiv (Equiv.subtypeEquivRight fun a ↦ by simp)
      (fun _ ↦ by simp) (fun _ _ ↦ rfl))

private lemma sum_eq_add_add_sum_ne_two {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] {a₁ a₂ : α} (hne : a₁ ≠ a₂) (f : α → M) :
    ∑ a : α, f a = f a₁ + f a₂ + ∑ a : {a : α // a ≠ a₁ ∧ a ≠ a₂}, f a.1 := by
  rw [sum_eq_add_sum_ne a₁ f,
    sum_eq_add_sum_ne (⟨a₂, hne.symm⟩ : {a : α // a ≠ a₁}) (fun a ↦ f a.1), ← add_assoc]
  congr 1
  exact Fintype.sum_equiv
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

private noncomputable def singleRowCodewordEquiv {p k n : ℕ}
    (b : Fin k → ZMod 2) (j₀ : Fin k) (hb : b j₀ ≠ 0) :
    Matrix (Fin k) (Fin n) (ZMod p) ≃
      (Fin n → ZMod p) × ({j : Fin k // j ≠ j₀} → (Fin n → ZMod p)) where
  toFun G := (arcMarkCodeword G b, fun j t ↦ G j.1 t)
  invFun q := Matrix.of fun j t ↦
    if hj : j = j₀ then q.1 t - ∑ i : {i : Fin k // i ≠ j₀}, ((b i.1).val : ZMod p) * q.2 i t
    else q.2 ⟨j, hj⟩ t
  left_inv G := by
    ext j t; dsimp only [Matrix.of_apply]
    by_cases hj : j = j₀
    · subst hj
      rw [dite_eq_left rfl, arcMarkCodeword_apply,
        sum_eq_add_sum_ne j (fun i ↦ ((b i).val : ZMod p) * G i t),
        zmod_two_val_eq_one_of_ne_zero hb, Nat.cast_one, one_mul, add_sub_cancel_right]
    · rw [dite_eq_right hj]
  right_inv q := by
    rcases q with ⟨x, R⟩
    let G' : Matrix (Fin k) (Fin n) (ZMod p) := Matrix.of fun j t ↦
      if hj : j = j₀ then x t - ∑ i : {i : Fin k // i ≠ j₀}, ((b i.1).val : ZMod p) * R i t
      else R ⟨j, hj⟩ t
    ext1
    · ext t; change arcMarkCodeword G' b t = x t
      rw [arcMarkCodeword_apply, sum_eq_add_sum_ne j₀]
      have hr : (∑ i : {i : Fin k // i ≠ j₀}, ((b i.1).val : ZMod p) * G' i.1 t) =
          ∑ i : {i : Fin k // i ≠ j₀}, ((b i.1).val : ZMod p) * R i t :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [G', Matrix.of_apply, dite_eq_right i.2]
      rw [hr, zmod_two_val_eq_one_of_ne_zero hb, Nat.cast_one, one_mul]
      dsimp only [G']; rw [Matrix.of_apply, dite_eq_left rfl, sub_add_cancel]
    · ext j t; simp [j.2]

/-- Marginal uniformity of nonzero codewords: for every nonzero `m : Fin (2 ^ k)`, the random
codeword `arcMarkCodeword G (finPowTwoEquivBitVec k m)` is uniformly distributed on
`Fin n → ZMod p`. -/
theorem map_arcMarkCodeword_uniformGeneratorPMF {p k n : ℕ} [NeZero p]
    {m : Fin (2 ^ k)} (hm : m ≠ 0) :
    (uniformGeneratorPMF p k n).map (fun G ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m)) =
      PMF.uniformFintype (Fin n → ZMod p) := by
  let b : Fin k → ZMod 2 := finPowTwoEquivBitVec k m
  have hb0 : b ≠ 0 := fun h ↦ hm ((finPowTwoEquivBitVec k).injective (by simpa [b] using h))
  obtain ⟨j₀, hj₀⟩ := exists_coord_eq_one_of_ne_zero hb0
  let e := singleRowCodewordEquiv (p := p) (n := n) b j₀ (by simp [hj₀])
  rw [uniformGeneratorPMF_def]
  exact map_uniformFintype_of_equiv_prod e _ fun x R ↦ by
    dsimp [e, singleRowCodewordEquiv]; exact congrArg Prod.fst (e.right_inv (x, R))

private noncomputable def twoRowCodewordEquivOfPivot {p k n : ℕ}
    (a b : Fin k → ZMod 2) {j₁ j₂ : Fin k} (hne : j₁ ≠ j₂)
    (ha1 : a j₁ = 1) (hb1 : b j₁ = 0) (hb2 : b j₂ = 1) :
    Matrix (Fin k) (Fin n) (ZMod p) ≃
      ((Fin n → ZMod p) × (Fin n → ZMod p)) ×
        ({j : Fin k // j ≠ j₁ ∧ j ≠ j₂} → (Fin n → ZMod p)) where
  toFun G := ((arcMarkCodeword G a, arcMarkCodeword G b), fun j t ↦ G j.1 t)
  invFun q := Matrix.of fun j t ↦
    let row2 : ZMod p :=
      q.1.2 t - ∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((b i.1).val : ZMod p) * q.2 i t
    if h1 : j = j₁ then q.1.1 t - ((a j₂).val : ZMod p) * row2 -
      ∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((a i.1).val : ZMod p) * q.2 i t
    else if h2 : j = j₂ then row2 else q.2 ⟨j, h1, h2⟩ t
  left_inv G := by
    ext j t; dsimp only [Matrix.of_apply]
    have ha1v : ((a j₁).val : ZMod p) = 1 := by rw [ha1, ZMod.val_one, Nat.cast_one]
    have hb1v : ((b j₁).val : ZMod p) = 0 := by rw [hb1, ZMod.val_zero, Nat.cast_zero]
    have hb2v : ((b j₂).val : ZMod p) = 1 := by rw [hb2, ZMod.val_one, Nat.cast_one]
    have hrow2 : arcMarkCodeword G b t -
        ∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((b i.1).val : ZMod p) * G i.1 t = G j₂ t := by
      rw [arcMarkCodeword_apply, sum_eq_add_add_sum_ne_two hne, hb1v, hb2v, zero_mul, one_mul,
        zero_add, add_sub_cancel_right]
    by_cases h1 : j = j₁
    · subst h1
      rw [dite_eq_left rfl, hrow2, arcMarkCodeword_apply, sum_eq_add_add_sum_ne_two hne,
        ha1v, one_mul]; abel
    · by_cases h2 : j = j₂
      · subst h2; rw [dite_eq_right h1, dite_eq_left rfl, hrow2]
      · rw [dite_eq_right h1, dite_eq_right h2]
  right_inv q := by
    rcases q with ⟨⟨x₁, x₂⟩, R⟩
    have ha1v : ((a j₁).val : ZMod p) = 1 := by rw [ha1, ZMod.val_one, Nat.cast_one]
    have hb1v : ((b j₁).val : ZMod p) = 0 := by rw [hb1, ZMod.val_zero, Nat.cast_zero]
    have hb2v : ((b j₂).val : ZMod p) = 1 := by rw [hb2, ZMod.val_one, Nat.cast_one]
    let row2 : Fin n → ZMod p :=
      fun t ↦ x₂ t - ∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((b i.1).val : ZMod p) * R i t
    let G' : Matrix (Fin k) (Fin n) (ZMod p) := Matrix.of fun j t ↦
      if h1 : j = j₁ then x₁ t - ((a j₂).val : ZMod p) * row2 t -
        ∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((a i.1).val : ZMod p) * R i t
      else if h2 : j = j₂ then row2 t else R ⟨j, h1, h2⟩ t
    have hG'1 : ∀ t, G' j₁ t = x₁ t - ((a j₂).val : ZMod p) * row2 t -
        ∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((a i.1).val : ZMod p) * R i t := fun t ↦ by
      dsimp only [G']; rw [Matrix.of_apply, dite_eq_left rfl]
    have hG'2 : ∀ t, G' j₂ t = row2 t := fun t ↦ by
      dsimp only [G']; rw [Matrix.of_apply, dite_eq_right hne.symm, dite_eq_left rfl]
    have hG'r : ∀ (i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}) t, G' i.1 t = R i t := fun i t ↦ by
      simp only [G', Matrix.of_apply, dite_eq_right i.2.1, dite_eq_right i.2.2]
    ext1
    · ext1
      · ext t; change arcMarkCodeword G' a t = x₁ t
        rw [arcMarkCodeword_apply, sum_eq_add_add_sum_ne_two hne, ha1v, one_mul, hG'1, hG'2]
        have hr : (∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((a i.1).val : ZMod p) * G' i.1 t) =
            ∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((a i.1).val : ZMod p) * R i t :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hG'r i t]
        rw [hr]; abel
      · ext t; change arcMarkCodeword G' b t = x₂ t
        rw [arcMarkCodeword_apply, sum_eq_add_add_sum_ne_two hne, hb1v, hb2v, zero_mul, one_mul,
          zero_add, hG'2]
        have hr : (∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((b i.1).val : ZMod p) * G' i.1 t) =
            ∑ i : {i : Fin k // i ≠ j₁ ∧ i ≠ j₂}, ((b i.1).val : ZMod p) * R i t :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hG'r i t]
        rw [hr]; dsimp only [row2]; abel
    · ext i t; exact hG'r i t

/-- Pairwise independence of distinct nonzero codewords: for distinct nonzero
`m₁, m₂ : Fin (2 ^ k)`, the joint law of `(C_{m₁}, C_{m₂})` under `uniformGeneratorPMF p k n` is
the independent product of two uniform distributions on `Fin n → ZMod p`. -/
theorem map_pair_arcMarkCodeword_uniformGeneratorPMF {p k n : ℕ} [NeZero p]
    {m₁ m₂ : Fin (2 ^ k)} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hne : m₁ ≠ m₂) :
    (uniformGeneratorPMF p k n).map
        (fun G ↦ (arcMarkCodeword G (finPowTwoEquivBitVec k m₁),
          arcMarkCodeword G (finPowTwoEquivBitVec k m₂))) =
      (PMF.uniformFintype (Fin n → ZMod p)).bind
        (fun x₁ ↦ (PMF.uniformFintype (Fin n → ZMod p)).map (Prod.mk x₁)) := by
  let b₁ : Fin k → ZMod 2 := finPowTwoEquivBitVec k m₁
  let b₂ : Fin k → ZMod 2 := finPowTwoEquivBitVec k m₂
  have hb₁0 : b₁ ≠ 0 := fun h ↦ hm₁ ((finPowTwoEquivBitVec k).injective (by simpa [b₁] using h))
  have hb₂0 : b₂ ≠ 0 := fun h ↦ hm₂ ((finPowTwoEquivBitVec k).injective (by simpa [b₂] using h))
  have hbne : b₁ ≠ b₂ := fun h ↦ hne ((finPowTwoEquivBitVec k).injective h)
  rw [bind_map_prod_mk_uniformFintype, uniformGeneratorPMF_def]
  by_cases hpiv : ∃ j₁ : Fin k, b₁ j₁ = 1 ∧ b₂ j₁ = 0
  · obtain ⟨j₁, hb1_1, hb2_1⟩ := hpiv
    obtain ⟨j₂, hb2_2⟩ := exists_coord_eq_one_of_ne_zero hb₂0
    have hjne : j₁ ≠ j₂ := fun h ↦ by subst h; rw [hb2_1] at hb2_2; exact zero_ne_one hb2_2
    let e := twoRowCodewordEquivOfPivot (p := p) (n := n) b₁ b₂ hjne hb1_1 hb2_1 hb2_2
    exact map_uniformFintype_of_equiv_prod e _ fun x R ↦ by
      dsimp [e, twoRowCodewordEquivOfPivot]; exact congrArg Prod.fst (e.right_inv (x, R))
  · push Not at hpiv
    have hex1 : ∃ j₁ : Fin k, b₁ j₁ = 0 ∧ b₂ j₁ = 1 := by
      by_contra hno; push Not at hno; apply hbne; ext j
      rcases zmod_two_eq_zero_or_one (b₁ j) with h0 | h1 <;>
        rcases zmod_two_eq_zero_or_one (b₂ j) with g0 | g1
      · rw [h0, g0]
      · exact absurd g1 (hno j h0)
      · exact absurd g0 (hpiv j h1)
      · rw [h1, g1]
    obtain ⟨j₁, hb1_1, hb2_1⟩ := hex1
    obtain ⟨j₂, hb1_2⟩ := exists_coord_eq_one_of_ne_zero hb₁0
    have hjne : j₁ ≠ j₂ := fun h ↦ by subst h; rw [hb1_1] at hb1_2; exact zero_ne_one hb1_2
    let e0 := twoRowCodewordEquivOfPivot (p := p) (n := n) b₂ b₁ hjne hb2_1 hb1_1 hb1_2
    let e := e0.trans (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _))
    exact map_uniformFintype_of_equiv_prod e _ fun x R ↦ by
      dsimp [e, e0, twoRowCodewordEquivOfPivot]; exact congrArg Prod.fst (e.right_inv (x, R))

end PairwiseIndependence

section MLDecoding

/-- Random linear `(n, 2 ^ k)` block code over `ZMod p` equipped with its maximum-likelihood (ML)
decoder maximizing `(dmcExtend n W (enc m) y).toReal`. -/
@[nolint defsWithUnderscore]
noncomputable def linearMLBlockCode {p k n : ℕ} {Y : Type*}
    (W : DiscreteChannel (ZMod p) Y) (G : Matrix (Fin k) (Fin n) (ZMod p)) :
    ChannelBlockCode (ZMod p) Y n (2 ^ k) where
  encoder m := arcMarkCodeword G (finPowTwoEquivBitVec k m)
  decoder y :=
    (Finset.univ.exists_max_image
      (fun m : Fin (2 ^ k) ↦
        (dmcExtend n W (arcMarkCodeword G (finPowTwoEquivBitVec k m)) y).toReal)
      (Finset.univ_nonempty (α := Fin (2 ^ k)))).choose

theorem linearMLBlockCode_def {p k n : ℕ} {Y : Type*}
    (W : DiscreteChannel (ZMod p) Y) (G : Matrix (Fin k) (Fin n) (ZMod p)) :
    linearMLBlockCode W G =
      { encoder := fun m ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m)
        decoder := fun y ↦
          (Finset.univ.exists_max_image
            (fun m : Fin (2 ^ k) ↦
              (dmcExtend n W (arcMarkCodeword G (finPowTwoEquivBitVec k m)) y).toReal)
            (Finset.univ_nonempty (α := Fin (2 ^ k)))).choose } := by rfl

@[simp]
theorem linearMLBlockCode_encoder {p k n : ℕ} {Y : Type*}
    (W : DiscreteChannel (ZMod p) Y) (G : Matrix (Fin k) (Fin n) (ZMod p)) (m : Fin (2 ^ k)) :
    (linearMLBlockCode W G).encoder m = arcMarkCodeword G (finPowTwoEquivBitVec k m) := by rfl

theorem dmcExtend_le_linearMLBlockCode {p k n : ℕ} {Y : Type*}
    (W : DiscreteChannel (ZMod p) Y) (G : Matrix (Fin k) (Fin n) (ZMod p))
    (y : Fin n → Y) (m : Fin (2 ^ k)) :
    dmcExtend n W ((linearMLBlockCode W G).encoder m) y ≤
      dmcExtend n W ((linearMLBlockCode W G).encoder ((linearMLBlockCode W G).decoder y)) y := by
  have hspec :=
    (Finset.univ.exists_max_image
      (fun m' : Fin (2 ^ k) ↦
        (dmcExtend n W (arcMarkCodeword G (finPowTwoEquivBitVec k m')) y).toReal)
      (Finset.univ_nonempty (α := Fin (2 ^ k)))).choose_spec.2 m (Finset.mem_univ m)
  exact (ENNReal.toReal_le_toReal
    ((dmcExtend n W _).apply_ne_top y) ((dmcExtend n W _).apply_ne_top y)).mp hspec

private lemma sum_codeWordError_eq_card_sub {A Y : Type*} [Fintype Y] {n M : ℕ}
    (W : DiscreteChannel A Y) (enc : Fin M → Fin n → A) (dec : (Fin n → Y) → Fin M) :
    (∑ m : Fin M, codeWordError W ⟨enc, dec⟩ m) =
      (M : ℝ) - ∑ y : Fin n → Y, (dmcExtend n W (enc (dec y)) y).toReal := by
  have hrow : ∀ m : Fin M, codeWordError W ⟨enc, dec⟩ m =
      1 - ∑ y : Fin n → Y, if dec y = m then (dmcExtend n W (enc m) y).toReal else 0 := fun m ↦ by
    rw [codeWordError_def]
    have hsplit :
        (∑ y : Fin n → Y, if dec y ≠ m then (dmcExtend n W (enc m) y).toReal else 0) +
          (∑ y : Fin n → Y, if dec y = m then (dmcExtend n W (enc m) y).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans (dmcExtend n W (enc m)).sum_toReal_eq_one
      by_cases h : dec y = m <;> simp [h]
    linarith
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single (dec y) (fun m _ hm ↦ by simp [hm.symm])
    (fun h ↦ absurd (Finset.mem_univ (dec y)) h)]
  simp

/-- **ML decoder optimality**: for any channel `W`, any encoder `enc`, and any ML decoder `dec_ml`
maximizing `dmcExtend n W (enc m) y` at each output `y`, `dec_ml` achieves average block error
at most that of any alternative decoder `dec`. -/
theorem avgBlockError_le_of_isMLDecoder {A Y : Type*} [Fintype Y] {n M : ℕ}
    (W : DiscreteChannel A Y) (enc : Fin M → Fin n → A) (dec_ml : (Fin n → Y) → Fin M)
    (hml : ∀ y m, dmcExtend n W (enc m) y ≤ dmcExtend n W (enc (dec_ml y)) y)
    (dec : (Fin n → Y) → Fin M) :
    avgBlockError W ⟨enc, dec_ml⟩ ≤ avgBlockError W ⟨enc, dec⟩ := by
  rw [avgBlockError_def, avgBlockError_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  rw [sum_codeWordError_eq_card_sub, sum_codeWordError_eq_card_sub]
  refine sub_le_sub_left (Finset.sum_le_sum fun y _ ↦ ?_) (M : ℝ)
  exact ENNReal.toReal_mono ((dmcExtend n W (enc (dec_ml y))).apply_ne_top y) (hml y (dec y))

/-- Specialization of ML decoder optimality to `linearMLBlockCode W G`. -/
theorem avgBlockError_linearMLBlockCode_le {p k n : ℕ} {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod p) Y) (G : Matrix (Fin k) (Fin n) (ZMod p))
    (dec : (Fin n → Y) → Fin (2 ^ k)) :
    avgBlockError W (linearMLBlockCode W G) ≤
      avgBlockError W ⟨(linearMLBlockCode W G).encoder, dec⟩ :=
  avgBlockError_le_of_isMLDecoder W (linearMLBlockCode W G).encoder
    (linearMLBlockCode W G).decoder (dmcExtend_le_linearMLBlockCode W G) dec

end MLDecoding

section NonAsymptoticBound

private lemma pmf_uniformFintype_fin_fun_eq_pi (p n : ℕ) [NeZero p] :
    PMF.uniformFintype (Fin n → ZMod p) = PMF.pi (fun _ : Fin n ↦ PMF.uniformFintype (ZMod p)) := by
  ext x; rw [PMF.uniformFintype_apply, PMF.pi_apply]; simp [ZMod.card, ENNReal.inv_pow]

private lemma sum_pmf_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    (∑ a : α, (μ a).toReal * g (f a)) = ∑ b : β, ((μ.map f) b).toReal * g b := by
  classical
  have hmap : ∀ b : β, ((μ.map f) b).toReal = ∑ a : α, if b = f a then (μ a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [μ.apply_ne_top a]]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a) (fun b _ hb ↦ by simp [hb])
    (fun h ↦ absurd (Finset.mem_univ (f a)) h)]
  simp

private lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

private noncomputable def linearThresholdDecoder {p k n : ℕ} [NeZero p] {Y : Type*}
    (W : DiscreteChannel (ZMod p) Y) (τ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p))
    (y : Fin n → Y) : Fin (2 ^ k) := by
  classical
  let enc : Fin (2 ^ k) → Fin n → ZMod p :=
    fun m ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m)
  let A := channelThresholdSet n (PMF.uniformFintype (ZMod p)) W τ
  exact if h : ∃ m : Fin (2 ^ k), (enc m, y) ∈ A ∧
      ∀ m' : Fin (2 ^ k), (enc m', y) ∈ A → m' = m
    then h.choose else 0

private noncomputable def linearThrCode {p k n : ℕ} [NeZero p] {Y : Type*}
    (W : DiscreteChannel (ZMod p) Y) (τ : ℝ) (G : Matrix (Fin k) (Fin n) (ZMod p)) :
    ChannelBlockCode (ZMod p) Y n (2 ^ k) :=
  ⟨(linearMLBlockCode W G).encoder, linearThresholdDecoder W τ G⟩

private lemma codeWordError_linearThresholdDecoder_le {p k n : ℕ} [NeZero p] {Y : Type*}
    [Fintype Y] (W : DiscreteChannel (ZMod p) Y) (τ : ℝ)
    (G : Matrix (Fin k) (Fin n) (ZMod p)) (m : Fin (2 ^ k)) :
    codeWordError W (linearThrCode W τ G) m ≤
      (∑ y : Fin n → Y,
        (channelThresholdSet n (PMF.uniformFintype (ZMod p)) W τ)ᶜ.indicator
          (fun z ↦ (dmcExtend n W ((linearMLBlockCode W G).encoder m) z.2).toReal)
          ((linearMLBlockCode W G).encoder m, y)) +
        ∑ m' ∈ Finset.univ.erase m, ∑ y : Fin n → Y,
          (channelThresholdSet n (PMF.uniformFintype (ZMod p)) W τ).indicator
            (fun _ ↦ (dmcExtend n W ((linearMLBlockCode W G).encoder m) y).toReal)
            ((linearMLBlockCode W G).encoder m', y) := by
  classical
  let enc := (linearMLBlockCode W G).encoder
  let dec := linearThresholdDecoder W τ G
  let A := channelThresholdSet n (PMF.uniformFintype (ZMod p)) W τ
  have hpt : ∀ y : Fin n → Y, (if dec y ≠ m then (dmcExtend n W (enc m) y).toReal else 0) ≤
      Aᶜ.indicator (fun z ↦ (dmcExtend n W (enc m) z.2).toReal) (enc m, y) +
        ∑ m' ∈ Finset.univ.erase m,
          A.indicator (fun _ ↦ (dmcExtend n W (enc m) y).toReal) (enc m', y) := fun y ↦ by
    have hw : 0 ≤ (dmcExtend n W (enc m) y).toReal := ENNReal.toReal_nonneg
    have hc0 : 0 ≤ Aᶜ.indicator (fun z ↦ (dmcExtend n W (enc m) z.2).toReal) (enc m, y) :=
      Set.indicator_nonneg (fun _ _ ↦ hw) _
    have hs0 : 0 ≤ ∑ m' ∈ Finset.univ.erase m,
        A.indicator (fun _ ↦ (dmcExtend n W (enc m) y).toReal) (enc m', y) :=
      Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hw) _
    split_ifs with herr
    · by_cases hcmy : (enc m, y) ∈ A
      · have hex : ∃ m' ∈ Finset.univ.erase m, (enc m', y) ∈ A := by
          by_contra hno; push Not at hno
          have huniq : ∃ l : Fin (2 ^ k), (enc l, y) ∈ A ∧
              ∀ m' : Fin (2 ^ k), (enc m', y) ∈ A → m' = l :=
            ⟨m, hcmy, fun m' hm' ↦ by
              by_contra hne; exact hno m' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m'⟩) hm'⟩
          exact herr ((dite_eq_left huniq).trans (huniq.choose_spec.2 m hcmy).symm)
        obtain ⟨m₁, hm₁_mem, hm₁_A⟩ := hex
        have h1 : (dmcExtend n W (enc m) y).toReal ≤ ∑ m' ∈ Finset.univ.erase m,
            A.indicator (fun _ ↦ (dmcExtend n W (enc m) y).toReal) (enc m', y) :=
          (Set.indicator_of_mem hm₁_A _).symm.trans_le <| Finset.single_le_sum
            (f := fun m' ↦ A.indicator (fun _ ↦ (dmcExtend n W (enc m) y).toReal) (enc m', y))
            (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hw) _) hm₁_mem
        linarith
      · have h1 : Aᶜ.indicator (fun z ↦ (dmcExtend n W (enc m) z.2).toReal) (enc m, y) =
            (dmcExtend n W (enc m) y).toReal := Set.indicator_of_mem hcmy _
        linarith
    · exact add_nonneg hc0 hs0
  rw [codeWordError_def]
  refine (Finset.sum_le_sum fun y _ ↦ hpt y).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]

private lemma expected_codeWordError_thr_ne_zero {p k n : ℕ} [NeZero p] {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod p) Y) (τ : ℝ) {m : Fin (2 ^ k)} (hm : m ≠ 0) :
    (∑ G : Matrix (Fin k) (Fin n) (ZMod p),
        (uniformGeneratorPMF p k n G).toReal * codeWordError W (linearThrCode W τ G) m) ≤
      (∑ z : (Fin n → ZMod p) × (Fin n → Y),
        (channelThresholdSet n (PMF.uniformFintype (ZMod p)) W τ)ᶜ.indicator
          (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ PMF.uniformFintype (ZMod p))
            (dmcExtend n W) z).toReal) z) + (2 ^ k : ℝ) * (2 : ℝ) ^ (-τ) := by
  let μ := uniformGeneratorPMF p k n
  let p₀ := PMF.uniformFintype (ZMod p)
  let pₙ := PMF.pi fun _ : Fin n ↦ p₀
  let qₙ := PMF.pi fun _ : Fin n ↦ channelOutputPMF p₀ W
  let A := channelThresholdSet n p₀ W τ
  let Pmiss : ℝ := ∑ z : (Fin n → ZMod p) × (Fin n → Y),
    Aᶜ.indicator (fun z ↦ (channelJointPMF pₙ (dmcExtend n W) z).toReal) z
  have hpₙ_eq : PMF.uniformFintype (Fin n → ZMod p) = pₙ := pmf_uniformFintype_fin_fun_eq_pi p n
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-τ) := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-τ)
  have hmiss : (∑ G, (μ G).toReal * ∑ y, Aᶜ.indicator
      (fun z ↦ (dmcExtend n W ((linearMLBlockCode W G).encoder m) z.2).toReal)
      ((linearMLBlockCode W G).encoder m, y)) = Pmiss := by
    simp only [linearMLBlockCode_encoder]
    rw [sum_pmf_map_mul μ (fun G ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m))
      (fun x ↦ ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W x z.2).toReal) (x, y))]
    dsimp only [μ]; rw [map_arcMarkCodeword_uniformGeneratorPMF hm, hpₙ_eq]
    dsimp [Pmiss]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by
      by_cases h : (x, y) ∈ Aᶜ <;> simp [h, channelJointPMF_apply, ENNReal.toReal_mul]
  have hfa : ∀ m' ∈ Finset.univ.erase m, (∑ G, (μ G).toReal * ∑ y, A.indicator
      (fun _ ↦ (dmcExtend n W ((linearMLBlockCode W G).encoder m) y).toReal)
      ((linearMLBlockCode W G).encoder m', y)) ≤ (2 : ℝ) ^ (-τ) := fun m' hm' ↦ by
    have hmne : m' ≠ m := (Finset.mem_erase.mp hm').1
    by_cases hm'0 : m' = 0
    · subst hm'0
      simp_rw [show ∀ G : Matrix (Fin k) (Fin n) (ZMod p), (linearMLBlockCode W G).encoder 0 = 0
        from fun _ ↦ by simp, linearMLBlockCode_encoder]
      rw [sum_pmf_map_mul μ (fun G ↦ arcMarkCodeword G (finPowTwoEquivBitVec k m))
        (fun x ↦ ∑ y : Fin n → Y, A.indicator (fun _ ↦ (dmcExtend n W x y).toReal) (0, y))]
      dsimp only [μ]; rw [map_arcMarkCodeword_uniformGeneratorPMF hm, hpₙ_eq]
      have hq_sum : (∑ x : Fin n → ZMod p, (pₙ x).toReal *
          ∑ y : Fin n → Y, A.indicator (fun _ ↦ (dmcExtend n W x y).toReal) (0, y)) =
          ∑ y : Fin n → Y, A.indicator (fun _ ↦ (qₙ y).toReal) (0, y) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hA : (0, y) ∈ A
        · simp only [hA, Set.indicator_of_mem]
          rw [← toReal_channelOutputPMF_apply, channelOutputPMF_pi_dmcExtend]
        · simp [hA]
      rw [hq_sum]
      refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq
        (by rw [← Finset.mul_sum, (dmcExtend n W 0).sum_toReal_eq_one, mul_one])
      by_cases hA : (0, y) ∈ A
      · rw [Set.indicator_of_mem hA]
        have hmul := mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ τ * (qₙ y).toReal <
          (dmcExtend n W 0 y).toReal from hA).le h2nn
        rwa [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
          Real.rpow_zero, one_mul] at hmul
      · rw [Set.indicator_of_notMem hA]; exact mul_nonneg h2nn ENNReal.toReal_nonneg
    · simp only [linearMLBlockCode_encoder]
      rw [sum_pmf_map_mul μ
        (fun G ↦ (arcMarkCodeword G (finPowTwoEquivBitVec k m),
          arcMarkCodeword G (finPowTwoEquivBitVec k m')))
        (fun xx ↦ ∑ y, A.indicator (fun _ ↦ (dmcExtend n W xx.1 y).toReal) (xx.2, y))]
      dsimp only [μ]
      rw [map_pair_arcMarkCodeword_uniformGeneratorPMF hm hm'0 hmne.symm,
        bind_map_prod_mk_uniformFintype, Fintype.sum_prod_type]
      have hprod_eq : (∑ x₁ : Fin n → ZMod p, ∑ x₂ : Fin n → ZMod p,
          ((PMF.uniformFintype ((Fin n → ZMod p) × (Fin n → ZMod p))) (x₁, x₂)).toReal *
            ∑ y, A.indicator (fun _ ↦ (dmcExtend n W x₁ y).toReal) (x₂, y)) =
          ∑ z, A.indicator (fun z ↦ (pₙ z.1).toReal * (qₙ z.2).toReal) z := by
        have hunif : ∀ x₁ x₂ : Fin n → ZMod p,
            ((PMF.uniformFintype ((Fin n → ZMod p) × (Fin n → ZMod p))) (x₁, x₂)).toReal =
              (pₙ x₁).toReal * (pₙ x₂).toReal := fun x₁ x₂ ↦ by
          simp only [← hpₙ_eq, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
            ENNReal.toReal_inv, ENNReal.toReal_mul, mul_inv_rev, ENNReal.toReal_natCast]
        simp_rw [hunif]; rw [Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hA : (x₂, y) ∈ A
        · simp only [hA, Set.indicator_of_mem]
          have hq_y : ∑ x₁, (pₙ x₁).toReal * (dmcExtend n W x₁ y).toReal = (qₙ y).toReal := by
            rw [← toReal_channelOutputPMF_apply, channelOutputPMF_pi_dmcExtend]
          rw [← hq_y, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp [hA]
      rw [hprod_eq]; exact channelThresholdSet_prod_prob_le n p₀ W τ
  refine (Finset.sum_le_sum (s := Finset.univ) fun G _ ↦ mul_le_mul_of_nonneg_left
    (codeWordError_linearThresholdDecoder_le W τ G m) ENNReal.toReal_nonneg).trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  refine add_le_add hmiss.le ?_
  rw [Finset.sum_congr rfl fun G _ ↦ Finset.mul_sum (Finset.univ.erase m) _ (μ G).toReal,
    Finset.sum_comm]
  exact (Finset.sum_le_sum hfa).trans <|
    (by simp : _ ≤ ((Finset.univ.erase m).card : ℝ) * (2 : ℝ) ^ (-τ)).trans <|
      mul_le_mul_of_nonneg_right (by exact_mod_cast
        (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin (2 ^ k))) h2nn

/-- **Non-asymptotic random linear coding bound**: expected `avgBlockError` of
`linearMLBlockCode W G` under `uniformGeneratorPMF p k n` is `0` for `k = 0`, and at most
`(2 ^ k)⁻¹ + Pmiss + (2 ^ k) * 2 ^ (-τ)` for `k ≠ 0`. -/
theorem expected_avgBlockError_linearMLBlockCode_le {p : ℕ} [NeZero p] {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod p) Y) (k n : ℕ) (τ : ℝ) :
    ∑ G : Matrix (Fin k) (Fin n) (ZMod p),
        (uniformGeneratorPMF p k n G).toReal * avgBlockError W (linearMLBlockCode W G) ≤
      if k = 0 then 0 else
        ((2 ^ k : ℝ)⁻¹ +
          (∑ z : (Fin n → ZMod p) × (Fin n → Y),
            {z : (Fin n → ZMod p) × (Fin n → Y) |
              (2 : ℝ) ^ τ *
                (PMF.pi (fun _ : Fin n ↦ channelOutputPMF (PMF.uniformFintype (ZMod p)) W)
                  z.2).toReal < (dmcExtend n W z.1 z.2).toReal}ᶜ.indicator
              (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ PMF.uniformFintype (ZMod p))
                (dmcExtend n W) z).toReal) z) +
          (2 ^ k : ℝ) * (2 : ℝ) ^ (-τ)) := by
  classical
  by_cases hk : k = 0
  · subst hk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have : Subsingleton (Fin (2 ^ 0)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    refine Finset.sum_nonpos fun G _ ↦ ?_
    simp [avgBlockError_def, codeWordError_def,
      Subsingleton.elim ((linearMLBlockCode W G).decoder _) 0]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  let μ := uniformGeneratorPMF p k n
  let Pmiss : ℝ := ∑ z : (Fin n → ZMod p) × (Fin n → Y),
    (channelThresholdSet n (PMF.uniformFintype (ZMod p)) W τ)ᶜ.indicator
      (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ PMF.uniformFintype (ZMod p))
        (dmcExtend n W) z).toReal) z
  have hPmiss_nn : 0 ≤ Pmiss :=
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
  have hterm0 : (∑ G, (μ G).toReal * codeWordError W (linearThrCode W τ G) 0) ≤ 1 :=
    (Finset.sum_le_sum fun G _ ↦
      mul_le_mul_of_nonneg_left (codeWordError_le_one _ _ _) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul])
  have hml_le : (∑ G, (μ G).toReal * avgBlockError W (linearMLBlockCode W G)) ≤
      ∑ G, (μ G).toReal * avgBlockError W (linearThrCode W τ G) :=
    Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left
      (avgBlockError_linearMLBlockCode_le W G (linearThresholdDecoder W τ G))
      ENNReal.toReal_nonneg
  refine hml_le.trans ?_
  have hrewrite : (∑ G, (μ G).toReal * avgBlockError W (linearThrCode W τ G)) =
      (∑ m : Fin (2 ^ k), ∑ G, (μ G).toReal * codeWordError W (linearThrCode W τ G) m) /
        (2 ^ k : ℝ) := by
    simp_rw [avgBlockError_def, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, Finset.mul_sum,
      ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hrewrite, div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ k : ℝ)),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 ^ k)))]
  have hrest_le : (∑ m ∈ Finset.univ.erase (0 : Fin (2 ^ k)),
      ∑ G, (μ G).toReal * codeWordError W (linearThrCode W τ G) m) ≤
      (2 ^ k : ℝ) * (Pmiss + (2 ^ k : ℝ) * (2 : ℝ) ^ (-τ)) :=
    (Finset.sum_le_sum fun m hm ↦ expected_codeWordError_thr_ne_zero W τ
      (Finset.mem_erase.mp hm).1).trans <|
      (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase (0 : Fin (2 ^ k)))
        fun _ ↦ add_nonneg hPmiss_nn (by positivity)).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
  have hpow_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
  refine (add_le_add hterm0 hrest_le).trans_eq ?_
  dsimp only [Pmiss]; rw [channelThresholdSet_def]; field_simp [hpow_ne]; ring

/-- Existence of a deterministic generator matrix `G` achieving the non-asymptotic random linear
coding bound. -/
theorem exists_generatorMatrix_avgBlockError_le {p : ℕ} [NeZero p] {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod p) Y) (k n : ℕ) (τ : ℝ) :
    ∃ G : Matrix (Fin k) (Fin n) (ZMod p),
      avgBlockError W (linearMLBlockCode W G) ≤
        if k = 0 then 0 else
          ((2 ^ k : ℝ)⁻¹ +
            (∑ z : (Fin n → ZMod p) × (Fin n → Y),
              {z : (Fin n → ZMod p) × (Fin n → Y) |
                (2 : ℝ) ^ τ *
                  (PMF.pi (fun _ : Fin n ↦ channelOutputPMF (PMF.uniformFintype (ZMod p)) W)
                    z.2).toReal < (dmcExtend n W z.1 z.2).toReal}ᶜ.indicator
                (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ PMF.uniformFintype (ZMod p))
                  (dmcExtend n W) z).toReal) z) +
            (2 ^ k : ℝ) * (2 : ℝ) ^ (-τ)) :=
  exists_le_of_pmf_expectation_le (uniformGeneratorPMF p k n)
    (expected_avgBlockError_linearMLBlockCode_le W k n τ)

end NonAsymptoticBound

section AsymptoticCapacity

/-- **Asymptotic random linear coding expectation convergence**: for `[NeZero p]` and any rate
`0 ≤ R < channelMutualInfo (PMF.uniformFintype (ZMod p)) W` (in particular `2 ≤ p`), taking
`k n = ⌈(n : ℝ) * R⌉₊`, the expected average block error of `linearMLBlockCode W G` under
`uniformGeneratorPMF p (k n) n` converges to `0` as `n → ∞`. -/
theorem tendsto_expected_avgBlockError_linearMLBlockCode {p : ℕ} [NeZero p]
    {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod p) Y) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < channelMutualInfo (PMF.uniformFintype (ZMod p)) W) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ G : Matrix (Fin ⌈(n : ℝ) * R⌉₊) (Fin n) (ZMod p),
        (uniformGeneratorPMF p ⌈(n : ℝ) * R⌉₊ n G).toReal *
          avgBlockError W (linearMLBlockCode W G))
      Filter.atTop (nhds 0) := by
  let p₀ := PMF.uniformFintype (ZMod p)
  rcases eq_or_lt_of_le hR0 with rfl | hR_pos
  · have hzero : ∀ n : ℕ, (∑ G : Matrix (Fin ⌈(n : ℝ) * 0⌉₊) (Fin n) (ZMod p),
        (uniformGeneratorPMF p ⌈(n : ℝ) * 0⌉₊ n G).toReal *
          avgBlockError W (linearMLBlockCode W G)) = 0 := fun n ↦ by
      refine le_antisymm ?_ (Finset.sum_nonneg fun G _ ↦
        mul_nonneg ENNReal.toReal_nonneg (avgBlockError_nonneg W _ (Nat.two_pow_pos _)))
      simpa [show ⌈(n : ℝ) * 0⌉₊ = 0 by simp] using
        expected_avgBlockError_linearMLBlockCode_le W ⌈(n : ℝ) * 0⌉₊ n 0
    simp_rw [hzero]; exact tendsto_const_nhds
  · set δ : ℝ := (channelMutualInfo p₀ W - R) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hIsub : channelMutualInfo p₀ W - δ = R + δ := by dsimp [δ]; ring
    have h2R : (2 : ℝ) ^ (-R) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt
        (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hR_pos)
    have h2δ : (2 : ℝ) ^ (-δ) < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt
        (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hδ)
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (-R)) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) (-R)) h2R
    let PmissFn : ℕ → ℝ := fun n ↦ ∑ z : (Fin n → ZMod p) × (Fin n → Y),
      {z : (Fin n → ZMod p) × (Fin n → Y) |
        (2 : ℝ) ^ ((n : ℝ) * (channelMutualInfo p₀ W - δ)) *
          (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p₀ W) z.2).toReal <
          (dmcExtend n W z.1 z.2).toReal}ᶜ.indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p₀) (dmcExtend n W) z).toReal) z
    have ht2 : Filter.Tendsto PmissFn Filter.atTop (nhds 0) := by
      simpa [PmissFn, channelThresholdSet_def] using
        tendsto_channelThresholdSet_compl_prob_zero p₀ W hδ
    have ht3 : Filter.Tendsto (fun n : ℕ ↦ 2 * ((2 : ℝ) ^ (-δ)) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) (-δ)) h2δ)
    refine squeeze_zero' ?_ ?_ (by simpa using (ht1.add ht2).add ht3)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n _
      exact Finset.sum_nonneg fun G _ ↦
        mul_nonneg ENNReal.toReal_nonneg (avgBlockError_nonneg W _ (Nat.two_pow_pos _))
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hk_pos : 0 < ⌈(n : ℝ) * R⌉₊ := Nat.ceil_pos.mpr (mul_pos hn_pos hR_pos)
      have hbound := expected_avgBlockError_linearMLBlockCode_le W ⌈(n : ℝ) * R⌉₊ n
        ((n : ℝ) * (channelMutualInfo p₀ W - δ))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_pos.ne'] at hbound
      have hinv : (2 ^ ⌈(n : ℝ) * R⌉₊ : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (-R)) ^ n := by
        rw [← Real.rpow_natCast 2, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-R)), ← Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) <| by
          linarith [Nat.le_ceil ((n : ℝ) * R)]
      have hfa : (2 ^ ⌈(n : ℝ) * R⌉₊ : ℝ) *
          (2 : ℝ) ^ (-((n : ℝ) * (channelMutualInfo p₀ W - δ))) ≤
          2 * ((2 : ℝ) ^ (-δ)) ^ n := by
        rw [← Real.rpow_natCast 2, ← Real.rpow_add (by norm_num), hIsub,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)), ← Real.rpow_mul (by norm_num)]
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show (⌈(n : ℝ) * R⌉₊ : ℝ) +
          -((n : ℝ) * (R + δ)) ≤ 1 + (-δ) * (n : ℝ) by
            linarith [Nat.ceil_lt_add_one (mul_nonneg hn_pos.le hR_pos.le)])).trans_eq ?_
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
      linarith

/-- **Polyanskiy–Wu Theorem 18.13 (random linear coding achievability)**: for `[NeZero p]` and
every rate `0 ≤ R < channelMutualInfo (PMF.uniformFintype (ZMod p)) W`, there exists a sequence of
generator matrices `G n : Matrix (Fin ⌈(n : ℝ) * R⌉₊) (Fin n) (ZMod p)` whose ML block codes
achieve `avgBlockError W (linearMLBlockCode W (G n)) → 0` as `n → ∞`. -/
theorem exists_linearMLBlockCode_tendsto_zero {p : ℕ} [NeZero p]
    {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod p) Y) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < channelMutualInfo (PMF.uniformFintype (ZMod p)) W) :
    ∃ G : ∀ n : ℕ, Matrix (Fin ⌈(n : ℝ) * R⌉₊) (Fin n) (ZMod p),
      Filter.Tendsto (fun n ↦ avgBlockError W (linearMLBlockCode W (G n)))
        Filter.atTop (nhds 0) := by
  have hex : ∀ n : ℕ, ∃ G : Matrix (Fin ⌈(n : ℝ) * R⌉₊) (Fin n) (ZMod p),
      avgBlockError W (linearMLBlockCode W G) ≤
        ∑ G' : Matrix (Fin ⌈(n : ℝ) * R⌉₊) (Fin n) (ZMod p),
          (uniformGeneratorPMF p ⌈(n : ℝ) * R⌉₊ n G').toReal *
            avgBlockError W (linearMLBlockCode W G') := fun n ↦
    exists_le_of_pmf_expectation_le (uniformGeneratorPMF p ⌈(n : ℝ) * R⌉₊ n) le_rfl
  choose G hG using hex
  refine ⟨G, squeeze_zero' ?_ ?_ (tendsto_expected_avgBlockError_linearMLBlockCode W hR0 hR)⟩
  · exact Filter.Eventually.of_forall fun n ↦ avgBlockError_nonneg W _ (Nat.two_pow_pos _)
  · exact Filter.Eventually.of_forall hG

/-- Every nonnegative rate strictly below `channelMutualInfo (PMF.uniformFintype (ZMod p)) W` is
achievable under average block error by random linear codes over `ZMod p`. -/
theorem isAchievableAvgRate_of_lt_channelMutualInfo_uniform {p : ℕ} [NeZero p]
    {Y : Type*} [Fintype Y] (W : DiscreteChannel (ZMod p) Y) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < channelMutualInfo (PMF.uniformFintype (ZMod p)) W) :
    IsAchievableAvgRate W R := by
  obtain ⟨G, hG⟩ := exists_linearMLBlockCode_tendsto_zero W hR0 hR
  refine ⟨hR0, fun n ↦ 2 ^ ⌈(n : ℝ) * R⌉₊, fun n ↦ linearMLBlockCode W (G n), fun n hn ↦ ?_, hG⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨Nat.two_pow_pos _, ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact (le_div_iff₀ hn_pos).mpr (by simpa [mul_comm] using Nat.le_ceil ((n : ℝ) * R))

end AsymptoticCapacity

end Papers.arxiv_2602_07235
