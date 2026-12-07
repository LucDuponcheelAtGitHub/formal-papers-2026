module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index

/-!
# Chebyshev Concentration for Orthogonality Counts modulo $q$

This module formalizes Appendix A (`lem:chebyshev`) and the paired-vector variant (`s = 2` in
`lem:sparsification-25`) from Bennett, Hhan, Li, and Stephens-Davidowitz, "Lattices with Large
Kissing Number from Local Density", arXiv:2610.14380 (2026-10-09).

## Main declarations

- `orthoCount`: number of vectors among `h : Fin G → (Fin n → ZMod q)` orthogonal
  to `a : Fin n → ZMod q` modulo `q`.
- `uniformZModMeasure`: uniform probability measure on `Fin n → ZMod q`.
- `card_ortho_mul_eq`: counting identity for solutions to `dotProduct v a = 0`
  when `v ≠ 0`.
- `card_ortho_pair_mul_eq`: counting identity for simultaneous solutions to
  `dotProduct v a = 0` and `dotProduct w a = 0` for linearly independent `v, w`.
- `integral_orthoCount`: expectation `G / q` of `orthoCount h` under
  `uniformZModMeasure q n`.
- `variance_orthoCount`: variance `(G / q) * (1 - 1 / q)` of `orthoCount h` for
  pairwise linearly independent `h`.
- Lemma A.2: `integral_orthoCount`, `variance_orthoCount`,
  `chebyshev_concentration`, `chebyshev_concentration_lt`.
- Proposition 2.11 (the `s = 2` paired concentration bound):
  `chebyshev_concentration_paired`.

## Source correspondence

- Lemma A.2: `integral_orthoCount`, `variance_orthoCount`,
  `chebyshev_concentration`, `chebyshev_concentration_lt`.
- Proposition 2.11 (the `s = 2` paired concentration bound):
  `chebyshev_concentration_paired`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open MeasureTheory ProbabilityTheory

section Counting

/-- Number of indices `i : Fin G` such that `h i` is orthogonal to `a` modulo `q`. -/
def orthoCount {q n G : ℕ} (h : Fin G → (Fin n → ZMod q)) (a : Fin n → ZMod q) : ℕ :=
  (Finset.univ.filter fun i : Fin G ↦ dotProduct (h i) a = 0).card

/-- Definitional equation for `orthoCount`. -/
lemma orthoCount_def {q n G : ℕ} (h : Fin G → (Fin n → ZMod q)) (a : Fin n → ZMod q) :
    orthoCount h a = (Finset.univ.filter fun i : Fin G ↦ dotProduct (h i) a = 0).card := by
  unfold orthoCount; rfl

/-- Cardinality of the orthogonal hyperplane `{a : Fin n → ZMod q | dotProduct v a = 0}` times
`q` equals `q ^ n` whenever `v ≠ 0` and `q` is prime. -/
theorem card_ortho_mul_eq {q n : ℕ} [Fact q.Prime] {v : Fin n → ZMod q} (hv : v ≠ 0) :
    (Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct v a = 0).card * q = q ^ n := by
  classical
  have hne : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hne
  let L : (Fin n → ZMod q) →+ ZMod q :=
    { toFun := fun a ↦ dotProduct v a
      map_zero' := dotProduct_zero v
      map_add' := fun a b ↦ dotProduct_add v a b }
  have hLsurj : Function.Surjective L := by
    intro y
    refine ⟨Pi.single i₀ (y * (v i₀)⁻¹), ?_⟩
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct_single]
    rw [mul_comm (v i₀) _, mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective hLsurj
  have hker :
      (Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct v a = 0).card =
        Nat.card L.ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
        invFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hz : Nat.card (ZMod q) = q := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hdom : Nat.card (Fin n → ZMod q) = q ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hz, hdom] at hcard
  rw [hker, hcard]

/-- Cardinality of the codimension-2 subspace `{a | dotProduct v a = 0 ∧ dotProduct w a = 0}` times
`q ^ 2` equals `q ^ n` whenever `w ≠ 0`, `∀ c, v ≠ c • w`, and `q` is prime. -/
theorem card_ortho_pair_mul_eq {q n : ℕ} [Fact q.Prime] {v w : Fin n → ZMod q}
    (hw : w ≠ 0) (hind : ∀ c : ZMod q, v ≠ c • w) :
    (Finset.univ.filter fun a : Fin n → ZMod q ↦
      dotProduct v a = 0 ∧ dotProduct w a = 0).card * q ^ 2 = q ^ n := by
  classical
  have hne_w : ∃ j : Fin n, w j ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨j₀, hj₀⟩ := hne_w
  let c : ZMod q := v j₀ * (w j₀)⁻¹
  let u : Fin n → ZMod q := v - c • w
  have hu_j0 : u j₀ = 0 := by
    simp [u, c, mul_assoc, inv_mul_cancel₀ hj₀]
  have hu_ne : u ≠ 0 := by
    intro h0
    have heq : v = c • w := sub_eq_zero.mp h0
    exact hind c heq
  have hne_u : ∃ i : Fin n, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu_ne (funext h)
  obtain ⟨i₀, hi₀⟩ := hne_u
  let L : (Fin n → ZMod q) →+ ZMod q × ZMod q :=
    { toFun := fun a ↦ (dotProduct v a, dotProduct w a)
      map_zero' := by simp [dotProduct_zero]
      map_add' := fun a b ↦ by simp [dotProduct_add] }
  have hLsurj : Function.Surjective L := by
    rintro ⟨y₁, y₂⟩
    let α : ZMod q := (y₁ - c * y₂) * (u i₀)⁻¹
    let a : Fin n → ZMod q :=
      Pi.single i₀ α + Pi.single j₀ ((y₂ - w i₀ * α) * (w j₀)⁻¹)
    refine ⟨a, ?_⟩
    have hwa : dotProduct w a = y₂ := by
      simp only [a, dotProduct_add, dotProduct_single]
      rw [mul_comm (w j₀) _, mul_assoc, inv_mul_cancel₀ hj₀, mul_one, add_sub_cancel]
    have hua : dotProduct u a = y₁ - c * y₂ := by
      simp only [a, dotProduct_add, dotProduct_single, hu_j0, zero_mul, add_zero]
      rw [mul_comm (u i₀) α]
      simp only [α, mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
    have hva : dotProduct v a = y₁ := by
      have hvu : v = u + c • w := by simp [u]
      rw [hvu, add_dotProduct, smul_dotProduct, smul_eq_mul, hua, hwa, sub_add_cancel]
    exact Prod.ext hva hwa
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective hLsurj
  have hker :
      (Finset.univ.filter fun a : Fin n → ZMod q ↦
        dotProduct v a = 0 ∧ dotProduct w a = 0).card = Nat.card L.ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun a ↦ ⟨a.1, Prod.ext (Finset.mem_filter.mp a.2).2.1
          (Finset.mem_filter.mp a.2).2.2⟩
        invFun := fun a ↦ ⟨a.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, congrArg Prod.fst a.2, congrArg Prod.snd a.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hz2 : Nat.card (ZMod q × ZMod q) = q ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, sq]
  have hdom : Nat.card (Fin n → ZMod q) = q ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [hz2, hdom] at hcard
  rw [hker, hcard]

end Counting

section Probability

/-- Uniform probability measure on `Fin n → ZMod q` defined as normalized counting measure. -/
noncomputable def uniformZModMeasure (q n : ℕ) : Measure (Fin n → ZMod q) :=
  ((q : ENNReal) ^ n)⁻¹ • Measure.count

/-- Definitional equation for `uniformZModMeasure`. -/
lemma uniformZModMeasure_def (q n : ℕ) :
    uniformZModMeasure q n = ((q : ENNReal) ^ n)⁻¹ • Measure.count := by
  unfold uniformZModMeasure; rfl

instance instIsProbabilityMeasureUniformZModMeasure (q n : ℕ) [NeZero q] :
    IsProbabilityMeasure (uniformZModMeasure q n) := by
  constructor
  rw [uniformZModMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    ENat.toENNReal_coe, Nat.cast_pow]
  have hne : ((q : ENNReal) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have htop : ((q : ENNReal) ^ n) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)
  exact ENNReal.inv_mul_cancel hne htop

/-- Real probability of an event `S ⊆ (Fin n → ZMod q)` under `uniformZModMeasure q n`. -/
theorem uniformZModMeasure_real_apply (q n : ℕ) [NeZero q] (S : Set (Fin n → ZMod q)) :
    (uniformZModMeasure q n).real S = (S.ncard : ℝ) / ((q : ℝ) ^ n) := by
  rw [uniformZModMeasure_def, Measure.real_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_apply_finite S (Set.toFinite S), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← Set.ncard_eq_toFinset_card S (Set.toFinite S), div_eq_inv_mul]

/-- Expectation of a real-valued function on `Fin n → ZMod q` under `uniformZModMeasure q n`. -/
theorem integral_uniformZModMeasure (q n : ℕ) [NeZero q] (f : (Fin n → ZMod q) → ℝ) :
    ∫ a, f a ∂(uniformZModMeasure q n) =
      (∑ a : Fin n → ZMod q, f a) / ((q : ℝ) ^ n) := by
  rw [uniformZModMeasure_def, integral_smul_measure, integral_fintype Integrable.of_finite]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- The real-valued expectation of `orthoCount h` under `uniformZModMeasure q n` is `G / q`. -/
theorem integral_orthoCount {q n G : ℕ} [Fact q.Prime]
    (h : Fin G → (Fin n → ZMod q)) (hh : ∀ i, h i ≠ 0) :
    ∫ a, (orthoCount h a : ℝ) ∂(uniformZModMeasure q n) = (G : ℝ) / (q : ℝ) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  rw [integral_uniformZModMeasure]
  have hsum :
      ∑ a : Fin n → ZMod q, (orthoCount h a : ℝ) =
        ∑ i : Fin G,
          ((Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct (h i) a = 0).card : ℝ) := by
    simp only [orthoCount_def, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hsum]
  have hterm : ∀ i : Fin G,
      ((Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct (h i) a = 0).card : ℝ) =
        ((q : ℝ) ^ n) / (q : ℝ) := fun i ↦ by
    have hmul :
        ((Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct (h i) a = 0).card : ℝ) *
          (q : ℝ) = (q : ℝ) ^ n := by
      exact_mod_cast card_ortho_mul_eq (hh i)
    exact (eq_div_iff hqpos.ne').mpr hmul
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hqpos.ne']

/-- Second moment of `orthoCount h` for pairwise linearly independent vectors modulo `q`. -/
theorem integral_orthoCount_sq {q n G : ℕ} [Fact q.Prime]
    (h : Fin G → (Fin n → ZMod q)) (hh : ∀ i, h i ≠ 0)
    (hind : ∀ i j, i ≠ j → ∀ c : ZMod q, h i ≠ c • h j) :
    ∫ a, ((orthoCount h a : ℝ) ^ 2) ∂(uniformZModMeasure q n) =
      ((G : ℝ) / (q : ℝ)) + ((G : ℝ) * ((G : ℝ) - 1)) / ((q : ℝ) ^ 2) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  rw [integral_uniformZModMeasure]
  have hsq_pt : ∀ a : Fin n → ZMod q,
      (orthoCount h a : ℝ) ^ 2 =
        ∑ i : Fin G, ∑ j : Fin G,
          if dotProduct (h i) a = 0 ∧ dotProduct (h j) a = 0 then (1 : ℝ) else 0 := fun a ↦ by
    rw [sq, orthoCount_def, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp_all
  simp_rw [hsq_pt]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin G,
      ∑ a : Fin n → ZMod q, ∑ j : Fin G,
        (if dotProduct (h i) a = 0 ∧ dotProduct (h j) a = 0 then (1 : ℝ) else 0) =
      ∑ j : Fin G,
        ((Finset.univ.filter fun a : Fin n → ZMod q ↦
          dotProduct (h i) a = 0 ∧ dotProduct (h j) a = 0).card : ℝ) := fun i ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    simp
  simp_rw [hswap]
  have hpair : ∀ i j : Fin G,
      ((Finset.univ.filter fun a : Fin n → ZMod q ↦
        dotProduct (h i) a = 0 ∧ dotProduct (h j) a = 0).card : ℝ) =
        if i = j then ((q : ℝ) ^ n) / (q : ℝ) else ((q : ℝ) ^ n) / ((q : ℝ) ^ 2) := fun i j ↦ by
    split_ifs with hij
    · subst hij
      have hmul :
          ((Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct (h i) a = 0).card : ℝ) *
            (q : ℝ) = (q : ℝ) ^ n := by
        exact_mod_cast card_ortho_mul_eq (hh i)
      have heq : (Finset.univ.filter fun a : Fin n → ZMod q ↦
          dotProduct (h i) a = 0 ∧ dotProduct (h i) a = 0) =
          (Finset.univ.filter fun a : Fin n → ZMod q ↦ dotProduct (h i) a = 0) := by
        ext a; simp
      rw [heq]
      exact (eq_div_iff hqpos.ne').mpr hmul
    · have hmul :
          ((Finset.univ.filter fun a : Fin n → ZMod q ↦
            dotProduct (h i) a = 0 ∧ dotProduct (h j) a = 0).card : ℝ) * ((q : ℝ) ^ 2) =
            (q : ℝ) ^ n := by
        exact_mod_cast card_ortho_pair_mul_eq (hh j) (hind i j hij)
      exact (eq_div_iff (pow_ne_zero 2 hqpos.ne')).mpr hmul
  simp_rw [hpair]
  have hinner : ∀ i : Fin G,
      (∑ j : Fin G, if i = j then (q : ℝ) ^ n / (q : ℝ) else (q : ℝ) ^ n / (q : ℝ) ^ 2) =
        (q : ℝ) ^ n / (q : ℝ) + ((G : ℝ) - 1) * ((q : ℝ) ^ n / (q : ℝ) ^ 2) := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest :
        ∑ j ∈ Finset.univ.erase i,
            (if i = j then (q : ℝ) ^ n / (q : ℝ) else (q : ℝ) ^ n / (q : ℝ) ^ 2) =
          ((Finset.univ.erase i).card : ℝ) * ((q : ℝ) ^ n / (q : ℝ) ^ 2) := by
      have hcongr :
          ∑ j ∈ Finset.univ.erase i,
              (if i = j then (q : ℝ) ^ n / (q : ℝ) else (q : ℝ) ^ n / (q : ℝ) ^ 2) =
            ∑ _j ∈ Finset.univ.erase i, ((q : ℝ) ^ n / (q : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1.symm
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hGpos : 1 ≤ G := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    rw [Nat.cast_sub hGpos, Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hqpos.ne']

/-- Variance of `orthoCount h`:
$\mathrm{Var}[X] = \frac{G}{q}\left(1 - \frac{1}{q}\right)$ for pairwise linearly independent
nonzero vectors modulo a prime `q`. -/
theorem variance_orthoCount {q n G : ℕ} [Fact q.Prime]
    (h : Fin G → (Fin n → ZMod q)) (hh : ∀ i, h i ≠ 0)
    (hind : ∀ i j, i ≠ j → ∀ c : ZMod q, h i ≠ c • h j) :
    variance (fun a ↦ (orthoCount h a : ℝ)) (uniformZModMeasure q n) =
      ((G : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hmem : MemLp (fun a ↦ (orthoCount h a : ℝ)) 2 (uniformZModMeasure q n) :=
    MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable (G : ℝ)
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp))
  rw [variance_eq_sub hmem]
  have h1 := integral_orthoCount h hh
  have h2 := integral_orthoCount_sq h hh hind
  have h2' : ∫ a, ((fun a ↦ (orthoCount h a : ℝ)) ^ 2) a ∂(uniformZModMeasure q n) =
      ((G : ℝ) / (q : ℝ)) + ((G : ℝ) * ((G : ℝ) - 1)) / ((q : ℝ) ^ 2) := h2
  rw [h1, h2']
  field_simp [hqpos.ne']
  ring

/-- **Chebyshev concentration**: for pairwise linearly independent
nonzero vectors `h : Fin G → (Fin n → ZMod q)` modulo a prime `q`, with `0 < G` and `0 < δ`,
$$\Pr[X \le (1 - \delta) G / q] \le \frac{1 - 1/q}{\delta^2 G / q}.$$ -/
theorem chebyshev_concentration {q n G : ℕ} [Fact q.Prime]
    (h : Fin G → (Fin n → ZMod q)) (hG : 0 < G) (hh : ∀ i, h i ≠ 0)
    (hind : ∀ i j, i ≠ j → ∀ c : ZMod q, h i ≠ c • h j) {δ : ℝ} (hδ : 0 < δ) :
    (uniformZModMeasure q n).real
        {a : Fin n → ZMod q | (orthoCount h a : ℝ) ≤ (1 - δ) * (G : ℝ) / (q : ℝ)} ≤
      (1 - 1 / (q : ℝ)) / (δ ^ 2 * ((G : ℝ) / (q : ℝ))) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  set μ := uniformZModMeasure q n
  set X : (Fin n → ZMod q) → ℝ := fun a ↦ (orthoCount h a : ℝ)
  set m : ℝ := (G : ℝ) / (q : ℝ)
  have hm_pos : 0 < m := div_pos hGpos hqpos
  have hEX : ∫ a, X a ∂μ = m := integral_orthoCount h hh
  have hVar : variance X μ = m * (1 - 1 / (q : ℝ)) := variance_orthoCount h hh hind
  have hVar_int : ∫ a, (X a - m) ^ 2 ∂μ = m * (1 - 1 / (q : ℝ)) := by
    rw [← hVar, variance_eq_integral (Measurable.of_discrete.aemeasurable), hEX]
  set E : Set (Fin n → ZMod q) := {a | X a ≤ (1 - δ) * (G : ℝ) / (q : ℝ)}
  have hEcard : E.ncard = (Finset.univ.filter fun a ↦ a ∈ E).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp
  have hmarkov : (δ * m) ^ 2 * μ.real E ≤ ∫ a, (X a - m) ^ 2 ∂μ := by
    rw [uniformZModMeasure_real_apply, hEcard, integral_uniformZModMeasure]
    have hqn : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqpos n
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hqn]
    calc (δ * m) ^ 2 * ((Finset.univ.filter fun a ↦ a ∈ E).card : ℝ)
        = ∑ _a ∈ Finset.univ.filter (fun a ↦ a ∈ E), (δ * m) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ a ∈ E), (X a - m) ^ 2 := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have haE : X a ≤ (1 - δ) * (G : ℝ) / (q : ℝ) := (Finset.mem_filter.mp ha).2
            have hdiff : δ * m ≤ m - X a := by
              have : (1 - δ) * (G : ℝ) / (q : ℝ) = (1 - δ) * m := by
                simp only [m]; ring
              linarith
            have hsq : (δ * m) ^ 2 ≤ (m - X a) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hδ.le hm_pos.le) hdiff 2
            linarith [show (X a - m) ^ 2 = (m - X a) ^ 2 by ring]
      _ ≤ ∑ a : Fin n → ZMod q, (X a - m) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun a ↦ sq_nonneg _
  rw [hVar_int] at hmarkov
  have hden : 0 < (δ * m) ^ 2 := pow_pos (mul_pos hδ hm_pos) 2
  have hle : μ.real E ≤ (m * (1 - 1 / (q : ℝ))) / (δ * m) ^ 2 :=
    (le_div_iff₀' hden).mpr hmarkov
  have hrhs : (m * (1 - 1 / (q : ℝ))) / (δ * m) ^ 2 = (1 - 1 / (q : ℝ)) / (δ ^ 2 * m) := by
    field_simp [hδ.ne', hm_pos.ne']
  rwa [hrhs] at hle

/-- Strict Chebyshev concentration bound:
$\Pr[X \le (1 - \delta) G / q] < \frac{q}{\delta^2 G}$. -/
theorem chebyshev_concentration_lt {q n G : ℕ} [Fact q.Prime]
    (h : Fin G → (Fin n → ZMod q)) (hG : 0 < G) (hh : ∀ i, h i ≠ 0)
    (hind : ∀ i j, i ≠ j → ∀ c : ZMod q, h i ≠ c • h j) {δ : ℝ} (hδ : 0 < δ) :
    (uniformZModMeasure q n).real
        {a : Fin n → ZMod q | (orthoCount h a : ℝ) ≤ (1 - δ) * (G : ℝ) / (q : ℝ)} <
      (q : ℝ) / (δ ^ 2 * (G : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have h1 := chebyshev_concentration h hG hh hind hδ
  have hden : 0 < δ ^ 2 * ((G : ℝ) / (q : ℝ)) := by positivity
  have hstrict : (1 - 1 / (q : ℝ)) / (δ ^ 2 * ((G : ℝ) / (q : ℝ))) <
      1 / (δ ^ 2 * ((G : ℝ) / (q : ℝ))) := by
    refine div_lt_div_of_pos_right ?_ hden
    have : 0 < 1 / (q : ℝ) := div_pos one_pos hqpos
    linarith
  have heq : 1 / (δ ^ 2 * ((G : ℝ) / (q : ℝ))) = (q : ℝ) / (δ ^ 2 * (G : ℝ)) := by
    field_simp [hqpos.ne', hδ.ne', hGpos.ne']
  exact (h1.trans_lt hstrict).trans_eq heq

/-- Paired-vector Chebyshev concentration (Proposition 2.11, case $s = 2$):
if `h : Fin G → (Fin n → ZMod q)` pairs into opposite pairs `h (σ i) = -h i` that are otherwise
pairwise linearly independent modulo an odd prime `q`, then for `0 < G` and `0 < δ`,
$\Pr[X \le (1 - \delta) G / q] < \frac{2 q}{\delta^2 G}$. -/
theorem chebyshev_concentration_paired {q n G : ℕ} [Fact q.Prime]
    (h : Fin G → (Fin n → ZMod q)) (hG : 0 < G) (hh : ∀ i, h i ≠ 0)
    (σ : Fin G → Fin G) (hσ_ne : ∀ i, σ i ≠ i) (hσ_inv : ∀ i, σ (σ i) = i)
    (hσ_neg : ∀ i, h (σ i) = -h i)
    (hind : ∀ i j, j ≠ i → j ≠ σ i → ∀ c : ZMod q, h i ≠ c • h j)
    {δ : ℝ} (hδ : 0 < δ) :
    (uniformZModMeasure q n).real
        {a : Fin n → ZMod q | (orthoCount h a : ℝ) ≤ (1 - δ) * (G : ℝ) / (q : ℝ)} <
      (2 * (q : ℝ)) / (δ ^ 2 * (G : ℝ)) := by
  classical
  let R : Finset (Fin G) := Finset.univ.filter fun i ↦ i < σ i
  let R' : Finset (Fin G) := Finset.univ.filter fun i ↦ σ i < i
  have hdisj : Disjoint R R' := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact lt_asymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi').2
  have hunion : R ∪ R' = Finset.univ := by
    ext i
    simp only [R, R', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (hσ_ne i).symm
  have hcard_eq : R.card = R'.card := by
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      simp only [R, R', Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rwa [hσ_inv i]
    · intro i₁ _ i₂ _ hEq
      have := congrArg σ hEq
      rwa [hσ_inv, hσ_inv] at this
    · intro j hj
      refine ⟨σ j, ?_, hσ_inv j⟩
      simp only [R, R', Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rwa [hσ_inv j]
  have h2R : 2 * R.card = G := by
    have hsum : R.card + R'.card = G := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hRpos : 0 < R.card := by omega
  let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let hR : Fin R.card → (Fin n → ZMod q) := fun r ↦ h (e r).1
  have hhR : ∀ r, hR r ≠ 0 := fun r ↦ hh (e r).1
  have hindR : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ c : ZMod q, hR r₁ ≠ c • hR r₂ := by
    intro r₁ r₂ hne c
    have h1 : (e r₂).1 ≠ (e r₁).1 := fun heq ↦
      hne (e.injective (Subtype.ext heq.symm))
    have h2 : (e r₂).1 ≠ σ (e r₁).1 := by
      intro heq
      have hr1 : (e r₁).1 < σ (e r₁).1 := (Finset.mem_filter.mp (e r₁).2).2
      have hr2 : (e r₂).1 < σ (e r₂).1 := (Finset.mem_filter.mp (e r₂).2).2
      rw [heq, hσ_inv] at hr2
      exact lt_asymm hr1 hr2
    exact hind (e r₁).1 (e r₂).1 h1 h2 c
  have hortho_eq : ∀ a : Fin n → ZMod q, orthoCount h a = 2 * orthoCount hR a := fun a ↦ by
    have hS : (Finset.univ.filter fun i : Fin G ↦ dotProduct (h i) a = 0) =
        (R.filter fun i ↦ dotProduct (h i) a = 0) ∪
        (R'.filter fun i ↦ dotProduct (h i) a = 0) := by
      rw [← Finset.filter_union, hunion]
    have hSdisj : Disjoint (R.filter fun i ↦ dotProduct (h i) a = 0)
        (R'.filter fun i ↦ dotProduct (h i) a = 0) :=
      hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hS_eq : (R.filter fun i ↦ dotProduct (h i) a = 0).card =
        (R'.filter fun i ↦ dotProduct (h i) a = 0).card := by
      refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, R, R', Finset.mem_univ, true_and] at hi ⊢
        refine ⟨by rw [hσ_inv i]; exact hi.1, ?_⟩
        rw [hσ_neg i, neg_dotProduct, hi.2, neg_zero]
      · intro i₁ _ i₂ _ hEq
        have := congrArg σ hEq
        rwa [hσ_inv, hσ_inv] at this
      · intro j hj
        refine ⟨σ j, ?_, hσ_inv j⟩
        simp only [Finset.mem_filter, R, R', Finset.mem_univ, true_and] at hj ⊢
        refine ⟨by rw [hσ_inv j]; exact hj.1, ?_⟩
        rw [hσ_neg j, neg_dotProduct, hj.2, neg_zero]
    have hR_card : (R.filter fun i ↦ dotProduct (h i) a = 0).card = orthoCount hR a := by
      rw [orthoCount_def]
      refine Finset.card_bij (fun i hi ↦ e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR, Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp hi).2
      · intro i₁ hi₁ i₂ hi₂ hEq
        have hsub := e.symm.injective hEq
        exact congrArg Subtype.val hsub
      · intro r hr
        refine ⟨(e r).1, Finset.mem_filter.mpr ⟨(e r).2, (Finset.mem_filter.mp hr).2⟩, ?_⟩
        simp
    rw [orthoCount_def, hS, Finset.card_union_of_disjoint hSdisj, ← hS_eq, hR_card, two_mul]
  have hset :
      {a : Fin n → ZMod q | (orthoCount h a : ℝ) ≤ (1 - δ) * (G : ℝ) / (q : ℝ)} =
      {a : Fin n → ZMod q | (orthoCount hR a : ℝ) ≤ (1 - δ) * (R.card : ℝ) / (q : ℝ)} := by
    ext a
    simp only [Set.mem_ofPred_eq, hortho_eq a, Nat.cast_mul, Nat.cast_ofNat]
    have hG_eq : (G : ℝ) = 2 * (R.card : ℝ) := by exact_mod_cast h2R.symm
    rw [hG_eq]
    have hfac : (1 - δ) * (2 * (R.card : ℝ)) / (q : ℝ) =
        2 * ((1 - δ) * (R.card : ℝ) / (q : ℝ)) := by ring
    rw [hfac]
    constructor <;> intro hle <;> linarith
  rw [hset]
  have hbound := chebyshev_concentration_lt hR hRpos hhR hindR hδ
  have hG_eq : (G : ℝ) = 2 * (R.card : ℝ) := by exact_mod_cast h2R.symm
  have hrhs : (q : ℝ) / (δ ^ 2 * (R.card : ℝ)) = (2 * (q : ℝ)) / (δ ^ 2 * (G : ℝ)) := by
    rw [hG_eq]
    have hRne : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRpos.ne'
    field_simp [hδ.ne', hRne]
  exact hbound.trans_eq hrhs

end Probability

end Papers.arxiv_2610_14380
