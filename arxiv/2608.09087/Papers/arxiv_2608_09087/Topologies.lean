module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087v1,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_09087.Adjacency
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Canonical Interaction Topologies and Critical Threshold Ordering

This module formalizes the Complete, Ring, and Star `K`-agent interaction topologies, their
characteristic polynomials, extremal eigenvalues, ring spectral power sums, and the `K ≥ 3`
ordering and strictness characterization of `gammaStar` for `arXiv:2608.09087v1` under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2608_09087

open scoped BigOperators Matrix InnerProductSpace ComplexConjugate

/-! ### Complete Graph Topology -/

/-- Adjacency matrix of the `K`-agent complete graph with uniform weight `1 / (K - 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def completeAdjacency (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k j ↦ if k = j then 0 else 1 / ((K : ℝ) - 1)

/-- Definitional expansion of `completeAdjacency`. -/
theorem completeAdjacency_def (K : ℕ) :
    completeAdjacency K = Matrix.of fun k j ↦ if k = j then 0 else 1 / ((K : ℝ) - 1) := by rfl

/-- Entrywise formula for `completeAdjacency K`. -/
@[simp] theorem completeAdjacency_apply (K : ℕ) (k j : Fin K) :
    completeAdjacency K k j = if k = j then 0 else 1 / ((K : ℝ) - 1) := by
  simp [completeAdjacency]

/-- The complete-graph adjacency matrix is symmetric. -/
theorem isSymm_completeAdjacency (K : ℕ) : (completeAdjacency K).IsSymm := by
  ext k j; simp [completeAdjacency_apply, eq_comm]

/-- For `2 ≤ K`, `completeAdjacency K` is an admissible adjacency matrix. -/
theorem isAdmissibleAdjacency_completeAdjacency {K : ℕ} (hK : 2 ≤ K) :
    IsAdmissibleAdjacency (completeAdjacency K) := by
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  rw [isAdmissibleAdjacency_iff]
  refine ⟨fun k j ↦ by simp only [completeAdjacency_apply]; split_ifs <;> positivity,
    fun k ↦ by simp, fun k ↦ ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [completeAdjacency_apply, ↓reduceIte, zero_add]
  have herase : ∀ j ∈ Finset.univ.erase k,
      (if k = j then (0 : ℝ) else 1 / ((K : ℝ) - 1)) = 1 / ((K : ℝ) - 1) :=
    fun j hj ↦ ite_eq_right_iff.mpr fun hkj ↦ absurd hkj.symm (Finset.ne_of_mem_erase hj)
  rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
    mul_one_div_cancel hKm1_pos.ne']

/-- Characteristic polynomial `(X - 1) * (X + 1 / (K - 1)) ^ (K - 1)` of `completeAdjacency K`. -/
theorem charpoly_completeAdjacency {K : ℕ} (hK : 2 ≤ K) :
    (completeAdjacency K).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + Polynomial.C (1 / ((K : ℝ) - 1))) ^ (K - 1) := by
  let z0 : Fin K := ⟨0, by omega⟩; let c : ℝ := 1 / ((K : ℝ) - 1)
  let P : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun k j ↦
    if j = z0 then 1 else if k = z0 then 1 else if k = j then -1 else 0
  let d : Fin K → ℝ := fun j ↦ if j = z0 then 1 else -c
  have hP_row_ne : ∀ {k : Fin K}, k ≠ z0 → ∀ v : Fin K → ℝ, (P *ᵥ v) k = v z0 - v k := by
    intro k hk v; simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hk_mem : k ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), ← Finset.add_sum_erase _ _ hk_mem]
    simp only [↓reduceIte, one_mul, Finset.ne_of_mem_erase hk_mem, neg_one_mul]
    have hrest : ∀ j ∈ (Finset.univ.erase z0).erase k,
        (if j = z0 then (1 : ℝ) else if k = j then -1 else 0) * v j = 0 := fun j hj ↦ by
      simp [Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj), (Finset.ne_of_mem_erase hj).symm]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const_zero]; ring
  have hP_det : P.det ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hv_eq : ∀ j : Fin K, v j = v z0 := fun j ↦ by
      by_cases hj : j = z0; · rw [hj]
      · have hv0j : (P *ᵥ v) j = 0 := congr_fun hv0 j; linarith [hP_row_ne hj v]
    have hpz : ∀ j : Fin K, P z0 j * v j = v z0 := fun j ↦ by
      simp only [P, Matrix.of_apply, hv_eq j]; split_ifs <;> ring
    have hv0z : (P *ᵥ v) z0 = 0 := congr_fun hv0 z0
    simp only [Matrix.mulVec, dotProduct, hpz, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] at hv0z
    have hvz0 : v z0 = 0 := (mul_eq_zero.mp hv0z).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    exact hv_ne (funext fun j ↦ (hv_eq j).trans hvz0)
  have hAP : completeAdjacency K * P = P * Matrix.diagonal d := by
    ext k j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hj : j = z0
    · subst hj; simpa [P, d] using (isAdmissibleAdjacency_completeAdjacency hK).row_sum_eq_one k
    · have hj_mem : j ∈ Finset.univ.erase z0 := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), ← Finset.add_sum_erase _ _ hj_mem]
      have hrest : ∀ l ∈ (Finset.univ.erase z0).erase j,
          completeAdjacency K k l * P l j = 0 := fun l hl ↦ by
        simp [P, hj, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl),
          Finset.ne_of_mem_erase hl]
      rw [Finset.sum_congr rfl hrest, Finset.sum_const_zero, add_zero]
      by_cases hkz : k = z0; · subst hkz; simp [P, d, c, hj, Ne.symm hj]
      by_cases hkj : k = j; · subst hkj; simp [P, d, c, hkz]
      simp [P, d, c, hj, hkz, hkj]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hP_det hAP, Matrix.charpoly_diagonal,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ z0),
    show Polynomial.X - Polynomial.C (d z0) = Polynomial.X - 1 by simp [d]]
  have herase : ∀ j ∈ Finset.univ.erase z0,
      Polynomial.X - Polynomial.C (d j) = Polynomial.X + Polynomial.C c :=
    fun j hj ↦ by simp [d, Finset.ne_of_mem_erase hj, sub_eq_add_neg]
  rw [Finset.prod_congr rfl herase, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]

/-- Smallest-real-part eigenvalue `-1 / (K - 1)` of `completeAdjacency K` for `2 ≤ K`. -/
theorem minReEigenvalue_completeAdjacency {K : ℕ} (hK : 2 ≤ K) :
    minReEigenvalue (completeAdjacency K) = -1 / ((K : ℝ) - 1) := by
  apply le_antisymm (minReEigenvalue_le_neg_inv hK (isAdmissibleAdjacency_completeAdjacency hK))
  obtain ⟨z, hz, hre⟩ :=
    exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue (by omega) (completeAdjacency K)
  rw [charpoly_completeAdjacency hK, map_mul, map_pow] at hz; rw [← hre]
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  rcases mul_eq_zero.mp hz with hz1 | hz_pow
  · rw [show z = 1 from sub_eq_zero.mp (by simpa using hz1), Complex.one_re]
    exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hKm1_pos.le).trans (by norm_num)
  · have h2 : z = -((1 / ((K : ℝ) - 1) : ℝ) : ℂ) :=
      add_eq_zero_iff_eq_neg.mp (by simpa using eq_zero_of_pow_eq_zero hz_pow)
    rw [h2, Complex.neg_re, Complex.ofReal_re, neg_div]

/-- Smallest symmetric-part eigenvalue `-1 / (K - 1)` of `completeAdjacency K` for `2 ≤ K`. -/
theorem minSymEigenvalue_completeAdjacency {K : ℕ} (hK : 2 ≤ K) :
    minSymEigenvalue (completeAdjacency K) = -1 / ((K : ℝ) - 1) := by
  rw [minSymEigenvalue_eq_minReEigenvalue_of_isSymm (by omega) (isSymm_completeAdjacency K),
    minReEigenvalue_completeAdjacency hK]

/-- Specialization `minSymEigenvalue (completeAdjacency 5) = -1 / 4`. -/
theorem minSymEigenvalue_completeAdjacency_five :
    minSymEigenvalue (completeAdjacency 5) = -1 / 4 := by
  rw [minSymEigenvalue_completeAdjacency (by decide)]; norm_num

/-- Specialization `minReEigenvalue (completeAdjacency 5) = -1 / 4`. -/
theorem minReEigenvalue_completeAdjacency_five :
    minReEigenvalue (completeAdjacency 5) = -1 / 4 := by
  rw [minReEigenvalue_completeAdjacency (by decide)]; norm_num

/-! ### Bidirectional Ring Topology -/

/-- Adjacency matrix of the `K`-agent bidirectional ring graph. -/
@[nolint defsWithUnderscore]
noncomputable def ringAdjacency (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k j ↦ if (j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1 then (1 / 2 : ℝ) else 0

/-- Definitional expansion of `ringAdjacency`. -/
theorem ringAdjacency_def (K : ℕ) : ringAdjacency K = Matrix.of fun k j ↦
    if (j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1 then (1 / 2 : ℝ) else 0 := by rfl

/-- Entrywise formula for `ringAdjacency K`. -/
@[simp] theorem ringAdjacency_apply (K : ℕ) (k j : Fin K) : ringAdjacency K k j =
    if (j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1 then (1 / 2 : ℝ) else 0 := by
  simp [ringAdjacency]

/-- The ring adjacency matrix is symmetric. -/
theorem isSymm_ringAdjacency (K : ℕ) : (ringAdjacency K).IsSymm := by
  ext k j; simp [ringAdjacency_apply, or_comm]

private lemma add_one_mod_fin {K : ℕ} (x : Fin K) :
    (x.1 + 1) % K = if x.1 + 1 < K then x.1 + 1 else 0 := by
  split_ifs with h; · exact Nat.mod_eq_of_lt h
  rw [show x.1 + 1 = K by have := x.2; omega, Nat.mod_self]
private def nextRing {K : ℕ} (hK : 3 ≤ K) (k : Fin K) : Fin K :=
  if hk : k.1 + 1 < K then ⟨k.1 + 1, hk⟩ else ⟨0, by omega⟩
private def prevRing {K : ℕ} (hK : 3 ≤ K) (k : Fin K) : Fin K :=
  if k.1 = 0 then ⟨K - 1, by omega⟩ else ⟨k.1 - 1, by omega⟩
private lemma ring_neighbor_iff {K : ℕ} (hK : 3 ≤ K) (k j : Fin K) :
    ((j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1) ↔ (j = prevRing hK k ∨ j = nextRing hK k) := by
  have hk := k.2; have hj := j.2
  rw [add_one_mod_fin j, add_one_mod_fin k, Fin.ext_iff, Fin.ext_iff]
  dsimp [prevRing, nextRing]; split_ifs <;> dsimp <;> omega
private lemma prevRing_ne_nextRing {K : ℕ} (hK : 3 ≤ K) (k : Fin K) :
    prevRing hK k ≠ nextRing hK k := by
  intro h; have hv := congr_arg Fin.val h; have hk := k.2
  dsimp [prevRing, nextRing] at hv; split_ifs at hv <;> dsimp at hv <;> omega
private lemma ring_sum_neighbors {K : ℕ} (hK : 3 ≤ K) {α : Type*} [AddCommMonoid α]
    (k : Fin K) (f : Fin K → α) :
    ∑ j : Fin K, (if (j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1 then f j else 0) =
      f (prevRing hK k) + f (nextRing hK k) := by
  have hcongr : ∀ j : Fin K, (if (j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1 then f j else 0) =
      if j ∈ ({prevRing hK k, nextRing hK k} : Finset (Fin K)) then f j else 0 :=
    fun j ↦ by simp [ring_neighbor_iff hK k j]
  simp_rw [hcongr, ← Finset.sum_filter]
  rw [show Finset.univ.filter (· ∈ ({prevRing hK k, nextRing hK k} : Finset (Fin K))) =
    {prevRing hK k, nextRing hK k} by ext; simp, Finset.sum_pair (prevRing_ne_nextRing hK k)]

/-- For `3 ≤ K`, `ringAdjacency K` is an admissible adjacency matrix. -/
theorem isAdmissibleAdjacency_ringAdjacency {K : ℕ} (hK : 3 ≤ K) :
    IsAdmissibleAdjacency (ringAdjacency K) := by
  rw [isAdmissibleAdjacency_iff]
  refine ⟨fun k j ↦ by simp only [ringAdjacency_apply]; split_ifs <;> norm_num, fun k ↦ ?_,
    fun k ↦ by simp only [ringAdjacency_apply, ring_sum_neighbors hK]; norm_num⟩
  simp only [ringAdjacency_apply, add_one_mod_fin, or_self]
  refine ite_eq_right_iff.mpr fun h ↦ ?_; have hk := k.2; split_ifs at h <;> omega

private noncomputable def ringEigenvalue (K : ℕ) (m : Fin K) : ℝ :=
  Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))
private noncomputable def fourierMode (K : ℕ) (m k : Fin K) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (k.1 : ℂ) / (K : ℂ))
private lemma fourierMode_nextRing {K : ℕ} (hK : 3 ≤ K) (m k : Fin K) :
    fourierMode K m (nextRing hK k) =
      fourierMode K m k * Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) / (K : ℂ)) := by
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [fourierMode, nextRing]; rw [← Complex.exp_add]; split_ifs with hk
  · simp only [Nat.cast_add, Nat.cast_one]; congr 1; ring
  · have hk_eq : (k.1 : ℂ) + 1 = K := by exact_mod_cast (show k.1 + 1 = K by have := k.2; omega)
    have hsum : 2 * ↑Real.pi * Complex.I * ↑m.1 * ↑k.1 / ↑K +
        2 * ↑Real.pi * Complex.I * ↑m.1 / ↑K = ↑(m.1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      calc _ = 2 * ↑Real.pi * Complex.I * ↑m.1 * (↑k.1 + 1) / ↑K := by ring
        _ = ↑(m.1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
            rw [hk_eq]; push_cast; field_simp [hK_ne]
    rw [hsum, Complex.exp_eq_one_iff.mpr ⟨(m.1 : ℤ), rfl⟩]; simp
private lemma fourierMode_prevRing {K : ℕ} (hK : 3 ≤ K) (m k : Fin K) :
    fourierMode K m (prevRing hK k) =
      fourierMode K m k * Complex.exp (-(2 * Real.pi * Complex.I * (m.1 : ℂ) / (K : ℂ))) := by
  have hnp : nextRing hK (prevRing hK k) = k := by
    ext; have hk := k.2; by_cases hk0 : k.1 = 0
    · simp only [nextRing, prevRing, hk0, ↓reduceIte]; split_ifs with h <;> [omega; rfl]
    · simp only [nextRing, prevRing, hk0, ↓reduceIte]
      split_ifs with h <;> [(dsimp; omega); omega]
  have h := fourierMode_nextRing hK m (prevRing hK k); rw [hnp] at h
  rw [h, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
private lemma ringAdjacency_mulVec_fourierMode {K : ℕ} (hK : 3 ≤ K) (m : Fin K) :
    (ringAdjacency K).map (algebraMap ℝ ℂ) *ᵥ fourierMode K m =
      (ringEigenvalue K m : ℂ) • fourierMode K m := by
  ext k; rw [Pi.smul_apply, smul_eq_mul]
  have hsum : ((ringAdjacency K).map (algebraMap ℝ ℂ) *ᵥ fourierMode K m) k =
      (1 / 2 : ℂ) * (fourierMode K m (prevRing hK k) + fourierMode K m (nextRing hK k)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ringAdjacency_apply]
    have hite : ∀ j : Fin K,
        (algebraMap ℝ ℂ) (if (j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1 then (1 / 2 : ℝ) else 0) *
          fourierMode K m j = if (j.1 + 1) % K = k.1 ∨ (k.1 + 1) % K = j.1 then
          (1 / 2 : ℂ) * fourierMode K m j else 0 := fun j ↦ by split_ifs <;> simp
    simp_rw [hite]; rw [ring_sum_neighbors hK, mul_add]
  let θ : ℝ := 2 * Real.pi * (m.1 : ℝ) / (K : ℝ)
  have hθ : 2 * ↑Real.pi * Complex.I * (m.1 : ℂ) / (K : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [hsum, fourierMode_prevRing hK m k, fourierMode_nextRing hK m k, hθ]
  change _ = (Real.cos θ : ℂ) * _; rw [Complex.ofReal_cos, Complex.cos]; ring
private lemma sum_root_of_unity_int {K : ℕ} (hK : 1 ≤ K) (r : ℤ) :
    (∑ k : Fin K, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k.1 : ℂ) / (K : ℂ))) =
      if (K : ℤ) ∣ r then (K : ℂ) else 0 := by
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hterm : ∀ k : Fin K,
        Complex.exp (2 * Real.pi * Complex.I * (((K : ℤ) * q : ℤ) : ℂ) * (k.1 : ℂ) / (K : ℂ)) =
          1 := fun k ↦ by
      rw [show 2 * ↑Real.pi * Complex.I * (((K : ℤ) * q : ℤ) : ℂ) * (k.1 : ℂ) / (K : ℂ) =
        ((q * (k.1 : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hK_ne]]
      exact Complex.exp_eq_one_iff.mpr ⟨q * (k.1 : ℤ), rfl⟩
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp
  · let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (K : ℂ))
    have hpow : ∀ k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (K : ℂ)) = ω ^ k :=
      fun k ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
    have hω_pow : ω ^ K = 1 := by
      rw [← hpow K, show 2 * ↑Real.pi * Complex.I * (r : ℂ) * (K : ℂ) / (K : ℂ) =
        (r : ℂ) * (2 * ↑Real.pi * Complex.I) by field_simp [hK_ne]]
      exact Complex.exp_eq_one_iff.mpr ⟨r, rfl⟩
    have hω_ne : ω ≠ 1 := fun h1 ↦ hdvd <| by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (by simp [Real.pi_ne_zero]) Complex.I_ne_zero
      have hmul : (2 * ↑Real.pi * Complex.I) * ((r - (K : ℤ) * q : ℤ) : ℂ) = 0 := by
        push_cast; linear_combination (div_eq_iff hK_ne).mp hq
      exact ⟨q, sub_eq_zero.mp (Int.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2pi))⟩
    have hgeom : (∑ k ∈ Finset.range K, ω ^ k) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hω_pow, sub_self]
    rw [Finset.sum_congr rfl fun k _ ↦ hpow k.1, Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k) K]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)
private lemma fourierUnitary_orthog {K : ℕ} (hK : 3 ≤ K) (m₁ m₂ : Fin K) :
    ∑ k : Fin K, conj (fourierMode K m₁ k) * fourierMode K m₂ k =
      if m₁ = m₂ then (K : ℂ) else 0 := by
  have hterm : ∀ k : Fin K, conj (fourierMode K m₁ k) * fourierMode K m₂ k =
      Complex.exp (2 * Real.pi * Complex.I *
        (((m₂.1 : ℤ) - (m₁.1 : ℤ) : ℤ) : ℂ) * (k.1 : ℂ) / (K : ℂ)) := fun k ↦ by
    dsimp [fourierMode]; rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast; ring
  simp_rw [hterm]; rw [sum_root_of_unity_int (by omega)]
  have hdvd_iff : ((K : ℤ) ∣ (m₂.1 : ℤ) - (m₁.1 : ℤ)) ↔ m₁ = m₂ := by
    refine ⟨fun ⟨q, hq⟩ ↦ Fin.ext ?_, fun h ↦ by simp [h]⟩
    have hm1 := m₁.2; have hm2 := m₂.2
    rcases lt_trichotomy q 0 with h | rfl | h <;> [exfalso; omega; exfalso] <;> nlinarith
  simp [hdvd_iff]

/-- Characteristic polynomial of the `K`-agent ring adjacency matrix (`3 ≤ K`). -/
theorem charpoly_ringAdjacency {K : ℕ} (hK : 3 ≤ K) :
    (ringAdjacency K).charpoly = ∏ m : Fin K,
      (Polynomial.X - Polynomial.C (Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)))) := by
  let Rℂ := (ringAdjacency K).map (algebraMap ℝ ℂ)
  let F : Matrix (Fin K) (Fin K) ℂ := Matrix.of fun k m ↦ fourierMode K m k
  have hF_orth : Fᴴ * F = (K : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    ext m₁ m₂; simp [F, Matrix.mul_apply, Matrix.conjTranspose_apply,
      fourierUnitary_orthog hK m₁ m₂, Matrix.one_apply]
  have hF_det : F.det ≠ 0 := fun h0 ↦ by
    have hdet : (Fᴴ * F).det = (K : ℂ) ^ K := by
      rw [hF_orth, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    rw [Matrix.det_mul, h0, mul_zero] at hdet
    exact pow_ne_zero K (Nat.cast_ne_zero.mpr (by omega)) hdet.symm
  have hRF : Rℂ * F = F * Matrix.diagonal (fun m : Fin K ↦ (ringEigenvalue K m : ℂ)) := by
    ext k m; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa [Rℂ, F, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using
      congr_fun (ringAdjacency_mulVec_fourierMode hK m) k
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [← Matrix.charpoly_map, show (ringAdjacency K).map (algebraMap ℝ ℂ) = Rℂ from rfl,
    Matrix.charpoly_eq_of_mul_eq_mul hF_det hRF, Matrix.charpoly_diagonal, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun m _ ↦ by simp [ringEigenvalue]

/-- Exact formula for `minReEigenvalue (ringAdjacency K)` as `min_m cos (2 π m / K)`. -/
theorem minReEigenvalue_ringAdjacency {K : ℕ} (hK : 3 ≤ K) :
    minReEigenvalue (ringAdjacency K) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun m : Fin K ↦ Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))) := by
  have hK0 : 0 < K := Nat.zero_lt_of_lt hK; let f := ringEigenvalue K; apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro m _
    have hroot : Polynomial.aeval (f m : ℂ) (ringAdjacency K).charpoly = 0 := by
      rw [charpoly_ringAdjacency hK, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [f, ringEigenvalue])
    have hle := minReEigenvalue_le_re_of_aeval_charpoly_eq_zero hK0 hroot
    rwa [Complex.ofReal_re] at hle
  · obtain ⟨z, hz, hre⟩ :=
      exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue hK0 (ringAdjacency K)
    rw [charpoly_ringAdjacency hK, map_prod] at hz
    obtain ⟨m, _, hm⟩ := Finset.prod_eq_zero_iff.mp hz
    have hz_eq : z = (f m : ℂ) := sub_eq_zero.mp (by simpa [f, ringEigenvalue] using hm)
    rw [← hre, hz_eq, Complex.ofReal_re]
    exact Finset.inf'_le (fun m : Fin K ↦ Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)))
      (Finset.mem_univ m)

/-- Exact formula for `minSymEigenvalue (ringAdjacency K)` as `min_m cos (2 π m / K)`. -/
theorem minSymEigenvalue_ringAdjacency {K : ℕ} (hK : 3 ≤ K) :
    minSymEigenvalue (ringAdjacency K) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun m : Fin K ↦ Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ))) := by
  rw [minSymEigenvalue_eq_minReEigenvalue_of_isSymm (by omega) (isSymm_ringAdjacency K),
    minReEigenvalue_ringAdjacency hK]

/-- For even `K ≥ 4`, `minReEigenvalue (ringAdjacency K) = -1`. -/
theorem minReEigenvalue_ringAdjacency_of_even {K : ℕ} (hK : 4 ≤ K) (heven : Even K) :
    minReEigenvalue (ringAdjacency K) = -1 := by
  rw [minReEigenvalue_ringAdjacency (by omega)]; apply le_antisymm
  · obtain ⟨q, hq⟩ := heven; have hq_lt : q < K := by omega
    have hK_eq : (K : ℝ) = 2 * (q : ℝ) := by rw [hq]; push_cast; ring
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine (Finset.inf'_le (fun m : Fin K ↦ Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)))
      (Finset.mem_univ ⟨q, hq_lt⟩)).trans_eq ?_
    rw [show 2 * Real.pi * ((⟨q, hq_lt⟩ : Fin K).1 : ℝ) / (K : ℝ) = Real.pi by
      dsimp; rw [hK_eq]; field_simp [hq_ne], Real.cos_pi]
  · rw [Finset.le_inf'_iff]; intro m _; exact Real.neg_one_le_cos _

/-- For even `K ≥ 4`, `minSymEigenvalue (ringAdjacency K) = -1`. -/
theorem minSymEigenvalue_ringAdjacency_of_even {K : ℕ} (hK : 4 ≤ K) (heven : Even K) :
    minSymEigenvalue (ringAdjacency K) = -1 := by
  rw [minSymEigenvalue_eq_minReEigenvalue_of_isSymm (by omega) (isSymm_ringAdjacency K),
    minReEigenvalue_ringAdjacency_of_even hK heven]

/-- For odd `K ≥ 3`, `minReEigenvalue (ringAdjacency K) = -cos (π / K)`. -/
theorem minReEigenvalue_ringAdjacency_of_odd {K : ℕ} (hK : 3 ≤ K) (hodd : Odd K) :
    minReEigenvalue (ringAdjacency K) = -Real.cos (Real.pi / (K : ℝ)) := by
  rw [minReEigenvalue_ringAdjacency hK]; obtain ⟨q, hq⟩ := hodd
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_lt : q < K := by omega
  have hpi_sub : 2 * Real.pi * (q : ℝ) / (K : ℝ) = Real.pi - Real.pi / (K : ℝ) := by
    have hK_eq : (K : ℝ) = 2 * (q : ℝ) + 1 := by rw [hq]; push_cast; ring
    field_simp [hK_pos.ne']; linarith
  have hle_of_le_q : ∀ r : ℕ, r ≤ q →
      -Real.cos (Real.pi / (K : ℝ)) ≤ Real.cos (2 * Real.pi * (r : ℝ) / (K : ℝ)) := by
    intro r hr; rw [← Real.cos_pi_sub]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg (by positivity) hK_pos.le)
      (sub_le_self _ (div_nonneg Real.pi_pos.le hK_pos.le)) ?_
    rw [← hpi_sub]; have hrq : (r : ℝ) ≤ q := by exact_mod_cast hr
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hK_pos.le
  apply le_antisymm
  · refine (Finset.inf'_le (fun m : Fin K ↦ Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)))
      (Finset.mem_univ ⟨q, hq_lt⟩)).trans_eq ?_
    dsimp; rw [hpi_sub, Real.cos_pi_sub]
  · rw [Finset.le_inf'_iff]; intro m _
    by_cases hmq : m.1 ≤ q
    · exact hle_of_le_q m.1 hmq
    · rw [show Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)) =
        Real.cos (2 * Real.pi * ((K - m.1 : ℕ) : ℝ) / (K : ℝ)) by
          rw [Nat.cast_sub m.2.le, show 2 * Real.pi * ((K : ℝ) - (m.1 : ℝ)) / (K : ℝ) =
            2 * Real.pi - 2 * Real.pi * (m.1 : ℝ) / (K : ℝ) by field_simp [hK_pos.ne'],
            Real.cos_two_pi_sub]]
      exact hle_of_le_q (K - m.1) (by have := m.2; omega)

/-- For odd `K ≥ 3`, `minSymEigenvalue (ringAdjacency K) = -cos (π / K)`. -/
theorem minSymEigenvalue_ringAdjacency_of_odd {K : ℕ} (hK : 3 ≤ K) (hodd : Odd K) :
    minSymEigenvalue (ringAdjacency K) = -Real.cos (Real.pi / (K : ℝ)) := by
  rw [minSymEigenvalue_eq_minReEigenvalue_of_isSymm (by omega) (isSymm_ringAdjacency K),
    minReEigenvalue_ringAdjacency_of_odd hK hodd]

/-- Specialization `minReEigenvalue (ringAdjacency 5) = cos (4 π / 5)`. -/
theorem minReEigenvalue_ringAdjacency_five :
    minReEigenvalue (ringAdjacency 5) = Real.cos (4 * Real.pi / 5) := by
  rw [minReEigenvalue_ringAdjacency_of_odd (K := 5) (by decide) ⟨2, rfl⟩,
    show (4 * Real.pi / 5 : ℝ) = Real.pi - Real.pi / (5 : ℕ) by push_cast; ring, Real.cos_pi_sub]

/-- Specialization `minSymEigenvalue (ringAdjacency 5) = cos (4 π / 5)`. -/
theorem minSymEigenvalue_ringAdjacency_five :
    minSymEigenvalue (ringAdjacency 5) = Real.cos (4 * Real.pi / 5) := by
  rw [minSymEigenvalue_eq_minReEigenvalue_of_isSymm (by decide) (isSymm_ringAdjacency 5),
    minReEigenvalue_ringAdjacency_five]

private lemma sum_cos_pow_ring_eq {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    ∑ m : Fin K, Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)) ^ n =
      (1 / 2 ^ n : ℝ) * ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * if (K : ℤ) ∣ (2 * (j : ℤ) - (n : ℤ)) then (K : ℝ) else 0 := by
  have hterm : ∀ m : Fin K,
      ((Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)) ^ n : ℝ) : ℂ) =
        (1 / 2 ^ n : ℂ) * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (m.1 : ℂ) / (K : ℂ)) := fun m ↦ by
    let θ : ℝ := 2 * Real.pi * (m.1 : ℝ) / (K : ℝ)
    let z1 := Complex.exp ((θ : ℂ) * Complex.I); let z2 := Complex.exp (-(θ : ℂ) * Complex.I)
    have hcos : ((Real.cos θ : ℝ) : ℂ) = (z1 + z2) / 2 := by rw [Complex.ofReal_cos, Complex.cos]
    change ((Real.cos θ ^ n : ℝ) : ℂ) = _
    rw [Complex.ofReal_pow, hcos, div_pow, show (z1 + z2) ^ n / 2 ^ n =
      (1 / 2 ^ n : ℂ) * (z1 + z2) ^ n by ring, add_pow]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : z1 ^ j * z2 ^ (n - j) = Complex.exp (2 * Real.pi * Complex.I *
        ((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (m.1 : ℂ) / (K : ℂ)) := by
      dsimp [z1, z2, θ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub hj_le]
      congr 1; push_cast; ring
    rw [hexp]; ring
  let rhs : ℝ := (1 / 2 ^ n : ℝ) * ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * if (K : ℤ) ∣ (2 * (j : ℤ) - (n : ℤ)) then (K : ℝ) else 0
  have hsumℂ : ((∑ m : Fin K, Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)) ^ n : ℝ) : ℂ) =
      (rhs : ℂ) := by
    rw [Complex.ofReal_sum]; simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_root_of_unity_int hK]
    dsimp [rhs]; push_cast
    exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ congr_arg _ (by split_ifs <;> simp))
  exact Complex.ofReal_injective hsumℂ

/-- Exact second spectral moment `∑ m, cos(2 π m / K)^2 = K / 2` of the ring graph (`3 ≤ K`). -/
theorem sum_cos_sq_ring {K : ℕ} (hK : 3 ≤ K) :
    ∑ m : Fin K, Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)) ^ 2 = (K : ℝ) / 2 := by
  rw [sum_cos_pow_ring_eq (by omega) 2]
  have hd2 : ¬ ((K : ℤ) ∣ 2) := fun ⟨q, hq⟩ ↦ by
    rcases lt_trichotomy q 0 with h | rfl | h <;> nlinarith [show (3 : ℤ) ≤ K by omega]
  have hd0 : ¬ ((K : ℤ) ∣ -2) := by simpa [dvd_neg] using hd2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num [hd0, hd2]; ring

/-- Nonnegativity of all power sums `∑ m, cos(2 π m / K)^n ≥ 0` on the ring spectrum (`3 ≤ K`). -/
theorem sum_cos_pow_ring_nonneg {K : ℕ} (hK : 3 ≤ K) (n : ℕ) :
    0 ≤ ∑ m : Fin K, Real.cos (2 * Real.pi * (m.1 : ℝ) / (K : ℝ)) ^ n := by
  rw [sum_cos_pow_ring_eq (by omega) n]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity))

/-! ### Hub-and-Spoke Star Topology -/

/-- Adjacency matrix of the `K`-agent hub-and-spoke star graph with hub `0`. -/
@[nolint defsWithUnderscore]
noncomputable def starAdjacency (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k j ↦
    if k.1 = 0 then (if j.1 = 0 then 0 else 1 / ((K : ℝ) - 1)) else (if j.1 = 0 then 1 else 0)

/-- Definitional expansion of `starAdjacency`. -/
theorem starAdjacency_def (K : ℕ) : starAdjacency K = Matrix.of fun k j ↦
    if k.1 = 0 then (if j.1 = 0 then 0 else 1 / ((K : ℝ) - 1))
    else (if j.1 = 0 then 1 else 0) := by rfl

/-- Entrywise formula for `starAdjacency K`. -/
@[simp] theorem starAdjacency_apply (K : ℕ) (k j : Fin K) : starAdjacency K k j =
    if k.1 = 0 then (if j.1 = 0 then 0 else 1 / ((K : ℝ) - 1))
    else (if j.1 = 0 then 1 else 0) := by simp [starAdjacency]

private lemma starAdjacency_mulVec_hub {K : ℕ} (hK : 2 ≤ K) (v : Fin K → ℝ) :
    (starAdjacency K *ᵥ v) ⟨0, by omega⟩ =
      (1 / ((K : ℝ) - 1)) * ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, v j := by
  let z : Fin K := ⟨0, by omega⟩
  simp only [Matrix.mulVec, dotProduct, starAdjacency_apply, ↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  simp only [show z.1 = 0 from rfl, ↓reduceIte, zero_mul, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [ite_eq_right_iff.mpr fun hj0 ↦ absurd (Fin.ext hj0) (Finset.ne_of_mem_erase hj)]
private lemma starAdjacency_mulVec_spoke {K : ℕ} (hK : 2 ≤ K) (v : Fin K → ℝ)
    {k : Fin K} (hk : k.1 ≠ 0) : (starAdjacency K *ᵥ v) k = v ⟨0, by omega⟩ := by
  let z : Fin K := ⟨0, by omega⟩
  simp only [Matrix.mulVec, dotProduct, starAdjacency_apply, hk, ↓reduceIte]
  rw [Finset.sum_eq_single z (fun j _ hjz ↦ by
    rw [ite_eq_right_iff.mpr fun hj0 ↦ absurd (Fin.ext hj0) hjz, zero_mul])
    (fun hz ↦ False.elim (hz (Finset.mem_univ z)))]; simp [z]

/-- For `2 ≤ K`, `starAdjacency K` is an admissible adjacency matrix. -/
theorem isAdmissibleAdjacency_starAdjacency {K : ℕ} (hK : 2 ≤ K) :
    IsAdmissibleAdjacency (starAdjacency K) := by
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  rw [isAdmissibleAdjacency_iff]
  refine ⟨fun k j ↦ by simp only [starAdjacency_apply]; split_ifs <;> positivity,
    fun k ↦ by simp only [starAdjacency_apply]; split_ifs <;> rfl, fun k ↦ ?_⟩
  rw [show ∑ j : Fin K, starAdjacency K k j = (starAdjacency K *ᵥ fun _ ↦ (1 : ℝ)) k by
    simp [Matrix.mulVec, dotProduct]]
  by_cases hk : k.1 = 0
  · rw [show k = ⟨0, by omega⟩ from Fin.ext hk, starAdjacency_mulVec_hub hK]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega), Nat.cast_one, one_div_mul_cancel hKm1_pos.ne']
  · exact starAdjacency_mulVec_spoke hK (fun _ ↦ 1) hk

/-- For `3 ≤ K`, `starAdjacency K` is non-normal (`A * Aᵀ ≠ Aᵀ * A`). -/
theorem not_normal_starAdjacency {K : ℕ} (hK : 3 ≤ K) :
    starAdjacency K * (starAdjacency K)ᵀ ≠ (starAdjacency K)ᵀ * starAdjacency K := by
  intro hnorm; let z : Fin K := ⟨0, by omega⟩; let u : Fin K := ⟨1, by omega⟩
  have hu := congr_fun₂ hnorm u u
  have hlhs : (starAdjacency K * (starAdjacency K)ᵀ) u u = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z
      (fun j _ hjz ↦ by simp [u, show j.1 ≠ 0 from fun h ↦ hjz (Fin.ext h)])
      (fun hz ↦ False.elim (hz (Finset.mem_univ z)))]; simp [z, u]
  have hrhs : ((starAdjacency K)ᵀ * starAdjacency K) u u = (1 / ((K : ℝ) - 1)) ^ 2 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z
      (fun j _ hjz ↦ by simp [u, show j.1 ≠ 0 from fun h ↦ hjz (Fin.ext h)])
      (fun hz ↦ False.elim (hz (Finset.mem_univ z)))]; simp [z, u, sq]
  rw [hlhs, hrhs] at hu
  have hKm1_ge : (2 : ℝ) ≤ (K : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ K by exact_mod_cast hK]
  have hle : 1 / ((K : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hKm1_ge
  have hpos : 0 ≤ 1 / ((K : ℝ) - 1) := by positivity
  nlinarith

/-- For `2 ≤ K`, `minReEigenvalue (starAdjacency K) = -1`. -/
theorem minReEigenvalue_starAdjacency {K : ℕ} (hK : 2 ≤ K) :
    minReEigenvalue (starAdjacency K) = -1 := by
  have hK0 : 0 < K := Nat.zero_lt_of_lt hK; let z0 : Fin K := ⟨0, hK0⟩
  have hKm1_ne : (K : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  apply le_antisymm
  · let w : Fin K → ℝ := fun k ↦ if k.1 = 0 then 1 else -1
    have hw_eig : starAdjacency K *ᵥ w = (-1 : ℝ) • w := by
      ext k; by_cases hk : k.1 = 0
      · rw [show k = z0 from Fin.ext hk, starAdjacency_mulVec_hub hK]
        have herase : ∀ j ∈ Finset.univ.erase z0, w j = -1 := fun j hj ↦
          ite_eq_right_iff.mpr fun hj0 ↦ absurd (Fin.ext hj0) (Finset.ne_of_mem_erase hj)
        rw [Finset.sum_congr rfl herase, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
        simp only [w, show z0.1 = 0 from rfl, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        field_simp [hKm1_ne]
      · rw [starAdjacency_mulVec_spoke hK w hk]; simp [w, hk]
    have hwℂ : (starAdjacency K).map (algebraMap ℝ ℂ) *ᵥ (fun k ↦ (w k : ℂ)) =
        (-1 : ℂ) • fun k ↦ (w k : ℂ) := by
      ext k; have hk := congr_arg Complex.ofReal (congr_fun hw_eig k)
      have halg : ∀ x : ℝ, (algebraMap ℝ ℂ) x = (x : ℂ) := fun _ ↦ rfl
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, halg, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one] using hk
    have hw_ne : (fun k ↦ (w k : ℂ)) ≠ 0 :=
      fun h0 ↦ one_ne_zero (α := ℂ) (by simpa [w, z0] using congr_fun h0 z0)
    simpa using minReEigenvalue_le_re_of_aeval_charpoly_eq_zero hK0
      (aeval_charpoly_eq_zero_of_mulVec_eq_smul hw_ne hwℂ)
  · obtain ⟨μ, hμ, hre⟩ :=
      exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue hK0 (starAdjacency K)
    obtain ⟨v, hv_ne, heig⟩ := exists_right_eigenvector_of_aeval_charpoly_eq_zero hμ
    have hspoke : ∀ k ∈ Finset.univ.erase z0, μ * v k = v z0 := fun k hk ↦ by
      have hk0 : k.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
      have hrow := (congr_fun heig k).symm
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_eq_single z0
        (fun j _ hjz ↦ by simp [hk0, show j.1 ≠ 0 from fun h ↦ hjz (Fin.ext h)])
        (fun hz ↦ False.elim (hz (Finset.mem_univ z0)))] at hrow
      simpa [hk0, z0] using hrow
    have hhub : μ * v z0 = (1 / ((K : ℂ) - 1)) * ∑ j ∈ Finset.univ.erase z0, v j := by
      have hrow := (congr_fun heig z0).symm
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at hrow
      simp only [Matrix.map_apply, starAdjacency_apply, show z0.1 = 0 from rfl, ↓reduceIte,
        map_zero, zero_mul, zero_add] at hrow
      rw [hrow, Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
        simp [show j.1 ≠ 0 from fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)]
    rw [← hre]; by_cases hv0 : v z0 = 0
    · obtain ⟨k, hk_ne⟩ := Function.ne_iff.mp hv_ne
      have hμk := hspoke k (Finset.mem_erase.mpr ⟨fun hkz ↦ hk_ne (hkz ▸ hv0), Finset.mem_univ k⟩)
      rw [hv0] at hμk; rw [(mul_eq_zero.mp hμk).resolve_right hk_ne]; norm_num
    · have hKm1_c : (K : ℂ) - 1 ≠ 0 := by exact_mod_cast hKm1_ne
      have hμ2 : μ ^ 2 * v z0 = v z0 := by
        calc μ ^ 2 * v z0 = μ * (μ * v z0) := by ring
          _ = (1 / ((K : ℂ) - 1)) * ∑ j ∈ Finset.univ.erase z0, (μ * v j) := by
                rw [hhub, ← mul_assoc, mul_comm μ, mul_assoc, Finset.mul_sum]
          _ = (1 / ((K : ℂ) - 1)) * ∑ _j ∈ Finset.univ.erase z0, v z0 :=
                congr_arg _ (Finset.sum_congr rfl fun j hj ↦ hspoke j hj)
          _ = v z0 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
                  Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
                field_simp [hKm1_c]
      have hfac : (μ - 1) * (μ + 1) * v z0 = 0 := by linear_combination hμ2
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hv0) with h1 | hneg1 <;>
        [rw [sub_eq_zero.mp h1]; rw [add_eq_zero_iff_eq_neg.mp hneg1]] <;> norm_num
private lemma dotProduct_starAdjacency_mulVec {K : ℕ} (hK : 2 ≤ K) (v : Fin K → ℝ) :
    v ⬝ᵥ starAdjacency K *ᵥ v = ((K : ℝ) / ((K : ℝ) - 1)) * v ⟨0, by omega⟩ *
      ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, v j := by
  have hKm1_ne : (K : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  let z : Fin K := ⟨0, by omega⟩
  rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), starAdjacency_mulVec_hub hK]
  have hsp : ∑ k ∈ Finset.univ.erase z, v k * (starAdjacency K *ᵥ v) k =
      (∑ k ∈ Finset.univ.erase z, v k) * v z := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [starAdjacency_mulVec_spoke hK v (fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h))]
  rw [hsp]; field_simp [hKm1_ne]; ring

/-- Smallest symmetric-part eigenvalue `-K / (2 * √(K - 1))` of `starAdjacency K` (`2 ≤ K`). -/
theorem minSymEigenvalue_starAdjacency {K : ℕ} (hK : 2 ≤ K) :
    minSymEigenvalue (starAdjacency K) = -(K : ℝ) / (2 * Real.sqrt ((K : ℝ) - 1)) := by
  have hK0 : 0 < K := Nat.zero_lt_of_lt hK; let z : Fin K := ⟨0, hK0⟩
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  have hsqrt_pos : 0 < Real.sqrt ((K : ℝ) - 1) := Real.sqrt_pos.mpr hKm1_pos
  have hsqrt_sq : Real.sqrt ((K : ℝ) - 1) ^ 2 = (K : ℝ) - 1 := Real.sq_sqrt hKm1_pos.le
  apply le_antisymm
  · let w : Fin K → ℝ := fun k ↦ if k = z then Real.sqrt ((K : ℝ) - 1) else -1
    have hw_z : w z = Real.sqrt ((K : ℝ) - 1) := by simp [w]
    have hw_norm : w ⬝ᵥ w = 2 * ((K : ℝ) - 1) := by
      have hsp1 : ∀ k ∈ Finset.univ.erase z, w k * w k = 1 :=
        fun k hk ↦ by simp [w, Finset.ne_of_mem_erase hk]
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), Finset.sum_congr rfl hsp1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one, hw_z, ← sq, hsqrt_sq]; ring
    have hw_spokes : ∑ j ∈ Finset.univ.erase z, w j = -((K : ℝ) - 1) := by
      rw [Finset.sum_congr rfl (fun j hj ↦ show w j = -1 by simp [w, Finset.ne_of_mem_erase hj]),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hw_quad : w ⬝ᵥ starAdjacency K *ᵥ w =
        (-(K : ℝ) / (2 * Real.sqrt ((K : ℝ) - 1))) * (w ⬝ᵥ w) := by
      rw [dotProduct_starAdjacency_mulVec hK w, hw_spokes, hw_norm, hw_z]
      field_simp [hKm1_pos.ne', hsqrt_pos.ne']; rw [hsqrt_sq]
    have hle := minSymEigenvalue_mul_dotProduct_self_le hK0 (starAdjacency K) w
    rw [hw_quad] at hle; exact le_of_mul_le_mul_right hle (by rw [hw_norm]; positivity)
  · rw [le_minSymEigenvalue_iff hK0]; intro v
    have hinn : ⟪v, (starAdjacency K).toEuclideanLin v⟫_ℝ =
        v.ofLp ⬝ᵥ starAdjacency K *ᵥ v.ofLp := by
      rw [PiLp.inner_apply]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    have hnrm : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, sq]
    rw [hinn, hnrm, dotProduct_starAdjacency_mulVec hK v.ofLp]
    let s : ℝ := ∑ j ∈ Finset.univ.erase z, v.ofLp j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase z) (fun _ ↦ (1 : ℝ)) v.ofLp
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcs
    have hcs' : s ^ 2 ≤ ((K : ℝ) - 1) * ∑ j ∈ Finset.univ.erase z, v.ofLp j ^ 2 := hcs
    have hnorm_split : v.ofLp ⬝ᵥ v.ofLp =
        v.ofLp z ^ 2 + ∑ j ∈ Finset.univ.erase z, v.ofLp j ^ 2 := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]; simp [sq]
    have hsq_ineq : -(2 * Real.sqrt ((K : ℝ) - 1) * v.ofLp z * s) ≤
        ((K : ℝ) - 1) * (v.ofLp ⬝ᵥ v.ofLp) := by
      have hexp : (Real.sqrt ((K : ℝ) - 1) * v.ofLp z + s) ^ 2 =
          ((K : ℝ) - 1) * v.ofLp z ^ 2 + 2 * Real.sqrt ((K : ℝ) - 1) * v.ofLp z * s + s ^ 2 := by
        rw [add_sq, mul_pow, hsqrt_sq]; ring
      rw [hnorm_split]; linarith [sq_nonneg (Real.sqrt ((K : ℝ) - 1) * v.ofLp z + s)]
    have hK_mul := mul_le_mul_of_nonneg_left hsq_ineq (Nat.cast_nonneg K)
    change -(K : ℝ) / (2 * Real.sqrt ((K : ℝ) - 1)) * (v.ofLp ⬝ᵥ v.ofLp) ≤
      (K : ℝ) / ((K : ℝ) - 1) * v.ofLp z * s
    rw [show -(K : ℝ) / (2 * Real.sqrt ((K : ℝ) - 1)) * (v.ofLp ⬝ᵥ v.ofLp) =
        (-(K : ℝ) * (v.ofLp ⬝ᵥ v.ofLp)) / (2 * Real.sqrt ((K : ℝ) - 1)) by ring,
      show (K : ℝ) / ((K : ℝ) - 1) * v.ofLp z * s =
        ((K : ℝ) * v.ofLp z * s) / ((K : ℝ) - 1) by ring,
      div_le_div_iff₀ (mul_pos two_pos hsqrt_pos) hKm1_pos]
    linarith [show -(K : ℝ) * (v.ofLp ⬝ᵥ v.ofLp) * ((K : ℝ) - 1) =
        -((K : ℝ) * (((K : ℝ) - 1) * (v.ofLp ⬝ᵥ v.ofLp))) by ring,
      show (K : ℝ) * v.ofLp z * s * (2 * Real.sqrt ((K : ℝ) - 1)) =
        -((K : ℝ) * -(2 * Real.sqrt ((K : ℝ) - 1) * v.ofLp z * s)) by ring]

/-! ### `K = 5` Star Values and Numerical-Range Witness -/

/-- Specialization `minReEigenvalue (starAdjacency 5) = -1`. -/
theorem minReEigenvalue_starAdjacency_five : minReEigenvalue (starAdjacency 5) = -1 :=
  minReEigenvalue_starAdjacency (by decide)

/-- Specialization `minSymEigenvalue (starAdjacency 5) = -5 / 4`. -/
theorem minSymEigenvalue_starAdjacency_five : minSymEigenvalue (starAdjacency 5) = -5 / 4 := by
  rw [minSymEigenvalue_starAdjacency (by decide), Nat.cast_ofNat,
    show (5 : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Certified threshold `gammaCert (1 / 10) (starAdjacency 5) = 2 / 25`. -/
theorem gammaCert_starAdjacency_five : gammaCert (1 / 10) (starAdjacency 5) = 2 / 25 := by
  rw [gammaCert_def, minSymEigenvalue_starAdjacency_five]; norm_num

/-- Exact critical threshold `gammaStar (1 / 10) (starAdjacency 5) = 1 / 10`. -/
theorem gammaStar_starAdjacency_five : gammaStar (1 / 10) (starAdjacency 5) = 1 / 10 := by
  rw [gammaStar_def, minReEigenvalue_starAdjacency_five]; norm_num

/-- Strict gap `gammaCert < gammaStar` on the `5`-agent star topology at `α_self = 1 / 10`. -/
theorem gammaCert_lt_gammaStar_starAdjacency_five :
    gammaCert (1 / 10) (starAdjacency 5) < gammaStar (1 / 10) (starAdjacency 5) := by
  rw [gammaCert_starAdjacency_five, gammaStar_starAdjacency_five]; norm_num

/-- Concrete `5`-agent star witness with quadratic form strictly below `-1 * (v ⬝ᵥ v)`. -/
theorem exists_vec_starAdjacency_five_quadratic_lt_neg_norm_sq :
    ∃ v : Fin 5 → ℝ, v ≠ 0 ∧ v ⬝ᵥ starAdjacency 5 *ᵥ v = -(5 / 4 : ℝ) * (v ⬝ᵥ v) ∧
      v ⬝ᵥ starAdjacency 5 *ᵥ v < -1 * (v ⬝ᵥ v) := by
  let v : Fin 5 → ℝ := fun k ↦ if k.1 = 0 then 2 else -1
  refine ⟨v, fun h0 ↦ by have := congr_fun h0 0; norm_num [v] at this, ?_, ?_⟩ <;>
    · simp [v, Fin.sum_univ_five, dotProduct, Matrix.mulVec, starAdjacency_apply]; norm_num

/-! ### General `K ≥ 3` Topology Threshold Ordering and Strictness Characterization -/

/-- For `3 ≤ K`, `|minReEigenvalue|` is ordered across Complete, Ring, and Star topologies. -/
theorem abs_minReEigenvalue_complete_le_ring_le_star {K : ℕ} (hK : 3 ≤ K) :
    |minReEigenvalue (completeAdjacency K)| ≤ |minReEigenvalue (ringAdjacency K)| ∧
      |minReEigenvalue (ringAdjacency K)| ≤ |minReEigenvalue (starAdjacency K)| := by
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ K by exact_mod_cast hK]
  have hring_adm := isAdmissibleAdjacency_ringAdjacency hK
  have hring_neg := minReEigenvalue_neg (by omega) hring_adm
  have hring_le := minReEigenvalue_le_neg_inv (by omega) hring_adm
  obtain ⟨z, hz, hre⟩ :=
    exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue (by omega) (ringAdjacency K)
  have hring_le_one : |minReEigenvalue (ringAdjacency K)| ≤ 1 :=
    hre ▸ (Complex.abs_re_le_norm z).trans (hring_adm.norm_le_one_of_aeval_charpoly_eq_zero hz)
  rw [minReEigenvalue_completeAdjacency (by omega), minReEigenvalue_starAdjacency (by omega),
    abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hKm1_pos), abs_of_neg hring_neg]
  refine ⟨by linarith [show -(-1 / ((K : ℝ) - 1)) = 1 / ((K : ℝ) - 1) by ring], ?_⟩
  rwa [← abs_of_neg hring_neg, show |(-1 : ℝ)| = 1 by norm_num]

/-- For `3 ≤ K` and `0 < α_self`, `gammaStar` increases from Star to Ring to Complete. -/
theorem gammaStar_star_le_ring_le_complete {K : ℕ} (hK : 3 ≤ K) {α_self : ℝ} (hα : 0 < α_self) :
    gammaStar α_self (starAdjacency K) ≤ gammaStar α_self (ringAdjacency K) ∧
      gammaStar α_self (ringAdjacency K) ≤ gammaStar α_self (completeAdjacency K) := by
  obtain ⟨hcr, hrs⟩ := abs_minReEigenvalue_complete_le_ring_le_star hK
  have hc_pos : 0 < |minReEigenvalue (completeAdjacency K)| := abs_pos.mpr
    (minReEigenvalue_neg (by omega) (isAdmissibleAdjacency_completeAdjacency (by omega))).ne
  have hr_pos : 0 < |minReEigenvalue (ringAdjacency K)| :=
    abs_pos.mpr (minReEigenvalue_neg (by omega) (isAdmissibleAdjacency_ringAdjacency hK)).ne
  rw [gammaStar_def, gammaStar_def, gammaStar_def]
  exact ⟨div_le_div_of_nonneg_left hα.le hr_pos hrs, div_le_div_of_nonneg_left hα.le hc_pos hcr⟩

/-- Strict threshold separation across Complete, Ring, and Star holds iff `5 ≤ K ∧ Odd K`. -/
theorem gammaStar_star_lt_ring_and_ring_lt_complete_iff {K : ℕ} (hK : 3 ≤ K) {α_self : ℝ}
    (hα : 0 < α_self) :
    (gammaStar α_self (starAdjacency K) < gammaStar α_self (ringAdjacency K) ∧
        gammaStar α_self (ringAdjacency K) < gammaStar α_self (completeAdjacency K)) ↔
      (5 ≤ K ∧ Odd K) := by
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ K by exact_mod_cast hK]
  have hc_abs : |minReEigenvalue (completeAdjacency K)| = 1 / ((K : ℝ) - 1) := by
    rw [minReEigenvalue_completeAdjacency (by omega), neg_div, abs_neg,
      abs_of_pos (div_pos one_pos hKm1_pos)]
  have hs_abs : |minReEigenvalue (starAdjacency K)| = 1 := by
    rw [minReEigenvalue_starAdjacency (by omega)]; norm_num
  have hc_pos : 0 < |minReEigenvalue (completeAdjacency K)| := by rw [hc_abs]; positivity
  have hr_pos : 0 < |minReEigenvalue (ringAdjacency K)| :=
    abs_pos.mpr (minReEigenvalue_neg (by omega) (isAdmissibleAdjacency_ringAdjacency hK)).ne
  have hs_pos : 0 < |minReEigenvalue (starAdjacency K)| := by rw [hs_abs]; norm_num
  rw [gammaStar_def, gammaStar_def, gammaStar_def, div_lt_div_iff_of_pos_left hα hs_pos hr_pos,
    div_lt_div_iff_of_pos_left hα hr_pos hc_pos, hc_abs, hs_abs]
  constructor
  · rintro ⟨hlt1, hgt_inv⟩
    have hodd : Odd K := by
      by_contra hnot_odd; have heven : Even K := Nat.not_odd_iff_even.mp hnot_odd
      have h4 : 4 ≤ K := by obtain ⟨q, rfl⟩ := heven; omega
      rw [minReEigenvalue_ringAdjacency_of_even h4 heven] at hlt1; norm_num at hlt1
    refine ⟨?_, hodd⟩; by_contra hlt5
    have hK3 : K = 3 := by obtain ⟨q, rfl⟩ := hodd; omega
    subst hK3; rw [minReEigenvalue_ringAdjacency_of_odd (K := 3) (by decide) ⟨1, rfl⟩,
      Nat.cast_ofNat, abs_neg, Real.cos_pi_div_three] at hgt_inv; norm_num at hgt_inv
  · rintro ⟨hK5, hodd⟩
    have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpi_lt : Real.pi / (K : ℝ) < Real.pi / 3 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (show 3 < K by omega))
    have hcos_gt : 1 / 2 < Real.cos (Real.pi / (K : ℝ)) := Real.cos_pi_div_three ▸
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hpi_lt
    have hcos_lt : Real.cos (Real.pi / (K : ℝ)) < 1 := Real.cos_zero ▸
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by positivity)
    have hK5' : (5 : ℝ) ≤ K := by exact_mod_cast hK5
    have hinv_le : 1 / ((K : ℝ) - 1) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [minReEigenvalue_ringAdjacency_of_odd hK hodd, abs_neg, abs_of_pos (by linarith)]
    exact ⟨hcos_lt, by linarith⟩

/-- Strict `K = 5` ordering of `|minReEigenvalue|` across Complete, Ring, and Star topologies. -/
theorem abs_minReEigenvalue_five_strict_order :
    |minReEigenvalue (completeAdjacency 5)| < |minReEigenvalue (ringAdjacency 5)| ∧
      |minReEigenvalue (ringAdjacency 5)| < |minReEigenvalue (starAdjacency 5)| := by
  have h := (gammaStar_star_lt_ring_and_ring_lt_complete_iff (K := 5) (by decide) one_pos).mpr
    ⟨by decide, ⟨2, rfl⟩⟩
  rw [gammaStar_def, gammaStar_def, gammaStar_def] at h
  have hc : 0 < |minReEigenvalue (completeAdjacency 5)| := by
    rw [minReEigenvalue_completeAdjacency_five]; norm_num
  have hr : 0 < |minReEigenvalue (ringAdjacency 5)| := abs_pos.mpr
    (minReEigenvalue_neg (by decide) (isAdmissibleAdjacency_ringAdjacency (by decide))).ne
  have hs : 0 < |minReEigenvalue (starAdjacency 5)| := by
    rw [minReEigenvalue_starAdjacency_five]; norm_num
  exact ⟨(one_div_lt_one_div hr hc).mp h.2, (one_div_lt_one_div hs hr).mp h.1⟩

/-! ### `K = 2, 3, 4` Degeneracy Counterexamples (Section 2.4, Corollary 4.6) -/

/-- Counterexample to Section 2.4 for `K = 2`: `ringAdjacency 2` has row sums `1 / 2 ≠ 1`
and therefore fails `IsAdmissibleAdjacency`. -/
theorem not_isAdmissibleAdjacency_ringAdjacency_two :
    ¬ IsAdmissibleAdjacency (ringAdjacency 2) := by
  intro hA
  have hsum := hA.row_sum_eq_one 0
  simp [Fin.sum_univ_two, ringAdjacency_apply] at hsum

/-- Counterexample to Section 2.4 for `K = 2`: `starAdjacency 2` coincides with
`completeAdjacency 2`, hence is symmetric (`A * Aᵀ = Aᵀ * A`), has characteristic polynomial
`(X - 1) * (X + 1)`, and does not admit `0` as an eigenvalue (every non-unit root equals `-1`). -/
theorem starAdjacency_two_degeneracy :
    starAdjacency 2 = completeAdjacency 2 ∧
      (starAdjacency 2).IsSymm ∧
      starAdjacency 2 * (starAdjacency 2)ᵀ = (starAdjacency 2)ᵀ * starAdjacency 2 ∧
      (starAdjacency 2).charpoly = (Polynomial.X - 1) * (Polynomial.X + 1) ∧
      Polynomial.aeval (0 : ℂ) (starAdjacency 2).charpoly ≠ 0 ∧
      ∀ z : ℂ, Polynomial.aeval z (starAdjacency 2).charpoly = 0 → z = 1 ∨ z = -1 := by
  have heq : starAdjacency 2 = completeAdjacency 2 := by
    ext k j; fin_cases k <;> fin_cases j <;>
      norm_num [starAdjacency_apply, completeAdjacency_apply]
  have hsym : (starAdjacency 2).IsSymm := by rw [heq]; exact isSymm_completeAdjacency 2
  have hnorm : starAdjacency 2 * (starAdjacency 2)ᵀ = (starAdjacency 2)ᵀ * starAdjacency 2 := by
    rw [hsym.eq]
  have hcp : (starAdjacency 2).charpoly = (Polynomial.X - 1) * (Polynomial.X + 1) := by
    rw [heq, charpoly_completeAdjacency (by decide)]
    norm_num [Nat.cast_ofNat]
  refine ⟨heq, hsym, hnorm, hcp, ?_, fun z hz ↦ ?_⟩
  · rw [hcp, map_mul]; norm_num
  · rw [hcp, map_mul] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · left; exact sub_eq_zero.mp (by simpa using h1)
    · right; exact add_eq_zero_iff_eq_neg.mp (by simpa using h2)

/-- Counterexample to Corollary 4.6 for `K = 3`: `completeAdjacency 3 = ringAdjacency 3`, so
`gammaStar α_self (completeAdjacency 3) = gammaStar α_self (ringAdjacency 3)`. -/
theorem completeAdjacency_three_eq_ringAdjacency_three (α_self : ℝ) :
    completeAdjacency 3 = ringAdjacency 3 ∧
      gammaStar α_self (completeAdjacency 3) = gammaStar α_self (ringAdjacency 3) := by
  have heq : completeAdjacency 3 = ringAdjacency 3 := by
    ext k j; fin_cases k <;> fin_cases j <;>
      simp [completeAdjacency_apply, ringAdjacency_apply] <;> norm_num
  exact ⟨heq, by rw [heq]⟩

/-- Counterexample to Corollary 4.6 for even `K ≥ 4` (and concretely `K = 4`):
`gammaStar α_self (ringAdjacency K) = gammaStar α_self (starAdjacency K) = α_self`. -/
theorem gammaStar_ring_eq_star_of_even {K : ℕ} (hK : 4 ≤ K) (heven : Even K) (α_self : ℝ) :
    gammaStar α_self (ringAdjacency K) = gammaStar α_self (starAdjacency K) ∧
      gammaStar α_self (starAdjacency K) = α_self := by
  have hr : minReEigenvalue (ringAdjacency K) = -1 :=
    minReEigenvalue_ringAdjacency_of_even hK heven
  have hs : minReEigenvalue (starAdjacency K) = -1 := minReEigenvalue_starAdjacency (by omega)
  rw [gammaStar_def, gammaStar_def, hr, hs]
  norm_num

/-- Concrete `K = 4` equality
`gammaStar α_self (ringAdjacency 4) = gammaStar α_self (starAdjacency 4)`. -/
theorem gammaStar_ring_four_eq_star_four (α_self : ℝ) :
    gammaStar α_self (ringAdjacency 4) = gammaStar α_self (starAdjacency 4) :=
  (gammaStar_ring_eq_star_of_even (by decide) ⟨2, rfl⟩ α_self).1

end Papers.arxiv_2608_09087
