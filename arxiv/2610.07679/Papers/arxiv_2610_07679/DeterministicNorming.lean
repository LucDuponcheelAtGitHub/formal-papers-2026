module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Dai and Andriy Prymak,
   "Sampling discretization of the uniform norm for hyperbolic-cross trigonometric polynomials",
   arXiv:2610.07679v1 (Uniform_discretization_version2.tex), https://arxiv.org/abs/2610.07679v1.
   Original paper copyright (c) 2026 Feng Dai and Andriy Prymak, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07679.SamplingOperators

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit Deterministic Norming Sets for Hyperbolic-Cross Polynomials

Formalizes Section 3 of `Uniform_discretization_version2.tex` (`arXiv:2610.07679`):
1. **Smolyak combination identity**: backward difference operators `diffOp`, simplex and layer
   multi-index sets `simplexSumIndices` and `layerSumIndices` with exact cardinality
   `card_layerSumIndices`, and `smolyak_combination_identity` (`\label{lem:combination}`).
2. **Geometric frequency scales and explicit norming set**: `hcScaleCount`, `hcGeomScale`, and
   `hcExplicitNormingSet` (`\label{eq:generalW}`), together with `card_hcExplicitNormingSet_le`,
   `isNormingSet_hcExplicitNormingSet`, `deterministic_norming_hc` (`\label{thm-1-1}`),
   `exists_deterministic_norming_hc`, and non-vacuity checks.

## Main declarations

- `diffOp`, `diffOp_def`, `diffOp_zero`, `diffOp_succ`, `sum_range_diffOp`.
- `simplexSumIndices`, `simplexSumIndices_def`, `mem_simplexSumIndices`, `layerSumIndices`,
  `layerSumIndices_def`, `mem_layerSumIndices`, `card_layerSumIndices`,
  `smolyak_combination_identity`.
- `hcScaleCount`, `hcScaleCount_def`, `hcGeomScale`, `hcGeomScale_def`,
  `hcExplicitNormingSet`, `hcExplicitNormingSet_def`, `mem_hcExplicitNormingSet`,
  `hcExplicitNormingSet_nonempty`, `card_hcExplicitNormingSet_le`,
  `isNormingSet_hcExplicitNormingSet`, `deterministic_norming_hc`,
  `exists_deterministic_norming_hc`, `deterministic_norming_hc_benchmark`.

## Source correspondence

Corresponds to `Uniform_discretization_version2.tex` (`arXiv:2610.07679`):
- Section 1 (`\label{thm-1-1}`, `\label{eq:generalcard-1-4}`, `\label{eq:generalnorm-1-5}`,
  lines 636–649): `deterministic_norming_hc`, `exists_deterministic_norming_hc`.
- Section 3 (`\label{lem:combination}`, `\label{eq:abstractcombination}`, `\label{decom}`,
  `\label{3-5:eq}`, `\label{3-7-0}`, `\label{3-7}`, `\label{eq:generalcombination}`,
  `\label{3-13}`, `\label{eq:generalW}`, lines 810–1030): `diffOp`, `simplexSumIndices`,
  `layerSumIndices`, `card_layerSumIndices`, `smolyak_combination_identity`, `hcScaleCount`,
  `hcGeomScale`, `hcExplicitNormingSet`, `card_hcExplicitNormingSet_le`,
  `isNormingSet_hcExplicitNormingSet`, `deterministic_norming_hc`.
-/

namespace Papers.arxiv_2610_07679

public section

noncomputable section

open scoped Papers.arxiv_2610_07679

/-! ### 1. Backward Difference Operators, Multi-Index Sets, and Smolyak Identity -/

section SmolyakCombination

/-- First-order backward difference sequence $D_0 = P_0$ and $D_{j+1} = P_{j+1} - P_j$. -/
def diffOp (P : ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)
  | 0 => P 0
  | j + 1 => P (j + 1) - P j

theorem diffOp_def (P : ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) (j : ℕ) :
    diffOp P j = if j = 0 then P 0 else P j - P (j - 1) := by
  cases j with
  | zero => rfl
  | succ k => simp [diffOp]

@[simp, grind =]
theorem diffOp_zero (P : ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    diffOp P 0 = P 0 := by rfl

@[simp, grind =]
theorem diffOp_succ (P : ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) (j : ℕ) :
    diffOp P (j + 1) = P (j + 1) - P j := by rfl

/-- Telescoping sum $\sum_{j=0}^n D_j = P_n$. -/
theorem sum_range_diffOp (P : ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), diffOp P j = P n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, diffOp_succ, add_sub_cancel]

/-- Multi-index simplex $\{\nu \in \mathbb{N}^d : \sum_{i=1}^d \nu_i \le n\}$. -/
def simplexSumIndices (d n : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)).filter fun ν ↦
    ∑ i : Fin d, ν i ≤ n

theorem simplexSumIndices_def (d n : ℕ) :
    simplexSumIndices d n =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)).filter fun ν ↦
        ∑ i : Fin d, ν i ≤ n := by rfl

@[simp, grind =]
theorem mem_simplexSumIndices {d n : ℕ} {ν : Fin d → ℕ} :
    ν ∈ simplexSumIndices d n ↔ ∑ i : Fin d, ν i ≤ n := by
  rw [simplexSumIndices_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h)

/-- Multi-index layer $\{\nu \in \mathbb{N}^d : \sum_{i=1}^d \nu_i = s\}$. -/
def layerSumIndices (d s : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)).filter fun ν ↦
    ∑ i : Fin d, ν i = s

theorem layerSumIndices_def (d s : ℕ) :
    layerSumIndices d s =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)).filter fun ν ↦
        ∑ i : Fin d, ν i = s := by rfl

@[simp, grind =]
theorem mem_layerSumIndices {d s : ℕ} {ν : Fin d → ℕ} :
    ν ∈ layerSumIndices d s ↔ ∑ i : Fin d, ν i = s := by
  rw [layerSumIndices_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h.le)

private lemma sum_simplexSumIndices_eq_sum_layerSumIndices {M : Type*} [AddCommMonoid M]
    (d n : ℕ) (f : (Fin d → ℕ) → M) :
    ∑ ν ∈ simplexSumIndices d n, f ν =
      ∑ s ∈ Finset.range (n + 1), ∑ ν ∈ layerSumIndices d s, f ν := by
  symm
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := simplexSumIndices d n) (t := Finset.range (n + 1)) (g := fun ν : Fin d → ℕ ↦ ∑ i, ν i)
    (fun ν hν ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_simplexSumIndices.mp hν))) f
  refine Eq.trans (Finset.sum_congr rfl fun s hs ↦ ?_) hfib
  congr 1
  ext ν
  simp only [Finset.mem_filter, mem_layerSumIndices, mem_simplexSumIndices]
  rw [Finset.mem_range] at hs
  exact ⟨fun h ↦ ⟨h ▸ Nat.le_of_lt_succ hs, h⟩, fun h ↦ h.2⟩

private lemma sum_range_add_choose (s k : ℕ) :
    ∑ j ∈ Finset.range (s + 1), Nat.choose (j + k) k = Nat.choose (s + k + 1) (k + 1) := by
  induction s with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + k = m + k + 1 by omega,
      add_comm (Nat.choose (m + k + 1) (k + 1)), ← Nat.choose_succ_succ (m + k + 1) k]

/-- Exact stars-and-bars cardinality $|\{\nu \in \mathbb{N}^d : \sum_i \nu_i = s\}| =
\binom{s + d - 1}{d - 1}$ for $d \ge 1$. -/
theorem card_layerSumIndices {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    (layerSumIndices d s).card = Nat.choose (s + d - 1) (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction m generalizing s with
  | zero =>
    have heq : layerSumIndices (0 + 1) s = {fun _ ↦ s} := by
      ext ν
      simp only [mem_layerSumIndices, Finset.mem_singleton, funext_iff]
      simp
    rw [heq, Finset.card_singleton]
    simp
  | succ m ih =>
    have hfib := Finset.card_eq_sum_card_fiberwise (s := layerSumIndices (m + 1 + 1) s)
      (t := Finset.range (s + 1)) (f := fun ν : Fin (m + 1 + 1) → ℕ ↦ ν 0)
      (fun ν hν ↦ by
        rw [Finset.mem_coe, mem_layerSumIndices] at hν
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le
          ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans hν.le))
    have hcard_fib : ∀ a ∈ Finset.range (s + 1),
        ((layerSumIndices (m + 1 + 1) s).filter fun ν ↦ ν 0 = a).card =
          (layerSumIndices (m + 1) (s - a)).card := fun a ha ↦ by
      rw [Finset.mem_range] at ha
      refine Finset.card_bij (fun ν _ j ↦ ν j.succ) ?_ ?_ ?_
      · intro ν hν
        simp only [Finset.mem_filter, mem_layerSumIndices] at hν ⊢
        rw [Fin.sum_univ_succ, hν.2] at hν
        omega
      · intro ν₁ hν₁ ν₂ hν₂ heq
        simp only [Finset.mem_filter] at hν₁ hν₂
        ext i
        refine Fin.cases (by rw [hν₁.2, hν₂.2]) (fun j ↦ congrFun heq j) i
      · intro τ hτ
        simp only [mem_layerSumIndices] at hτ
        refine ⟨Fin.cons a τ, ?_, funext fun j ↦ by simp⟩
        simp only [Finset.mem_filter, mem_layerSumIndices]
        refine ⟨?_, by simp⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        omega
    rw [hfib, Finset.sum_congr rfl hcard_fib]
    simp_rw [ih]
    have hre : ∑ a ∈ Finset.range (s + 1), Nat.choose (s - a + (m + 1) - 1) (m + 1 - 1) =
        ∑ j ∈ Finset.range (s + 1), Nat.choose (j + m) m := by
      have h1 := Finset.sum_range_reflect (fun j ↦ Nat.choose (j + m) m) (s + 1)
      simpa [Nat.add_sub_cancel] using h1
    rw [hre, sum_range_add_choose]
    simp only [Nat.add_sub_cancel]
    congr 1

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]

private lemma coeff_truncPoly {n : ℕ} (a : ℕ → ℂ) (m : ℕ) :
    (∑ r ∈ Finset.range (n + 1), Polynomial.C (a r) * Polynomial.X ^ r).coeff m =
      if m ≤ n then a m else 0 := by
  rw [coeff_finset_sum_poly]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ n
  · have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    rw [Finset.sum_ite_eq (Finset.range (n + 1)) m a]
    simp [hm, hmem]
  · have hnot : m ∉ Finset.range (n + 1) := fun h ↦ hm (Nat.le_of_lt_succ (Finset.mem_range.mp h))
    rw [Finset.sum_ite_eq (Finset.range (n + 1)) m a]
    simp [hm, hnot]

private lemma coeff_one_sub_X_mul_truncPoly {n : ℕ} (a d : ℕ → ℂ)
    (hd0 : d 0 = a 0) (hdsucc : ∀ m, d (m + 1) = a (m + 1) - a m) {m : ℕ} (hm : m ≤ n) :
    ((1 - Polynomial.X) * ∑ r ∈ Finset.range (n + 1), Polynomial.C (a r) * Polynomial.X ^ r).coeff
        m =
      (∑ r ∈ Finset.range (n + 1), Polynomial.C (d r) * Polynomial.X ^ r).coeff m := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub, coeff_truncPoly d m]
  simp only [hm, ↓reduceIte]
  cases m with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, sub_zero, coeff_truncPoly a 0]
    simp [hd0]
  | succ k =>
    have hk : k ≤ n := Nat.le_of_succ_le hm
    rw [Polynomial.coeff_X_mul, coeff_truncPoly a (k + 1), coeff_truncPoly a k]
    simp [hm, hk, hdsucc]

private lemma coeff_mul_eq_of_coeff_le {n : ℕ} {F₁ F₂ G₁ G₂ : Polynomial ℂ}
    (hF : ∀ m ≤ n, F₁.coeff m = F₂.coeff m) (hG : ∀ m ≤ n, G₁.coeff m = G₂.coeff m)
    {m : ℕ} (hm : m ≤ n) : (F₁ * G₁).coeff m = (F₂ * G₂).coeff m := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [hF p.1 (by omega), hG p.2 (by omega)]

private lemma coeff_prod_eq_of_coeff_le {ι : Type*} (s : Finset ι) (n : ℕ)
    (F G : ι → Polynomial ℂ) (h : ∀ i ∈ s, ∀ m ≤ n, (F i).coeff m = (G i).coeff m) :
    ∀ m ≤ n, (∏ i ∈ s, F i).coeff m = (∏ i ∈ s, G i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m _; simp
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_eq_of_coeff_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) hm

private lemma coeff_prod_truncPoly {d n : ℕ} (a : Fin d → ℕ → ℂ) {r : ℕ} (hr : r ≤ n) :
    (∏ i : Fin d, ∑ m ∈ Finset.range (n + 1), Polynomial.C (a i m) * Polynomial.X ^ m).coeff r =
      ∑ ν ∈ layerSumIndices d r, ∏ i : Fin d, a i (ν i) := by
  rw [Finset.prod_univ_sum]
  have hterm : ∀ ν : Fin d → ℕ,
      ∏ i : Fin d, Polynomial.C (a i (ν i)) * Polynomial.X ^ ν i =
        Polynomial.C (∏ i : Fin d, a i (ν i)) * Polynomial.X ^ (∑ i : Fin d, ν i) := fun ν ↦ by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  rw [coeff_finset_sum_poly]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  have hsub : layerSumIndices d r ⊆ Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1) := by
    intro ν hν
    rw [mem_layerSumIndices] at hν
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hle : ν i ≤ ∑ j : Fin d, ν j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [mem_layerSumIndices] at hν
    rw [hν]
    simp
  · intro ν _ hν
    rw [mem_layerSumIndices] at hν
    simp [Ne.symm hν]

/-- Smolyak combination identity (`\label{lem:combination}`, `\label{eq:abstractcombination}`):
for $d \ge 1$, $n \ge d - 1$, and any sequence $P_j : C(\mathbb{T}, \mathbb{C}) \toL[\mathbb{C}]
C(\mathbb{T}, \mathbb{C})$ with backward differences $D_j = \mathrm{diffOp}\,P\,j$,
$$\sum_{|\nu|_1 \le n} D_{\nu_1}^{(1)} \cdots D_{\nu_d}^{(d)} =
\sum_{j=0}^{d-1} (-1)^j \binom{d-1}{j} \sum_{|\nu|_1 = n - j} P_{\nu_1}^{(1)} \cdots
P_{\nu_d}^{(d)}.$$ -/
theorem smolyak_combination_identity {d n : ℕ} (hd : 1 ≤ d) (hn : d - 1 ≤ n)
    (P : ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ)) :
    ∑ ν ∈ simplexSumIndices d n, tensorProdOp (fun i ↦ diffOp P (ν i)) =
      ∑ j ∈ Finset.range d,
        ((-1 : ℂ) ^ j * (Nat.choose (d - 1) j : ℂ)) •
          ∑ ν ∈ layerSumIndices d (n - j), tensorProdOp (fun i ↦ P (ν i)) := by
  refine continuousLinearMap_eq_of_eq_on_trigMonomial fun k ↦ ContinuousMap.ext fun x ↦ ?_
  simp only [sum_apply, smul_apply, ContinuousMap.coe_sum,
    ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    tensorProdOp_trigMonomial]
  let p : Fin d → ℕ → ℂ := fun i m ↦ P m (_root_.fourier (T := 2 * Real.pi) (k i)) (x i)
  let δ : Fin d → ℕ → ℂ :=
    fun i m ↦ diffOp P m (_root_.fourier (T := 2 * Real.pi) (k i)) (x i)
  have hδ0 : ∀ i, δ i 0 = p i 0 := fun i ↦ rfl
  have hδsucc : ∀ i m, δ i (m + 1) = p i (m + 1) - p i m := fun i m ↦ by
    change (P (m + 1) - P m) (_root_.fourier (T := 2 * Real.pi) (k i)) (x i) = _
    rfl
  let Ppoly : Fin d → Polynomial ℂ := fun i ↦
    ∑ m ∈ Finset.range (n + 1), Polynomial.C (p i m) * Polynomial.X ^ m
  let Dpoly : Fin d → Polynomial ℂ := fun i ↦
    ∑ m ∈ Finset.range (n + 1), Polynomial.C (δ i m) * Polynomial.X ^ m
  let S : Polynomial ℂ := ∑ s ∈ Finset.range (n + 1), Polynomial.X ^ s
  have hprod_eq : ∀ m ≤ n,
      ((1 - Polynomial.X) ^ d * ∏ i : Fin d, Ppoly i).coeff m =
        (∏ i : Fin d, Dpoly i).coeff m := by
    have hfac : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ m ≤ n,
        ((1 - Polynomial.X) * Ppoly i).coeff m = (Dpoly i).coeff m := fun i _ _ hm ↦
      coeff_one_sub_X_mul_truncPoly (p i) (δ i) (hδ0 i) (hδsucc i) hm
    have hprod :=
      coeff_prod_eq_of_coeff_le Finset.univ n (fun i ↦ (1 - Polynomial.X) * Ppoly i) Dpoly hfac
    simpa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] using hprod
  have hS_eq :
      (S * (∏ i : Fin d, Dpoly i)).coeff n =
        (S * ((1 - Polynomial.X) ^ d * ∏ i : Fin d, Ppoly i)).coeff n :=
    coeff_mul_eq_of_coeff_le (fun _ _ ↦ rfl) (fun m hm ↦ (hprod_eq m hm).symm) le_rfl
  have hLHS : (S * (∏ i : Fin d, Dpoly i)).coeff n =
      ∑ ν ∈ simplexSumIndices d n, ∏ i : Fin d, δ i (ν i) := by
    rw [show S * (∏ i : Fin d, Dpoly i) =
        ∑ s ∈ Finset.range (n + 1), Polynomial.X ^ s * ∏ i : Fin d, Dpoly i from Finset.sum_mul ..,
      coeff_finset_sum_poly]
    have hterm : ∀ s ∈ Finset.range (n + 1),
        (Polynomial.X ^ s * ∏ i : Fin d, Dpoly i).coeff n =
          (∏ i : Fin d, Dpoly i).coeff (n - s) := fun s hs ↦ by
      rw [Finset.mem_range] at hs
      rw [Polynomial.coeff_X_pow_mul']
      simp [Nat.le_of_lt_succ hs]
    rw [Finset.sum_congr rfl hterm]
    have href := Finset.sum_range_reflect (fun s ↦ (∏ i : Fin d, Dpoly i).coeff s) (n + 1)
    have href' : ∑ s ∈ Finset.range (n + 1), (∏ i : Fin d, Dpoly i).coeff (n - s) =
        ∑ s ∈ Finset.range (n + 1), (∏ i : Fin d, Dpoly i).coeff s := by
      simpa [Nat.add_sub_cancel] using href
    rw [href']
    have hcoeff : ∀ s ∈ Finset.range (n + 1),
        (∏ i : Fin d, Dpoly i).coeff s = ∑ ν ∈ layerSumIndices d s, ∏ i : Fin d, δ i (ν i) :=
      fun s hs ↦ coeff_prod_truncPoly δ (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
    rw [Finset.sum_congr rfl hcoeff, ← sum_simplexSumIndices_eq_sum_layerSumIndices]
  have hRHS : (S * ((1 - Polynomial.X) ^ d * ∏ i : Fin d, Ppoly i)).coeff n =
      ∑ j ∈ Finset.range d, (-1 : ℂ) ^ j * (Nat.choose (d - 1) j : ℂ) *
        ∑ ν ∈ layerSumIndices d (n - j), ∏ i : Fin d, p i (ν i) := by
    have hd_eq : (1 - (Polynomial.X : Polynomial ℂ)) ^ d =
        (1 - Polynomial.X) * (1 - Polynomial.X) ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hgeom : S * (1 - Polynomial.X) = 1 - Polynomial.X ^ (n + 1) := by
      dsimp only [S]
      exact geom_sum_mul_neg Polynomial.X (n + 1)
    have hsplit : S * ((1 - Polynomial.X) ^ d * ∏ i : Fin d, Ppoly i) =
        ((1 - Polynomial.X) ^ (d - 1) * ∏ i : Fin d, Ppoly i) -
          Polynomial.X ^ (n + 1) * ((1 - Polynomial.X) ^ (d - 1) * ∏ i : Fin d, Ppoly i) := by
      rw [hd_eq, ← mul_assoc, ← mul_assoc, hgeom]; ring
    rw [hsplit, Polynomial.coeff_sub]
    have hzero :
        (Polynomial.X ^ (n + 1) * ((1 - Polynomial.X) ^ (d - 1) * ∏ i : Fin d, Ppoly i)).coeff n =
          0 := by
      have hlt : ¬ n + 1 ≤ n := by omega
      rw [Polynomial.coeff_X_pow_mul']
      simp [hlt]
    rw [hzero, sub_zero]
    have hbin : (1 - (Polynomial.X : Polynomial ℂ)) ^ (d - 1) =
        ∑ j ∈ Finset.range d,
          Polynomial.C ((-1 : ℂ) ^ j * (Nat.choose (d - 1) j : ℂ)) * Polynomial.X ^ j := by
      rw [sub_eq_neg_add, add_pow]
      have hdr : d - 1 + 1 = d := Nat.sub_add_cancel hd
      rw [hdr]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow,
        show (-1 : Polynomial ℂ) ^ j = Polynomial.C ((-1 : ℂ) ^ j) by simp,
        show ((Nat.choose (d - 1) j : ℕ) : Polynomial ℂ) =
          Polynomial.C (Nat.choose (d - 1) j : ℂ) by simp]
      simp only [mul_left_comm, mul_comm, map_mul]
    rw [hbin, Finset.sum_mul, coeff_finset_sum_poly]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ n := (Nat.le_pred_of_lt hj).trans hn
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp only [hj_le, ↓reduceIte]
    rw [coeff_prod_truncPoly p (Nat.sub_le n j)]
  rw [← hLHS, ← hRHS, hS_eq]

end SmolyakCombination

/-! ### 2. Geometric Frequency Scales, Explicit Norming Set, and Theorem 1.1 -/

section ExplicitNormingSet

/-- Number of geometric frequency scale steps $r = \lceil (d - 1) / \varepsilon \rceil$. -/
def hcScaleCount (d : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (((d : ℝ) - 1) / ε)

theorem hcScaleCount_def (d : ℕ) (ε : ℝ) :
    hcScaleCount d ε = Nat.ceil (((d : ℝ) - 1) / ε) := by rfl

/-- Geometric frequency scale $M_j = \lceil N^{j / r} \rceil$ for $0 \le j \le r$, truncated to
$N$ for $j > r$. -/
def hcGeomScale (N r j : ℕ) : ℕ :=
  if j ≤ r then Nat.ceil (((N : ℝ) ^ ((r : ℝ)⁻¹)) ^ j) else N

theorem hcGeomScale_def (N r j : ℕ) :
    hcGeomScale N r j = if j ≤ r then Nat.ceil (((N : ℝ) ^ ((r : ℝ)⁻¹)) ^ j) else N := by rfl

/-- Explicit deterministic norming set $W_{d,\varepsilon}(N) \subset \mathbb{T}^d$
(`\label{eq:generalW}`), formed as the union of tensor-product grids $G_{M_{\nu_1}} \times \cdots
\times G_{M_{\nu_d}}$ over all layers $|\nu|_1 = r + d - 1 - j$ for $0 \le j < d$. -/
def hcExplicitNormingSet (d N : ℕ) (ε : ℝ) : Finset (Torus d) :=
  let r := hcScaleCount d ε
  let L := r + d - 1
  @Finset.biUnion _ _ (Classical.decEq (Torus d)) (Finset.range d) fun j ↦
    @Finset.biUnion _ _ (Classical.decEq (Torus d)) (layerSumIndices d (L - j)) fun ν ↦
      Fintype.piFinset fun i : Fin d ↦ samplingGrid (hcGeomScale N r (ν i))

theorem hcExplicitNormingSet_def (d N : ℕ) (ε : ℝ) [DecidableEq (Torus d)] :
    hcExplicitNormingSet d N ε =
      (Finset.range d).biUnion fun j ↦
        (layerSumIndices d (hcScaleCount d ε + d - 1 - j)).biUnion fun ν ↦
          Fintype.piFinset fun i : Fin d ↦
            samplingGrid (hcGeomScale N (hcScaleCount d ε) (ν i)) := by
  ext x
  simp [hcExplicitNormingSet]

@[simp, grind =]
theorem mem_hcExplicitNormingSet {d N : ℕ} {ε : ℝ} {x : Torus d} :
    x ∈ hcExplicitNormingSet d N ε ↔
      ∃ j < d, ∃ ν ∈ layerSumIndices d (hcScaleCount d ε + d - 1 - j),
        ∀ i : Fin d, x i ∈ samplingGrid (hcGeomScale N (hcScaleCount d ε) (ν i)) := by
  simp [hcExplicitNormingSet]

private lemma two_le_hcScaleCount {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 ≤ hcScaleCount d ε := by
  rw [hcScaleCount_def]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hgt : (1 : ℝ) < ((d : ℝ) - 1) / ε := (one_lt_div hε0).mpr (hε1.trans_le hd1)
  exact Nat.lt_ceil.mpr (by exact_mod_cast hgt)

private lemma one_le_hcGeomScale {N : ℕ} (hN : 1 ≤ N) (r j : ℕ) :
    1 ≤ hcGeomScale N r j := by
  rw [hcGeomScale_def]
  split_ifs with h
  · have hq : 1 ≤ ((N : ℝ) ^ ((r : ℝ)⁻¹)) ^ j :=
      one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hN) (by positivity))
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  · exact hN

private lemma hcGeomScale_of_ge {N r j : ℕ} (hr : 1 ≤ r) (hj : r ≤ j) :
    hcGeomScale N r j = N := by
  rw [hcGeomScale_def]
  split_ifs with hle
  · have hjr : j = r := le_antisymm hle hj
    subst hjr
    have hpow : ((N : ℝ) ^ ((j : ℝ)⁻¹)) ^ j = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
        inv_mul_cancel₀ (by positivity), Real.rpow_one]
    rw [hpow, Nat.ceil_natCast]
  · rfl

private lemma hcGeomScale_le_two_mul_rpow {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (m : ℕ) :
    (hcGeomScale N r m : ℝ) ≤ 2 * ((N : ℝ) ^ ((r : ℝ)⁻¹)) ^ m := by
  set q : ℝ := (N : ℝ) ^ ((r : ℝ)⁻¹)
  have hq1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  rw [hcGeomScale_def]
  split_ifs with hm
  · have hqm : 1 ≤ q ^ m := one_le_pow₀ hq1
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  · have hrm : r ≤ m := Nat.le_of_not_ge hm
    have hqr : q ^ r = (N : ℝ) := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
        inv_mul_cancel₀ (by positivity), Real.rpow_one]
    have hqm : (N : ℝ) ≤ q ^ m := hqr ▸ pow_le_pow_right₀ hq1 hrm
    linarith

private lemma choose_le_exp_mul_div_pow (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (Nat.choose a b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  by_cases hab : a < b
  · rw [Nat.choose_eq_zero_of_lt hab, Nat.cast_zero]
    positivity
  · have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hfac : (Nat.choose a b : ℝ) ≤ (a : ℝ) ^ b / (b.factorial : ℝ) := by
      have hdesc : (b.factorial : ℝ) * (Nat.choose a b : ℝ) = (a.descFactorial b : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose a b).symm
      have hle : (a.descFactorial b : ℝ) ≤ (a : ℝ) ^ b := by
        exact_mod_cast Nat.descFactorial_le_pow a b
      have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
      rw [le_div_iff₀ hfac_pos, mul_comm, hdesc]
      exact hle
    have hexp : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ (Real.exp 1) ^ b := by
      have h1 : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp (b : ℝ) :=
        Real.pow_div_factorial_le_exp (b : ℝ) (Nat.cast_nonneg b) b
      have h2 : Real.exp (b : ℝ) = (Real.exp 1) ^ b := by
        rw [← mul_one (b : ℝ), Real.exp_nat_mul]
      exact h1.trans_eq h2
    have hinv : (1 : ℝ) / (b.factorial : ℝ) ≤ (Real.exp 1 / (b : ℝ)) ^ b := by
      rw [div_pow, le_div_iff₀ (pow_pos hb_pos b)]
      simpa [div_eq_mul_inv, mul_comm] using hexp
    have hcomb : (a : ℝ) ^ b / (b.factorial : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
      calc (a : ℝ) ^ b / (b.factorial : ℝ)
          = (a : ℝ) ^ b * (1 / (b.factorial : ℝ)) := by ring
        _ ≤ (a : ℝ) ^ b * (Real.exp 1 / (b : ℝ)) ^ b :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
          rw [← mul_pow]; ring_nf
    exact hfac.trans hcomb

private lemma choose_hc_bound {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) :
    (Nat.choose (hcScaleCount d ε + 2 * d - 2) (d - 1) : ℝ) ≤
      (3 * Real.exp 1 * (1 + ε⁻¹)) ^ (d - 1) := by
  have hb : 1 ≤ d - 1 := by omega
  refine (choose_le_exp_mul_div_pow _ hb).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ (d - 1)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hcast_d : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    have : 1 ≤ d := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  have hcast_top : ((hcScaleCount d ε + 2 * d - 2 : ℕ) : ℝ) =
      (hcScaleCount d ε : ℝ) + 2 * ((d : ℝ) - 1) := by
    have hle : 2 ≤ 2 * d := by omega
    rw [show hcScaleCount d ε + 2 * d - 2 = hcScaleCount d ε + (2 * d - 2) by omega,
      Nat.cast_add, Nat.cast_sub hle]
    push_cast; ring
  have hr_lt : (hcScaleCount d ε : ℝ) < ((d : ℝ) - 1) / ε + 1 := by
    rw [hcScaleCount_def]
    exact Nat.ceil_lt_add_one (by positivity)
  have hfrac : ((hcScaleCount d ε + 2 * d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ≤
      3 * (1 + ε⁻¹) := by
    rw [hcast_d, hcast_top, div_le_iff₀ hd1_pos]
    have hε_nonneg : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε0.le
    nlinarith [div_mul_cancel₀ ((d : ℝ) - 1) hε0.ne', mul_inv_cancel₀ hε0.ne']
  calc Real.exp 1 * ((hcScaleCount d ε + 2 * d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)
      = Real.exp 1 * (((hcScaleCount d ε + 2 * d - 2 : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) := by ring
    _ ≤ Real.exp 1 * (3 * (1 + ε⁻¹)) :=
        mul_le_mul_of_nonneg_left hfrac (Real.exp_pos 1).le
    _ = 3 * Real.exp 1 * (1 + ε⁻¹) := by ring

private lemma nat_le_two_pow_pred {d : ℕ} (hd : 1 ≤ d) : d ≤ 2 ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : k + 1 ≤ 2 ^ k := by simpa using ih (by omega)
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    simp only [Nat.add_sub_cancel] at hk ⊢
    calc k + 1 + 1 ≤ 2 ^ k + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag ih' hs0 (ha0.trans hag)

private lemma prod_lt_prod_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hag := hfg a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using hag
    · have ih' := ih hs_ne (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      have hs0 : 0 < ∏ i ∈ s, f i :=
        Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact mul_lt_mul' hag.le ih' hs0.le (ha0.trans hag)

/-- Cardinality estimate `\label{eq:generalcard-1-4}`:
$|W_{d,\varepsilon}(N)| \le (1152(1 + \varepsilon^{-1}))^{d-1} N^{1+\varepsilon}$
for all $d \ge 2$, $N \ge 2$, and $\varepsilon \in (0, 1)$. -/
theorem card_hcExplicitNormingSet_le {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((hcExplicitNormingSet d N ε).card : ℝ) ≤
      (1152 * (1 + ε⁻¹)) ^ (d - 1) * (N : ℝ) ^ (1 + ε) := by
  classical
  set r := hcScaleCount d ε
  set L := r + d - 1
  set q : ℝ := (N : ℝ) ^ ((r : ℝ)⁻¹)
  have hr2 : 2 ≤ r := two_le_hcScaleCount hd hε0 hε1
  have hr1 : 1 ≤ r := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hq1 : 1 ≤ q := Real.one_le_rpow hN_ge1 (by positivity)
  have hqr : q ^ r = (N : ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  have hq_eps : q ^ (d - 1) ≤ (N : ℝ) ^ ε := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hr_ge : ((d : ℝ) - 1) / ε ≤ (r : ℝ) := by
      dsimp only [r]; rw [hcScaleCount_def]; exact Nat.le_ceil _
    rw [inv_mul_eq_div, hd1, div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ))]
    calc (d : ℝ) - 1 = (((d : ℝ) - 1) / ε) * ε := by field_simp [hε0.ne']
      _ ≤ (r : ℝ) * ε := mul_le_mul_of_nonneg_right hr_ge hε0.le
      _ = ε * (r : ℝ) := mul_comm _ _
  have hbox_card : ∀ j ∈ Finset.range d, ∀ ν ∈ layerSumIndices d (L - j),
      ((Fintype.piFinset fun i : Fin d ↦ samplingGrid (hcGeomScale N r (ν i))).card : ℝ) ≤
        (8 : ℝ) ^ d * (N : ℝ) ^ (1 + ε) := fun j hj ν hν ↦ by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hfac : ∀ i : Fin d,
        ((samplingGrid (hcGeomScale N r (ν i))).card : ℝ) ≤ 8 * q ^ (ν i) := fun i ↦ by
      rw [card_samplingGrid (one_le_hcGeomScale hN1 r (ν i)), Nat.cast_mul, Nat.cast_ofNat]
      linarith [hcGeomScale_le_two_mul_rpow hN1 hr1 (ν i)]
    have hprod : ∏ i : Fin d, ((samplingGrid (hcGeomScale N r (ν i))).card : ℝ) ≤
        ∏ i : Fin d, (8 * q ^ (ν i)) :=
      prod_le_prod_nonneg Finset.univ (fun i _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hfac i)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, mem_layerSumIndices.mp hν] at hprod
    have hq_pow : q ^ (L - j) ≤ (N : ℝ) ^ (1 + ε) := by
      calc q ^ (L - j) ≤ q ^ L := pow_le_pow_right₀ hq1 (Nat.sub_le L j)
        _ = q ^ r * q ^ (d - 1) := by
          rw [show L = r + (d - 1) by omega, pow_add]
        _ ≤ (N : ℝ) * (N : ℝ) ^ ε := by
          rw [hqr]; exact mul_le_mul_of_nonneg_left hq_eps hNpos.le
        _ = (N : ℝ) ^ (1 + ε) := by
          rw [Real.rpow_add hNpos, Real.rpow_one]
    exact hprod.trans (mul_le_mul_of_nonneg_left hq_pow (by positivity))
  have hcard_nat : (hcExplicitNormingSet d N ε).card ≤
      ∑ j ∈ Finset.range d, ∑ ν ∈ layerSumIndices d (L - j),
        (Fintype.piFinset fun i : Fin d ↦ samplingGrid (hcGeomScale N r (ν i))).card := by
    rw [hcExplicitNormingSet_def]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ Finset.card_biUnion_le)
  have hcard_real : ((hcExplicitNormingSet d N ε).card : ℝ) ≤
      (d : ℝ) * (8 : ℝ) ^ d * (Nat.choose (r + 2 * d - 2) (d - 1) : ℝ) * (N : ℝ) ^ (1 + ε) := by
    have hcast : ((hcExplicitNormingSet d N ε).card : ℝ) ≤
        ∑ j ∈ Finset.range d, ∑ ν ∈ layerSumIndices d (L - j),
          ((Fintype.piFinset fun i : Fin d ↦ samplingGrid (hcGeomScale N r (ν i))).card : ℝ) := by
      exact_mod_cast hcard_nat
    refine hcast.trans ?_
    have hsum1 : ∀ j ∈ Finset.range d,
        ∑ ν ∈ layerSumIndices d (L - j),
          ((Fintype.piFinset fun i : Fin d ↦ samplingGrid (hcGeomScale N r (ν i))).card : ℝ) ≤
          (Nat.choose (r + 2 * d - 2) (d - 1) : ℝ) * ((8 : ℝ) ^ d * (N : ℝ) ^ (1 + ε)) :=
      fun j hj ↦ by
        refine (Finset.sum_le_sum fun ν hν ↦ hbox_card j hj ν hν).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_layerSumIndices (by omega : 1 ≤ d)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.choose_le_choose (d - 1) (by omega : L - j + d - 1 ≤ r + 2 * d - 2)
    refine (Finset.sum_le_sum hsum1).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [le_refl ((d : ℝ) * (Nat.choose (r + 2 * d - 2) (d - 1) : ℝ) *
      ((8 : ℝ) ^ d * (N : ℝ) ^ (1 + ε)))]
  have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
    exact_mod_cast nat_le_two_pow_pred (by omega : 1 ≤ d)
  have h8_le : (8 : ℝ) ^ d ≤ (64 : ℝ) ^ (d - 1) := by
    have h1 : (8 : ℝ) ≤ (8 : ℝ) ^ (d - 1) :=
      le_self_pow₀ (by norm_num) (by omega : d - 1 ≠ 0)
    calc (8 : ℝ) ^ d = 8 * (8 : ℝ) ^ (d - 1) := by
          conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
      _ ≤ (8 : ℝ) ^ (d - 1) * (8 : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (64 : ℝ) ^ (d - 1) := by rw [← mul_pow]; norm_num
  have hbin := choose_hc_bound hd hε0
  have hexp_lt : 384 * Real.exp 1 ≤ 1152 := by linarith [Real.exp_one_lt_d9]
  calc ((hcExplicitNormingSet d N ε).card : ℝ)
      ≤ (d : ℝ) * (8 : ℝ) ^ d * (Nat.choose (r + 2 * d - 2) (d - 1) : ℝ) *
          (N : ℝ) ^ (1 + ε) := hcard_real
    _ ≤ (2 : ℝ) ^ (d - 1) * (64 : ℝ) ^ (d - 1) * (3 * Real.exp 1 * (1 + ε⁻¹)) ^ (d - 1) *
          (N : ℝ) ^ (1 + ε) := by
        gcongr
    _ = (384 * Real.exp 1 * (1 + ε⁻¹)) ^ (d - 1) * (N : ℝ) ^ (1 + ε) := by
        rw [← mul_pow, ← mul_pow]
        congr 2; ring
    _ ≤ (1152 * (1 + ε⁻¹)) ^ (d - 1) * (N : ℝ) ^ (1 + ε) := by
        gcongr

private lemma diffOp_hcGeomScale_fourier_eq_zero {N r j : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hj : 1 ≤ j) {k : ℤ} (hk : (|k| : ℝ) ≤ ((N : ℝ) ^ ((r : ℝ)⁻¹)) ^ (j - 1)) :
    diffOp (fun m ↦ samplingOp (hcGeomScale N r m)) j (_root_.fourier (T := 2 * Real.pi) k) =
      0 := by
  set q : ℝ := (N : ℝ) ^ ((r : ℝ)⁻¹)
  have hq1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
  rw [hj_eq, diffOp_succ, sub_apply]
  by_cases hjr : j ≤ r
  · have hk_prev : |k| ≤ (hcGeomScale N r (j - 1) : ℤ) := by
      have hceil : q ^ (j - 1) ≤ (hcGeomScale N r (j - 1) : ℝ) := by
        rw [hcGeomScale_def]
        simp only [show j - 1 ≤ r by omega, ↓reduceIte]
        exact Nat.le_ceil _
      exact_mod_cast hk.trans hceil
    have hk_curr : |k| ≤ (hcGeomScale N r j : ℤ) := by
      have hpow : q ^ (j - 1) ≤ q ^ j := pow_le_pow_right₀ hq1 (Nat.sub_le j 1)
      have hceil : q ^ j ≤ (hcGeomScale N r j : ℝ) := by
        rw [hcGeomScale_def]
        simp only [hjr, ↓reduceIte]
        exact Nat.le_ceil _
      exact_mod_cast hk.trans (hpow.trans hceil)
    rw [show j - 1 + 1 = j by omega,
      samplingOp_fourier (one_le_hcGeomScale hN r j) hk_curr,
      samplingOp_fourier (one_le_hcGeomScale hN r (j - 1)) hk_prev, sub_self]
  · have hge : r ≤ j - 1 := by omega
    rw [show j - 1 + 1 = j by omega, hcGeomScale_of_ge hr (by omega : r ≤ j),
      hcGeomScale_of_ge hr hge, sub_self]

private lemma tensorProdOp_diffOp_trigMonomial_eq_zero_of_lt_sum {d N : ℕ} (hd : 2 ≤ d)
    (hN : 2 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ν : Fin d → ℕ}
    (hν : hcScaleCount d ε + d - 1 < ∑ i : Fin d, ν i)
    {k : Fin d → ℤ} (hk : k ∈ hyperbolicCross N d) :
    tensorProdOp (fun i ↦ diffOp (fun m ↦ samplingOp (hcGeomScale N (hcScaleCount d ε) m)) (ν i))
      (trigMonomial k) = 0 := by
  set r := hcScaleCount d ε
  set q : ℝ := (N : ℝ) ^ ((r : ℝ)⁻¹)
  have hr2 : 2 ≤ r := two_le_hcScaleCount hd hε0 hε1
  have hr1 : 1 ≤ r := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hq_gt1 : 1 < q := Real.one_lt_rpow hN_gt1 (by positivity)
  have hq_pos : 0 < q := by linarith
  have hqr : q ^ r = (N : ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N), inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  by_contra hneq
  have hex : ∃ x : Torus d,
      tensorProdOp (fun i ↦ diffOp (fun m ↦ samplingOp (hcGeomScale N r m)) (ν i))
        (trigMonomial k) x ≠ 0 := by
    by_contra! hall
    exact hneq (ContinuousMap.ext hall)
  obtain ⟨x, hx⟩ := hex
  rw [tensorProdOp_trigMonomial] at hx
  have hfac : ∀ i : Fin d,
      diffOp (fun m ↦ samplingOp (hcGeomScale N r m)) (ν i)
        (_root_.fourier (T := 2 * Real.pi) (k i)) ≠ 0 := fun i heq ↦
    hx (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [heq]))
  have hlt : ∀ i : Fin d, q ^ (ν i) < q * max (|(k i : ℝ)|) 1 := fun i ↦ by
    rcases Nat.eq_zero_or_pos (ν i) with h0 | hpos
    · rw [h0, pow_zero]
      exact hq_gt1.trans_le (le_mul_of_one_le_right hq_pos.le (le_max_right _ _))
    · have hkgt : q ^ (ν i - 1) < |(k i : ℝ)| := by
        by_contra! hle
        exact hfac i (diffOp_hcGeomScale_fourier_eq_zero hN1 hr1 hpos hle)
      have hmul : q * q ^ (ν i - 1) < q * |(k i : ℝ)| := mul_lt_mul_of_pos_left hkgt hq_pos
      have hpow : q ^ (ν i) = q * q ^ (ν i - 1) := by
        conv_lhs => rw [show ν i = 1 + (ν i - 1) by omega, pow_add, pow_one]
      rw [hpow]
      exact hmul.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hq_pos.le)
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hprod_lt : ∏ i : Fin d, q ^ (ν i) < ∏ i : Fin d, (q * max (|(k i : ℝ)|) 1) :=
    prod_lt_prod_pos hne (fun i _ ↦ pow_pos hq_pos _) fun i _ ↦ hlt i
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hprod_lt
  have hhc : ∏ i : Fin d, max (|(k i : ℝ)|) 1 ≤ (N : ℝ) := by
    have hnat := mem_hyperbolicCross.mp hk
    have hcast : ((∏ i : Fin d, max (k i).natAbs 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    refine le_trans (le_of_eq ?_) hcast
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_max, Nat.cast_one, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hpow_lt : q ^ (∑ i : Fin d, ν i) < q ^ (r + d) := by
    calc q ^ (∑ i : Fin d, ν i)
        < q ^ d * ∏ i : Fin d, max (|(k i : ℝ)|) 1 := hprod_lt
      _ ≤ q ^ d * (N : ℝ) := mul_le_mul_of_nonneg_left hhc (by positivity)
      _ = q ^ (r + d) := by rw [← hqr, pow_add, mul_comm]
  have hsum_lt : ∑ i : Fin d, ν i < r + d := (pow_lt_pow_iff_right₀ hq_gt1).mp hpow_lt
  omega

private lemma hcExplicitNormingSet_reproduce_sum {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {f : C(Torus d, ℂ)} (hf : f ∈ hcTrigPolySpace N d) :
    f =
      ∑ ν ∈ simplexSumIndices d (hcScaleCount d ε + d - 1),
        tensorProdOp
          (fun i ↦ diffOp (fun m ↦ samplingOp (hcGeomScale N (hcScaleCount d ε) m)) (ν i)) f := by
  set r := hcScaleCount d ε
  set L := r + d - 1
  set T : ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ) := fun m ↦ samplingOp (hcGeomScale N r m)
  set Δ : ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ) := diffOp T
  have hr2 : 2 ≤ r := two_le_hcScaleCount hd hε0 hε1
  have hr1 : 1 ≤ r := by omega
  have hN1 : 1 ≤ N := by omega
  have hmono : ∀ k ∈ hyperbolicCross N d,
      trigMonomial k = ∑ ν ∈ simplexSumIndices d L, tensorProdOp (fun i ↦ Δ (ν i))
        (trigMonomial k) := fun k hk ↦ by
    set Box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range (r + 1)
    have hbox : trigMonomial k = ∑ ν ∈ Box, tensorProdOp (fun i ↦ Δ (ν i)) (trigMonomial k) := by
      ext x
      rw [trigMonomial_apply, ContinuousMap.coe_sum, Finset.sum_apply]
      simp_rw [tensorProdOp_trigMonomial]
      have hprod_sum :
          (∏ i : Fin d, ∑ m ∈ Finset.range (r + 1),
            Δ m (_root_.fourier (T := 2 * Real.pi) (k i)) (x i)) =
            ∑ ν ∈ Box, ∏ i : Fin d, Δ (ν i) (_root_.fourier (T := 2 * Real.pi) (k i)) (x i) := by
        dsimp only [Box]
        exact Finset.prod_univ_sum (t := fun _ : Fin d ↦ Finset.range (r + 1))
          (f := fun i m ↦ Δ m (_root_.fourier (T := 2 * Real.pi) (k i)) (x i))
      rw [← hprod_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsum_Δ :
          (∑ m ∈ Finset.range (r + 1), Δ m (_root_.fourier (T := 2 * Real.pi) (k i)) (x i)) =
            T r (_root_.fourier (T := 2 * Real.pi) (k i)) (x i) := by
        have hsum_op := sum_range_diffOp T r
        have happ := congrArg (fun L : C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ) ↦
          L (_root_.fourier (T := 2 * Real.pi) (k i)) (x i)) hsum_op
        simpa [sum_apply, ContinuousMap.coe_sum, Finset.sum_apply] using happ
      rw [hsum_Δ]
      dsimp only [T]
      rw [hcGeomScale_of_ge hr1 le_rfl]
      have hki : |k i| ≤ (N : ℤ) := by
        have hbox_k := mem_boxSpectrum.mp (hyperbolicCross_subset_boxSpectrum N d hk) i
        rw [← Int.natCast_natAbs]
        exact Nat.cast_le.mpr hbox_k
      rw [samplingOp_fourier hN1 hki]
    have hsub1 : Box ∩ simplexSumIndices d L ⊆ Box := Finset.inter_subset_left
    have hsub2 : Box ∩ simplexSumIndices d L ⊆ simplexSumIndices d L := Finset.inter_subset_right
    have h1 : ∑ ν ∈ Box ∩ simplexSumIndices d L,
        tensorProdOp (fun i ↦ Δ (ν i)) (trigMonomial k) =
        ∑ ν ∈ Box, tensorProdOp (fun i ↦ Δ (ν i)) (trigMonomial k) := by
      refine Finset.sum_subset hsub1 fun ν hνB hνI ↦ ?_
      have hnot : ν ∉ simplexSumIndices d L := fun h ↦ hνI (Finset.mem_inter.mpr ⟨hνB, h⟩)
      rw [mem_simplexSumIndices, not_le] at hnot
      exact tensorProdOp_diffOp_trigMonomial_eq_zero_of_lt_sum hd hN hε0 hε1 hnot hk
    have h2 : ∑ ν ∈ Box ∩ simplexSumIndices d L,
        tensorProdOp (fun i ↦ Δ (ν i)) (trigMonomial k) =
        ∑ ν ∈ simplexSumIndices d L, tensorProdOp (fun i ↦ Δ (ν i)) (trigMonomial k) := by
      refine Finset.sum_subset hsub2 fun ν hνS hνI ↦ ?_
      have hnot : ν ∉ Box := fun h ↦ hνI (Finset.mem_inter.mpr ⟨h, hνS⟩)
      rw [Fintype.mem_piFinset, not_forall] at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      rw [Finset.mem_range, not_lt] at hi₀
      have hΔ0 : Δ (ν i₀) = 0 := by
        have hpos : 1 ≤ ν i₀ := by omega
        have hsucc : ν i₀ = (ν i₀ - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        rw [hsucc]
        dsimp only [Δ, T]
        rw [diffOp_succ, show ν i₀ - 1 + 1 = ν i₀ by omega,
          hcGeomScale_of_ge hr1 (by omega : r ≤ ν i₀),
          hcGeomScale_of_ge hr1 (by omega : r ≤ ν i₀ - 1), sub_self]
      have hupd : (fun i ↦ Δ (ν i)) = Function.update (fun i ↦ Δ (ν i)) i₀ 0 := by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [hΔ0]
        · simp [hi]
      rw [hupd, tensorProdOp_update_zero, zero_apply]
    conv_lhs => rw [hbox, ← h1, h2]
  rw [hcTrigPolySpace_def, mem_trigPolySpace_iff_exists_sum] at hf
  obtain ⟨c, rfl⟩ := hf
  simp_rw [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.smul_sum, ← hmono k hk]

/-- Norming constant bound `\label{eq:generalnorm-1-5}`: for $d \ge 2$, $N \ge 2$, and
$\varepsilon \in (0, 1)$, $W_{d,\varepsilon}(N)$ is a norming set for $\mathcal{T}(N, d)$ with
constant $(54 e (1 + \varepsilon^{-1}))^{d - 1}$. -/
theorem isNormingSet_hcExplicitNormingSet {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ)) (hcExplicitNormingSet d N ε)
      ((54 * Real.exp 1 * (1 + ε⁻¹)) ^ (d - 1)) := by
  rw [isNormingSet_def]
  intro f hf
  rw [SetLike.mem_coe] at hf
  set r := hcScaleCount d ε
  set L := r + d - 1
  set W := hcExplicitNormingSet d N ε
  set T : ℕ → C(Torus1, ℂ) →L[ℂ] C(Torus1, ℂ) := fun m ↦ samplingOp (hcGeomScale N r m)
  have hr2 : 2 ≤ r := two_le_hcScaleCount hd hε0 hε1
  have hN1 : 1 ≤ N := by omega
  have hf_rep : f =
      ∑ j ∈ Finset.range d,
        ((-1 : ℂ) ^ j * (Nat.choose (d - 1) j : ℂ)) •
          ∑ ν ∈ layerSumIndices d (L - j), tensorProdOp (fun i ↦ T (ν i)) f := by
    have h1 := hcExplicitNormingSet_reproduce_sum hd hN hε0 hε1 hf
    have hcomb := smolyak_combination_identity (by omega : 1 ≤ d) (by omega : d - 1 ≤ L) T
    have happ := congrArg (fun Op : C(Torus d, ℂ) →L[ℂ] C(Torus d, ℂ) ↦ Op f) hcomb
    simp only [sum_apply, smul_apply] at happ
    exact h1.trans happ
  have hgrid : ∀ j ∈ Finset.range d, ∀ ν ∈ layerSumIndices d (L - j),
      ‖tensorProdOp (fun i ↦ T (ν i)) f‖ ≤ (3 : ℝ) ^ d * supNormOn W f := fun j hj ν hν ↦ by
    have hstab := norm_tensorProdOp_samplingOp_le
      (n := fun i ↦ hcGeomScale N r (ν i)) (fun i ↦ one_le_hcGeomScale hN1 r (ν i)) f
    refine hstab.trans (mul_le_mul_of_nonneg_left (supNormOn_mono (fun x hx ↦ ?_) f)
      (by positivity))
    rw [Fintype.mem_piFinset] at hx
    exact mem_hcExplicitNormingSet.mpr ⟨j, Finset.mem_range.mp hj, ν, hν, hx⟩
  have hnorm_le : ‖f‖ ≤
      (2 : ℝ) ^ (d - 1) * (3 : ℝ) ^ d *
        (Nat.choose (r + 2 * d - 2) (d - 1) : ℝ) * supNormOn W f := by
    conv_lhs => rw [hf_rep]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range d,
        ‖((-1 : ℂ) ^ j * (Nat.choose (d - 1) j : ℂ)) •
          ∑ ν ∈ layerSumIndices d (L - j), tensorProdOp (fun i ↦ T (ν i)) f‖ ≤
          (Nat.choose (d - 1) j : ℝ) *
            ((Nat.choose (r + 2 * d - 2) (d - 1) : ℝ) * ((3 : ℝ) ^ d * supNormOn W f)) :=
      fun j hj ↦ by
        rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun ν hν ↦ hgrid j hj ν hν).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_layerSumIndices (by omega : 1 ≤ d)]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (supNormOn_nonneg W f))
        exact_mod_cast Nat.choose_le_choose (d - 1) (by omega : L - j + d - 1 ≤ r + 2 * d - 2)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hbinom : ∑ j ∈ Finset.range d, (Nat.choose (d - 1) j : ℝ) = (2 : ℝ) ^ (d - 1) := by
      have h := Nat.sum_range_choose (d - 1)
      have hdr : d - 1 + 1 = d := Nat.sub_add_cancel (by omega : 1 ≤ d)
      rw [hdr] at h
      exact_mod_cast h
    rw [hbinom]
    linarith [le_refl ((2 : ℝ) ^ (d - 1) * (3 : ℝ) ^ d *
      (Nat.choose (r + 2 * d - 2) (d - 1) : ℝ) * supNormOn W f)]
  have h3_le : (3 : ℝ) ^ d ≤ (9 : ℝ) ^ (d - 1) := by
    have h1 : (3 : ℝ) ≤ (3 : ℝ) ^ (d - 1) :=
      le_self_pow₀ (by norm_num) (by omega : d - 1 ≠ 0)
    calc (3 : ℝ) ^ d = 3 * (3 : ℝ) ^ (d - 1) := by
          conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
      _ ≤ (3 : ℝ) ^ (d - 1) * (3 : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (9 : ℝ) ^ (d - 1) := by rw [← mul_pow]; norm_num
  have hbin := choose_hc_bound hd hε0
  have hW_nonneg : 0 ≤ supNormOn W f := supNormOn_nonneg W f
  calc ‖f‖
      ≤ (2 : ℝ) ^ (d - 1) * (3 : ℝ) ^ d *
          (Nat.choose (r + 2 * d - 2) (d - 1) : ℝ) * supNormOn W f := hnorm_le
    _ ≤ (2 : ℝ) ^ (d - 1) * (9 : ℝ) ^ (d - 1) *
          (3 * Real.exp 1 * (1 + ε⁻¹)) ^ (d - 1) * supNormOn W f := by
        gcongr
    _ = (54 * Real.exp 1 * (1 + ε⁻¹)) ^ (d - 1) * supNormOn W f := by
        rw [← mul_pow, ← mul_pow]
        congr 2; ring

/-- For $d \ge 2$, $N \ge 2$, and $\varepsilon \in (0, 1)$, the explicit norming set
$W_{d,\varepsilon}(N)$ is nonempty. -/
theorem hcExplicitNormingSet_nonempty {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : (hcExplicitNormingSet d N ε).Nonempty :=
  isNormingSet_hcTrigPolySpace_nonempty (by omega : 1 ≤ N)
    (isNormingSet_hcExplicitNormingSet hd hN hε0 hε1)

/-- Theorem 1.1 (`\label{thm-1-1}`): explicit deterministic norming set for hyperbolic-cross
trigonometric polynomials $\mathcal{T}(N, d)$ with cardinality at most
$(C_1(1 + \varepsilon^{-1}))^{d-1} N^{1+\varepsilon}$ and norming constant at most
$(C_2(1 + \varepsilon^{-1}))^{d-1}$. -/
theorem deterministic_norming_hc :
    ∃ C₁ ≥ (1 : ℝ), ∃ C₂ ≥ (1 : ℝ),
      ∀ {d N : ℕ}, 2 ≤ d → 2 ≤ N → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        let W := hcExplicitNormingSet d N ε
        (W.card : ℝ) ≤ (C₁ * (1 + ε⁻¹)) ^ (d - 1) * (N : ℝ) ^ (1 + ε) ∧
          IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ)) W
            ((C₂ * (1 + ε⁻¹)) ^ (d - 1)) := by
  refine ⟨1152, by norm_num, 54 * Real.exp 1, ?_, fun {d N} hd hN {ε} hε0 hε1 ↦ ?_⟩
  · linarith [Real.add_one_le_exp (1 : ℝ)]
  · exact ⟨card_hcExplicitNormingSet_le hd hN hε0 hε1,
      isNormingSet_hcExplicitNormingSet hd hN hε0 hε1⟩

/-- Existential form of Theorem 1.1 (`\label{thm-1-1}`). -/
theorem exists_deterministic_norming_hc :
    ∃ C₁ ≥ (1 : ℝ), ∃ C₂ ≥ (1 : ℝ),
      ∀ {d N : ℕ}, 2 ≤ d → 2 ≤ N → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ W : Finset (Torus d),
          (W.card : ℝ) ≤ (C₁ * (1 + ε⁻¹)) ^ (d - 1) * (N : ℝ) ^ (1 + ε) ∧
          IsNormingSet (hcTrigPolySpace N d : Set C(Torus d, ℂ)) W
            ((C₂ * (1 + ε⁻¹)) ^ (d - 1)) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hmain⟩ := deterministic_norming_hc
  exact ⟨C₁, hC₁, C₂, hC₂,
    fun {d N} hd hN {ε} hε0 hε1 ↦ ⟨hcExplicitNormingSet _ _ _, hmain hd hN hε0 hε1⟩⟩

/-- Non-vacuous benchmark check for `d = 2`, `N = 2`, `ε = 1 / 2`: `hcExplicitNormingSet` is
nonempty, has scale count $r = 2$, and satisfies the explicit cardinality and norming bounds. -/
theorem deterministic_norming_hc_benchmark :
    let W := hcExplicitNormingSet 2 2 (1 / 2 : ℝ)
    hcScaleCount 2 (1 / 2 : ℝ) = 2 ∧
      W.Nonempty ∧
      (W.card : ℝ) ≤ (1152 * 3) * (2 : ℝ) ^ (3 / 2 : ℝ) ∧
      IsNormingSet (hcTrigPolySpace 2 2 : Set C(Torus 2, ℂ)) W (54 * Real.exp 1 * 3) := by
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hr : hcScaleCount 2 (1 / 2 : ℝ) = 2 := by
    rw [hcScaleCount_def]
    norm_num
  have hne := hcExplicitNormingSet_nonempty (d := 2) (N := 2) (by decide) (by decide) hε0 hε1
  have hcard := card_hcExplicitNormingSet_le (d := 2) (N := 2) (by decide) (by decide) hε0 hε1
  have hnorm := isNormingSet_hcExplicitNormingSet (d := 2) (N := 2) (by decide) (by decide) hε0 hε1
  norm_num at hcard hnorm
  refine ⟨hr, hne, ?_, hnorm⟩
  linarith

end ExplicitNormingSet

end

end

end Papers.arxiv_2610_07679
