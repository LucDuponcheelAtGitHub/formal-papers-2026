module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, Roxana Smarandache, David G.
   M. Mitchell, "Quantum LDPC Codes from Polynomial Minors", arXiv:2610.19459 (v1),
   https://arxiv.org/abs/2610.19459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19459.CirculantRing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Minor Greatest Common Divisors, Smith Invariants, and Circulant Matrix Rank

This module formalizes the minor greatest common divisors `γ_i(x)`, invariant factors
`d_i(x) = gcd(γ_i(x)/γ_{i-1}(x), x^N + 1)`, and Theorem 1 of Nourozi,
Smarandache, and Mitchell, *Quantum LDPC Codes from Polynomial Minors* (`arXiv:2610.19459v1`),
giving the binary rank of the `JN × LN` circulant expansion of a `J × L` polynomial matrix.

## Main declarations

* `Papers.arxiv_2610_19459.minorDet`: determinant of the `i × i` submatrix selected by row
  subset `I` and column subset `K`.
* `Papers.arxiv_2610_19459.gammaMinor`: greatest common divisor `γ_i(x)` in `(ZMod 2)[X]` of
  all `i × i` minors of a polynomial matrix (`γ_0 = 1`).
* `Papers.arxiv_2610_19459.invariantFactor`: invariant factor
  `d_i(x) = gcd(γ_i(x) / γ_{i-1}(x), x^N + 1)` (`d_i = x^N + 1` when `γ_{i-1} = 0`).
* `Papers.arxiv_2610_19459.exists_smithNormalForm`: Euclidean-domain Smith normal form over
  `(ZMod 2)[X]` preserving all minor gcds `γ_i`.
* `Papers.arxiv_2610_19459.rank_polyCirculant`: binary rank of a single `N × N` circulant
  block `polyCirculant N (polyQuotMk N f)` is `N - deg gcd(f, x^N + 1)`.
* `Papers.arxiv_2610_19459.rank_blockCirculant_eq`: Theorem 1,
  `rank(H) = J * N - ∑_{i=1}^J deg d_i(x)`.
* `Papers.arxiv_2610_19459.rank_blockCirculant_eq_of_polyQuotRing`: specialization of Theorem 1
  directly to a polynomial matrix over `PolyQuotRing N`.

## Source correspondence

* `Minors-Code-latest.tex` (`arXiv:2610.19459v1`), Section II:
  Theorem 1.

## Formalization Notes

None.
-/

public section

open Polynomial Matrix Finset
open scoped BigOperators

namespace Papers.arxiv_2610_19459

/-! ### 1. Polynomial minors `γ_i(x)` and invariant factors `d_i(x)` -/

/-- Determinant of the `i × i` submatrix of `M` indexed by row subset `I` and column subset `K`. -/
@[expose] noncomputable def minorDet {R : Type*} [CommRing R] {J L i : ℕ}
    (M : Matrix (Fin J) (Fin L) R)
    (I : Finset (Fin J)) (K : Finset (Fin L))
    (hI : I.card = i) (hK : K.card = i) : R :=
  (M.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)).det

/-- All pairs `(I, K)` of `i`-element subsets of `Fin J` and `Fin L`. -/
def minorIndexPairs (J L i : ℕ) : Finset (Finset (Fin J) × Finset (Fin L)) :=
  (Finset.univ.powersetCard i) ×ˢ (Finset.univ.powersetCard i)

/-- Greatest common divisor `γ_i(x)` in `(ZMod 2)[X]` of all `i × i` minors of `M`, with `γ_0 =
1`. -/
noncomputable def gammaMinor {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) (i : ℕ) : (ZMod 2)[X] :=
  ((minorIndexPairs J L i).toList.map fun p : Finset (Fin J) × Finset (Fin L) ↦
    if h : p.1.card = i ∧ p.2.card = i then minorDet M p.1 p.2 h.1 h.2 else 0).foldr
    EuclideanDomain.gcd 0

/-- Mutual divisibility in `(ZMod 2)[X]` implies equality (since the only unit is `1`). -/
theorem eq_of_dvd_of_dvd_zmod2 {p q : (ZMod 2)[X]} (hpq : p ∣ q) (hqp : q ∣ p) : p = q := by
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hpq hqp
  have hu1 : (u : (ZMod 2)[X]) = 1 := by
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hne : (u : (ZMod 2)[X]).coeff 0 ≠ 0 := by
      intro h0
      apply u.ne_zero
      ext k
      cases k with
      | zero => exact h0
      | succ k' => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have hc1 : (u : (ZMod 2)[X]).coeff 0 = 1 := hz2 _ hne
    ext k
    cases k with
    | zero => simpa using hc1
    | succ k' =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_one]
      simp
  calc
    p = p * 1 := (mul_one p).symm
    _ = p * (u : (ZMod 2)[X]) := by rw [hu1]
    _ = q := hu

private lemma foldr_gcd_dvd_of_mem {l : List (ZMod 2)[X]} {x : (ZMod 2)[X]} (hx : x ∈ l) :
    l.foldr EuclideanDomain.gcd 0 ∣ x := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact EuclideanDomain.gcd_dvd_left x _
    · exact dvd_trans (EuclideanDomain.gcd_dvd_right a _) (ih hxt)

private lemma dvd_foldr_gcd {l : List (ZMod 2)[X]} {g : (ZMod 2)[X]}
    (hg : ∀ x ∈ l, g ∣ x) : g ∣ l.foldr EuclideanDomain.gcd 0 := by
  induction l with
  | nil => exact dvd_zero g
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact EuclideanDomain.dvd_gcd (hg a List.mem_cons_self)
      (ih fun x hx ↦ hg x (List.mem_cons_of_mem _ hx))

/-- `γ_0(M) = 1`. -/
@[simp]
theorem gammaMinor_zero {J L : ℕ} (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) :
    gammaMinor M 0 = 1 := by
  have hmem_pair : ((∅ : Finset (Fin J)), (∅ : Finset (Fin L))) ∈ minorIndexPairs J L 0 :=
    Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, Finset.card_empty⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, Finset.card_empty⟩⟩
  have hmem : (if h : (∅ : Finset (Fin J)).card = 0 ∧ (∅ : Finset (Fin L)).card = 0 then
      minorDet M (∅ : Finset (Fin J)) (∅ : Finset (Fin L)) h.1 h.2 else 0) ∈
      (minorIndexPairs J L 0).toList.map fun p : Finset (Fin J) × Finset (Fin L) ↦
        if h : p.1.card = 0 ∧ p.2.card = 0 then minorDet M p.1 p.2 h.1 h.2 else 0 :=
    List.mem_map.mpr ⟨(∅, ∅), Finset.mem_toList.mpr hmem_pair, rfl⟩
  have hdvd1 : gammaMinor M 0 ∣ 1 := by
    have h0 : gammaMinor M 0 ∣
        (if h : (∅ : Finset (Fin J)).card = 0 ∧ (∅ : Finset (Fin L)).card = 0 then
          minorDet M (∅ : Finset (Fin J)) (∅ : Finset (Fin L)) h.1 h.2 else 0) :=
      foldr_gcd_dvd_of_mem hmem
    simpa only [Finset.card_empty, and_self, dite_true, minorDet, Matrix.det_isEmpty] using h0
  exact eq_of_dvd_of_dvd_zmod2 hdvd1 (one_dvd _)

/-- `gammaMinor M i` divides every `i × i` minor of `M`. -/
theorem gammaMinor_dvd_minorDet {J L i : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X])
    {I : Finset (Fin J)} {K : Finset (Fin L)} (hI : I.card = i) (hK : K.card = i) :
    gammaMinor M i ∣ minorDet M I K hI hK := by
  have hmem_pair : (I, K) ∈ minorIndexPairs J L i :=
    Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, hK⟩⟩
  have hmem : (if h : I.card = i ∧ K.card = i then minorDet M I K h.1 h.2 else 0) ∈
      (minorIndexPairs J L i).toList.map fun p : Finset (Fin J) × Finset (Fin L) ↦
        if h : p.1.card = i ∧ p.2.card = i then minorDet M p.1 p.2 h.1 h.2 else 0 :=
    List.mem_map.mpr ⟨(I, K), Finset.mem_toList.mpr hmem_pair, rfl⟩
  have hdvd := foldr_gcd_dvd_of_mem hmem
  simp only [hI, hK, and_self, dite_true] at hdvd
  exact hdvd

/-- Any common divisor of all `i × i` minors of `M` divides `gammaMinor M i`. -/
theorem dvd_gammaMinor {J L i : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) {g : (ZMod 2)[X]}
    (hg : ∀ (I : Finset (Fin J)) (K : Finset (Fin L)) (hI : I.card = i) (hK : K.card = i),
      g ∣ minorDet M I K hI hK) :
    g ∣ gammaMinor M i := by
  refine dvd_foldr_gcd fun x hx ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  by_cases h : p.1.card = i ∧ p.2.card = i
  · simp only [h]; exact hg p.1 p.2 h.1 h.2
  · simp only [h]; exact dvd_zero _

/-- `gammaMinor` is invariant under matrix transposition. -/
theorem gammaMinor_transpose {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) (i : ℕ) :
    gammaMinor Mᵀ i = gammaMinor M i := by
  refine eq_of_dvd_of_dvd_zmod2 (dvd_gammaMinor M fun I K hI hK ↦ ?_)
    (dvd_gammaMinor Mᵀ fun K I hK hI ↦ ?_)
  · have h : minorDet Mᵀ K I hK hI = minorDet M I K hI hK := by
      unfold minorDet
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]
    rw [← h]
    exact gammaMinor_dvd_minorDet Mᵀ hK hI
  · have h : minorDet M I K hI hK = minorDet Mᵀ K I hK hI := by
      unfold minorDet
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
    rw [← h]
    exact gammaMinor_dvd_minorDet M hI hK

/-- When `i > J` or `i > L`, there are no `i × i` minors, so `gammaMinor M i = 0`. -/
theorem gammaMinor_eq_zero_of_gt {J L i : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) (hi : J < i ∨ L < i) :
    gammaMinor M i = 0 := by
  refine eq_of_dvd_of_dvd_zmod2 (dvd_zero _) ?_
  refine dvd_foldr_gcd fun x hx ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hp' := Finset.mem_product.mp (Finset.mem_toList.mp hp)
  have hI : p.1.card = i := (Finset.mem_powersetCard.mp hp'.1).2
  have hIJ : p.1.card ≤ J := (Finset.card_le_univ p.1).trans (by simp)
  have hK : p.2.card = i := (Finset.mem_powersetCard.mp hp'.2).2
  have hKL : p.2.card ≤ L := (Finset.card_le_univ p.2).trans (by simp)
  omega

/-- Invariant factor `d_i(x) = gcd(γ_i(x) / γ_{i-1}(x), x^N + 1)` in `(ZMod 2)[X]`, where `0 / 0
= 0` yields `gcd(0, x^N + 1) = x^N + 1`. -/
@[expose] noncomputable def invariantFactor (N : ℕ) {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) (i : ℕ) : (ZMod 2)[X] :=
  EuclideanDomain.gcd (gammaMinor M i / gammaMinor M (i - 1)) (polyModulus N)

/-- Defining equation for `invariantFactor`. -/
theorem invariantFactor_def (N : ℕ) {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) (i : ℕ) :
    invariantFactor N M i =
      EuclideanDomain.gcd (gammaMinor M i / gammaMinor M (i - 1)) (polyModulus N) := rfl

/-- When `γ_{i-1}(M) = 0` and `γ_i(M) = 0`, `invariantFactor N M i = polyModulus N`. -/
theorem invariantFactor_of_gammaMinor_eq_zero (N : ℕ) {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) {i : ℕ}
    (hi0 : gammaMinor M (i - 1) = 0) (hi1 : gammaMinor M i = 0) :
    invariantFactor N M i = polyModulus N := by
  rw [invariantFactor_def, hi0, hi1, EuclideanDomain.div_zero, EuclideanDomain.gcd_zero_left]

/-! ### 2. Invariance of `gammaMinor` under elementary row and column operations -/

private lemma gammaMinor_submatrix_perm {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) (σ : Equiv.Perm (Fin J)) (τ : Equiv.Perm (Fin L))
    (i : ℕ) :
    gammaMinor (M.submatrix σ τ) i = gammaMinor M i := by
  suffices h : ∀ (A : Matrix (Fin J) (Fin L) (ZMod 2)[X])
      (σ' : Equiv.Perm (Fin J)) (τ' : Equiv.Perm (Fin L)),
      gammaMinor A i ∣ gammaMinor (A.submatrix σ' τ') i by
    have hinv : (M.submatrix σ τ).submatrix σ.symm τ.symm = M := by
      apply Matrix.ext; intro r c; simp
    have hback := h (M.submatrix σ τ) σ.symm τ.symm
    rw [hinv] at hback
    exact eq_of_dvd_of_dvd_zmod2 hback (h M σ τ)
  intro A σ' τ'
  refine dvd_gammaMinor (A.submatrix σ' τ') fun I K hI hK ↦ ?_
  let I' : Finset (Fin J) := I.map σ'.toEmbedding
  let K' : Finset (Fin L) := K.map τ'.toEmbedding
  have hI' : I'.card = i := by simp [I', hI]
  have hK' : K'.card = i := by simp [K', hK]
  have hbijI : ∀ a : Fin i, σ' (I.orderEmbOfFin hI a) ∈ I' := fun a ↦
    Finset.mem_map.mpr ⟨I.orderEmbOfFin hI a, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
  have hbijK : ∀ b : Fin i, τ' (K.orderEmbOfFin hK b) ∈ K' := fun b ↦
    Finset.mem_map.mpr ⟨K.orderEmbOfFin hK b, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
  let fI : Fin i → Fin i := fun a ↦
    (I'.orderIsoOfFin hI').symm ⟨σ' (I.orderEmbOfFin hI a), hbijI a⟩
  let fK : Fin i → Fin i := fun b ↦
    (K'.orderIsoOfFin hK').symm ⟨τ' (K.orderEmbOfFin hK b), hbijK b⟩
  have hfI_inj : Function.Injective fI := by
    intro a₁ a₂ h
    have h1 := congrArg (fun x ↦ ((I'.orderIsoOfFin hI') x).1) h
    simp only [fI, OrderIso.apply_symm_apply] at h1
    exact (I.orderEmbOfFin hI).injective (σ'.injective h1)
  have hfK_inj : Function.Injective fK := by
    intro b₁ b₂ h
    have h1 := congrArg (fun x ↦ ((K'.orderIsoOfFin hK') x).1) h
    simp only [fK, OrderIso.apply_symm_apply] at h1
    exact (K.orderEmbOfFin hK).injective (τ'.injective h1)
  let eI : Fin i ≃ Fin i := Equiv.ofBijective fI (Finite.injective_iff_bijective.mp hfI_inj)
  let eK : Fin i ≃ Fin i := Equiv.ofBijective fK (Finite.injective_iff_bijective.mp hfK_inj)
  have hsub : (A.submatrix σ' τ').submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK) =
      ((A.submatrix (I'.orderEmbOfFin hI') (K'.orderEmbOfFin hK')).submatrix eI id).submatrix
        id eK := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.submatrix_apply, id_eq]
    have h1 := congrArg Subtype.val ((I'.orderIsoOfFin hI').apply_symm_apply
      ⟨σ' (I.orderEmbOfFin hI a), hbijI a⟩)
    have h2 := congrArg Subtype.val ((K'.orderIsoOfFin hK').apply_symm_apply
      ⟨τ' (K.orderEmbOfFin hK b), hbijK b⟩)
    exact congrArg₂ A h1.symm h2.symm
  unfold minorDet
  rw [hsub, Matrix.det_permute', Matrix.det_permute]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (gammaMinor_dvd_minorDet A hI' hK') _) _

private lemma transvection_mul_apply {J L : ℕ} (M : Matrix (Fin J) (Fin L) (ZMod 2)[X])
    (r₁ r₂ : Fin J) (c : (ZMod 2)[X]) (j : Fin J) (l : Fin L) :
    (Matrix.transvection r₁ r₂ c * M) j l =
      M j l + if j = r₁ then c * M r₂ l else 0 := by
  have hmul : Matrix.transvection r₁ r₂ c * M = M + Matrix.single r₁ r₂ c * M := by
    dsimp [Matrix.transvection]
    rw [Matrix.add_mul (1 : Matrix (Fin J) (Fin J) (ZMod 2)[X]) (Matrix.single r₁ r₂ c) M,
      Matrix.one_mul]
  rw [hmul, Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.single_apply, add_right_inj]
  by_cases hj : j = r₁
  · subst hj
    simp only [↓reduceIte, true_and]
    rw [Finset.sum_eq_single r₂]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hj]

private lemma mul_transvection_apply {J L : ℕ} (M : Matrix (Fin J) (Fin L) (ZMod 2)[X])
    (c₁ c₂ : Fin L) (d : (ZMod 2)[X]) (j : Fin J) (l : Fin L) :
    (M * Matrix.transvection c₁ c₂ d) j l =
      M j l + if l = c₂ then M j c₁ * d else 0 := by
  have hmul : M * Matrix.transvection c₁ c₂ d = M + M * Matrix.single c₁ c₂ d := by
    dsimp [Matrix.transvection]
    rw [Matrix.mul_add M (1 : Matrix (Fin L) (Fin L) (ZMod 2)[X]) (Matrix.single c₁ c₂ d),
      Matrix.mul_one]
  rw [hmul, Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.single_apply, add_right_inj]
  by_cases hl : l = c₂
  · subst hl
    simp only [↓reduceIte, and_true]
    rw [Finset.sum_eq_single c₁]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hl, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hl]

private lemma gammaMinor_transvection_mul {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) {r₁ r₂ : Fin J} (hr : r₁ ≠ r₂)
    (c : (ZMod 2)[X]) (i : ℕ) :
    gammaMinor (Matrix.transvection r₁ r₂ c * M) i = gammaMinor M i := by
  suffices h : ∀ (A : Matrix (Fin J) (Fin L) (ZMod 2)[X]) (d : (ZMod 2)[X]),
      gammaMinor A i ∣ gammaMinor (Matrix.transvection r₁ r₂ d * A) i by
    have hinv : Matrix.transvection r₁ r₂ (-c) * (Matrix.transvection r₁ r₂ c * M) = M := by
      rw [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same r₁ r₂ hr,
        neg_add_cancel, Matrix.transvection_zero, Matrix.one_mul]
    have hback := h (Matrix.transvection r₁ r₂ c * M) (-c)
    rw [hinv] at hback
    exact eq_of_dvd_of_dvd_zmod2 hback (h M c)
  intro A d
  refine dvd_gammaMinor (Matrix.transvection r₁ r₂ d * A) fun I K hI hK ↦ ?_
  by_cases hr1 : r₁ ∈ I
  · obtain ⟨a, ha⟩ : ∃ a : Fin i, I.orderEmbOfFin hI a = r₁ := by
      obtain ⟨x, hxeq⟩ := (I.orderIsoOfFin hI).surjective ⟨r₁, hr1⟩
      exact ⟨x, congrArg Subtype.val hxeq⟩
    by_cases hr2 : r₂ ∈ I
    · obtain ⟨b, hb⟩ : ∃ b : Fin i, I.orderEmbOfFin hI b = r₂ := by
        obtain ⟨x, hxeq⟩ := (I.orderIsoOfFin hI).surjective ⟨r₂, hr2⟩
        exact ⟨x, congrArg Subtype.val hxeq⟩
      have hab : a ≠ b := fun h ↦ hr (ha.symm.trans ((congrArg _ h).trans hb))
      have hmat : (Matrix.transvection r₁ r₂ d * A).submatrix
          (I.orderEmbOfFin hI) (K.orderEmbOfFin hK) =
          Matrix.updateRow (A.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)) a
            ((A.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)) a +
              d • (A.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)) b) := by
        apply Matrix.ext
        intro x y
        rw [Matrix.submatrix_apply, transvection_mul_apply]
        by_cases hxa : x = a
        · subst hxa; simp [Matrix.updateRow_self, ha, hb]
        · have hne : I.orderEmbOfFin hI x ≠ r₁ :=
            fun h ↦ hxa ((I.orderEmbOfFin hI).injective (h.trans ha.symm))
          simp [Matrix.updateRow_ne hxa, hne]
      unfold minorDet
      rw [hmat, Matrix.det_updateRow_add_smul_self _ hab]
      exact gammaMinor_dvd_minorDet A hI hK
    · let I' : Finset (Fin J) := insert r₂ (I.erase r₁)
      have hI' : I'.card = i := by
        rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hr1, hI]
        · cases i with
          | zero => exact absurd (Finset.card_eq_zero.mp hI ▸ hr1) (Finset.notMem_empty _)
          | succ i' => simp
        · intro hmem; exact hr2 (Finset.mem_of_mem_erase hmem)
      let row₂ : Fin i → (ZMod 2)[X] := fun y ↦ A r₂ (K.orderEmbOfFin hK y)
      have hmat : (Matrix.transvection r₁ r₂ d * A).submatrix
          (I.orderEmbOfFin hI) (K.orderEmbOfFin hK) =
          Matrix.updateRow (A.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)) a
            ((A.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)) a + d • row₂) := by
        apply Matrix.ext
        intro x y
        rw [Matrix.submatrix_apply, transvection_mul_apply]
        by_cases hxa : x = a
        · subst hxa; simp [Matrix.updateRow_self, ha, row₂]
        · have hne : I.orderEmbOfFin hI x ≠ r₁ :=
            fun h ↦ hxa ((I.orderEmbOfFin hI).injective (h.trans ha.symm))
          simp [Matrix.updateRow_ne hxa, hne]
      unfold minorDet
      rw [hmat, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
      refine dvd_add (gammaMinor_dvd_minorDet A hI hK) (dvd_mul_of_dvd_right ?_ d)
      let f : Fin i → Fin i := fun x ↦
        (I'.orderIsoOfFin hI').symm ⟨if x = a then r₂ else I.orderEmbOfFin hI x, by
          split_ifs with hxa
          · exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            rw [Finset.mem_erase]
            refine ⟨fun h ↦ hxa ((I.orderEmbOfFin hI).injective (h.trans ha.symm)),
              Finset.orderEmbOfFin_mem _ _ _⟩⟩
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ h
        have h1 := congrArg (fun z ↦ ((I'.orderIsoOfFin hI') z).1) h
        simp only [f, OrderIso.apply_symm_apply] at h1
        split_ifs at h1 with h₁ h₂ h₂
        · exact h₁.trans h₂.symm
        · exact absurd (h1 ▸ Finset.orderEmbOfFin_mem I hI x₂) hr2
        · exact absurd (h1.symm ▸ Finset.orderEmbOfFin_mem I hI x₁) hr2
        · exact (I.orderEmbOfFin hI).injective h1
      let e : Fin i ≃ Fin i := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hsub2 : Matrix.updateRow (A.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)) a row₂ =
          (A.submatrix (I'.orderEmbOfFin hI') (K.orderEmbOfFin hK)).submatrix e id := by
        apply Matrix.ext
        intro x y
        have h1 := congrArg Subtype.val ((I'.orderIsoOfFin hI').apply_symm_apply
          ⟨if x = a then r₂ else I.orderEmbOfFin hI x, by
            split_ifs with hxa
            · exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              rw [Finset.mem_erase]
              refine ⟨fun h ↦ hxa ((I.orderEmbOfFin hI).injective (h.trans ha.symm)),
                Finset.orderEmbOfFin_mem _ _ _⟩⟩)
        by_cases hxa : x = a
        · subst hxa
          simp only [Matrix.updateRow_self, Matrix.submatrix_apply, id_eq, row₂, ↓reduceIte] at h1 ⊢
          have heq : ((I'.orderIsoOfFin hI') (e x)).1 = r₂ := by
            dsimp only [e, Equiv.ofBijective_apply, f]
            simp
          exact congrArg (fun r ↦ A r ((K.orderEmbOfFin hK) y)) heq.symm
        · simp only [Matrix.updateRow_ne hxa, Matrix.submatrix_apply, id_eq, hxa,
            ↓reduceIte] at h1 ⊢
          have heq : ((I'.orderIsoOfFin hI') (e x)).1 = I.orderEmbOfFin hI x := by
            dsimp only [e, Equiv.ofBijective_apply, f]
            simp [hxa]
          exact congrArg (fun r ↦ A r ((K.orderEmbOfFin hK) y)) heq.symm
      rw [hsub2, Matrix.det_permute]
      exact dvd_mul_of_dvd_right (gammaMinor_dvd_minorDet A hI' hK) _
  · have hmat : (Matrix.transvection r₁ r₂ d * A).submatrix
        (I.orderEmbOfFin hI) (K.orderEmbOfFin hK) =
        A.submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK) := by
      apply Matrix.ext
      intro x y
      have hne : I.orderEmbOfFin hI x ≠ r₁ := fun h ↦ hr1 (h ▸ Finset.orderEmbOfFin_mem _ _ _)
      rw [Matrix.submatrix_apply, transvection_mul_apply]
      simp [hne]
    unfold minorDet
    rw [hmat]
    exact gammaMinor_dvd_minorDet A hI hK

private lemma gammaMinor_mul_transvection {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) {c₁ c₂ : Fin L} (hc : c₁ ≠ c₂)
    (d : (ZMod 2)[X]) (i : ℕ) :
    gammaMinor (M * Matrix.transvection c₁ c₂ d) i = gammaMinor M i := by
  rw [← gammaMinor_transpose, Matrix.transpose_mul]
  have htr : (Matrix.transvection c₁ c₂ d : Matrix (Fin L) (Fin L) (ZMod 2)[X])ᵀ =
      Matrix.transvection c₂ c₁ d := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.transpose_apply, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, eq_comm, and_comm]
  rw [htr, gammaMinor_transvection_mul Mᵀ hc.symm d i, gammaMinor_transpose]

/-! ### 3. Diagonal minor formula -/

/-- Diagonal matrix of size `J × L` from a sequence `s : ℕ → R`. -/
def diagRect {R : Type*} [Zero R] (J L : ℕ) (s : ℕ → R) : Matrix (Fin J) (Fin L) R :=
  Matrix.of fun j l ↦ if (j : ℕ) = (l : ℕ) then s (j : ℕ) else 0

private lemma orderEmb_prefix_val {N i : ℕ} (hiN : i ≤ N)
    (I₀ : Finset (Fin N)) (hI₀ : I₀.card = i)
    (hspec : ∀ j : Fin N, j ∈ I₀ ↔ (j : ℕ) < i) (a : Fin i) :
    ((I₀.orderEmbOfFin hI₀ a : Fin N) : ℕ) = (a : ℕ) := by
  have _ := hiN
  have hlt : ∀ x y : Fin i, x < y → ((I₀.orderEmbOfFin hI₀ x : Fin N) : ℕ) <
      ((I₀.orderEmbOfFin hI₀ y : Fin N) : ℕ) :=
    fun x y hxy ↦ (I₀.orderEmbOfFin hI₀).strictMono hxy
  have hmem : ∀ x : Fin i, ((I₀.orderEmbOfFin hI₀ x : Fin N) : ℕ) < i := fun x ↦
    (hspec _).mp (Finset.orderEmbOfFin_mem I₀ hI₀ x)
  cases i with
  | zero => exact Fin.elim0 a
  | succ m =>
    have hge : ∀ x : Fin (m + 1), (x : ℕ) ≤ ((I₀.orderEmbOfFin hI₀ x : Fin N) : ℕ) := by
      intro x
      induction x using Fin.inductionOn with
      | zero => exact Nat.zero_le _
      | succ x ih =>
        have hlt1 := hlt x.castSucc x.succ Fin.castSucc_lt_succ
        simp only [Fin.val_castSucc, Fin.val_succ] at ih hlt1 ⊢
        omega
    have hle : ∀ x : Fin (m + 1), ((I₀.orderEmbOfFin hI₀ x : Fin N) : ℕ) ≤ (x : ℕ) := by
      intro x
      obtain ⟨d, hd⟩ : ∃ d, m = (x : ℕ) + d := ⟨m - (x : ℕ), by omega⟩
      induction d generalizing x with
      | zero => have hx := hmem x; omega
      | succ d ih =>
        let x' : Fin (m + 1) := ⟨(x : ℕ) + 1, by omega⟩
        have hlt1 : ((I₀.orderEmbOfFin hI₀ x : Fin N) : ℕ) <
            ((I₀.orderEmbOfFin hI₀ x' : Fin N) : ℕ) :=
          hlt x x' (Fin.lt_def.mpr (by dsimp [x']; omega))
        have ihx' : ((I₀.orderEmbOfFin hI₀ x' : Fin N) : ℕ) ≤ (x' : ℕ) :=
          ih x' (by dsimp [x']; omega)
        dsimp [x'] at hlt1 ihx'
        omega
    exact Nat.le_antisymm (hle a) (hge a)

/-- For a diagonal matrix `diagRect J L s` with divisibility chain `s 0 ∣ s 1 ∣ …` and `i ≤ J`,
`gammaMinor (diagRect J L s) i` equals `∏ k ∈ Finset.range i, s k` (with `0` when `L < i`). -/
theorem gammaMinor_diagRect {J L : ℕ} {s : ℕ → (ZMod 2)[X]}
    (hs : ∀ k, s k ∣ s (k + 1)) {i : ℕ} (hiJ : i ≤ J) :
    gammaMinor (diagRect J L s) i =
      if i ≤ L then ∏ k ∈ Finset.range i, s k else 0 := by
  by_cases hiL : i ≤ L
  · simp only [hiL, ↓reduceIte]
    have hs_mono : ∀ a b, a ≤ b → s a ∣ s b := by
      intro a b hab
      induction hab with
      | refl => exact dvd_rfl
      | step _ ih => exact dvd_trans ih (hs _)
    refine eq_of_dvd_of_dvd_zmod2 ?_ (dvd_gammaMinor _ fun I K hI hK ↦ ?_)
    · let I₀ : Finset (Fin J) := Finset.univ.filter fun j : Fin J ↦ (j : ℕ) < i
      let K₀ : Finset (Fin L) := Finset.univ.filter fun l : Fin L ↦ (l : ℕ) < i
      have hI₀ : I₀.card = i := by
        have himg : I₀ = (Finset.range i).attach.image fun k ↦
            ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) hiJ⟩ := by
          ext j
          simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hj ↦ ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨k, hk, hkj⟩ ↦ hkj ▸ hk⟩
        rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have hK₀ : K₀.card = i := by
        have himg : K₀ = (Finset.range i).attach.image fun k ↦
            ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) hiL⟩ := by
          ext l
          simp only [K₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hl ↦ ⟨l.1, hl, Fin.ext rfl⟩, fun ⟨k, hk, hkl⟩ ↦ hkl ▸ hk⟩
        rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have hembI := orderEmb_prefix_val hiJ I₀ hI₀ (fun j ↦ by simp [I₀])
      have hembK := orderEmb_prefix_val hiL K₀ hK₀ (fun l ↦ by simp [K₀])
      have hsub_diag : (diagRect J L s).submatrix (I₀.orderEmbOfFin hI₀) (K₀.orderEmbOfFin hK₀) =
          Matrix.diagonal fun a : Fin i ↦ s (a : ℕ) := by
        apply Matrix.ext
        intro a b
        simp only [Matrix.submatrix_apply, diagRect, Matrix.of_apply, Matrix.diagonal_apply,
          hembI, hembK]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
          simp [hab, hne]
      have hdet0 : minorDet (diagRect J L s) I₀ K₀ hI₀ hK₀ = ∏ k ∈ Finset.range i, s k := by
        unfold minorDet
        rw [hsub_diag, Matrix.det_diagonal, Finset.prod_fin_eq_prod_range]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        simp [hk]
      rw [← hdet0]
      exact gammaMinor_dvd_minorDet (diagRect J L s) hI₀ hK₀
    · unfold minorDet
      rw [Matrix.det_apply]
      refine Finset.dvd_sum fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      refine dvd_mul_of_dvd_right ?_ _
      by_cases hmatch : ∀ a : Fin i,
          ((I.orderEmbOfFin hI (σ a) : Fin J) : ℕ) = ((K.orderEmbOfFin hK a : Fin L) : ℕ)
      · cases i with
        | zero => simp
        | succ m =>
          have hmon : ∀ a : Fin (m + 1), (a : ℕ) ≤ ((K.orderEmbOfFin hK a : Fin L) : ℕ) := by
            intro a
            induction a using Fin.inductionOn with
            | zero => exact Nat.zero_le _
            | succ a ih =>
              have hlt := (K.orderEmbOfFin hK).strictMono
                (Fin.castSucc_lt_succ : a.castSucc < a.succ)
              simp only [Fin.val_castSucc, Fin.val_succ] at ih hlt ⊢
              omega
          have hdvd_each : ∀ a : Fin (m + 1), s (a : ℕ) ∣
              ((diagRect J L s).submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)) (σ a) a := by
            intro a
            simp only [Matrix.submatrix_apply, diagRect, Matrix.of_apply, hmatch a, ↓reduceIte]
            exact hs_mono (a : ℕ) ((K.orderEmbOfFin hK a : Fin L) : ℕ) (hmon a)
          have hprod : (∏ a : Fin (m + 1), s (a : ℕ)) ∣
              ∏ a : Fin (m + 1),
                ((diagRect J L s).submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK)) (σ a) a := by
            induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
            | empty => simp
            | @insert a S ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_dvd_mul (hdvd_each a) ih
          rw [Finset.prod_fin_eq_prod_range] at hprod
          convert hprod using 2 with k hk
          rw [Finset.mem_range] at hk
          simp [hk]
      · push Not at hmatch
        obtain ⟨a₀, ha₀⟩ := hmatch
        have hzero : ((diagRect J L s).submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK))
            (σ a₀) a₀ = 0 := by
          simp [Matrix.submatrix_apply, diagRect, Matrix.of_apply, ha₀]
        have hprod0 : (∏ x : Fin i,
            (diagRect J L s).submatrix (I.orderEmbOfFin hI) (K.orderEmbOfFin hK) (σ x) x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a₀) hzero
        rw [hprod0]
        exact dvd_zero _
  · simp only [hiL, ↓reduceIte]
    exact gammaMinor_eq_zero_of_gt (diagRect J L s) (Or.inr (Nat.lt_of_not_ge hiL))

/-! ### 4. Euclidean-domain Smith normal form over `(ZMod 2)[X]` -/

private inductive SNFEquiv {J L : ℕ} :
    Matrix (Fin J) (Fin L) (ZMod 2)[X] → Matrix (Fin J) (Fin L) (ZMod 2)[X] → Prop
  | refl (M) : SNFEquiv M M
  | trans {M₁ M₂ M₃} : SNFEquiv M₁ M₂ → SNFEquiv M₂ M₃ → SNFEquiv M₁ M₃
  | perm (M) (σ : Equiv.Perm (Fin J)) (τ : Equiv.Perm (Fin L)) :
      SNFEquiv M (M.submatrix σ τ)
  | rowTransv (M) {r₁ r₂ : Fin J} (hr : r₁ ≠ r₂) (c : (ZMod 2)[X]) :
      SNFEquiv M (Matrix.transvection r₁ r₂ c * M)
  | colTransv (M) {c₁ c₂ : Fin L} (hc : c₁ ≠ c₂) (d : (ZMod 2)[X]) :
      SNFEquiv M (M * Matrix.transvection c₁ c₂ d)

private lemma SNFEquiv.gammaMinor_eq {J L : ℕ}
    {M₁ M₂ : Matrix (Fin J) (Fin L) (ZMod 2)[X]} (h : SNFEquiv M₁ M₂) (i : ℕ) :
    gammaMinor M₁ i = gammaMinor M₂ i := by
  induction h with
  | refl _ => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | perm M σ τ => exact (gammaMinor_submatrix_perm M σ τ i).symm
  | rowTransv M hr c => exact (gammaMinor_transvection_mul M hr c i).symm
  | colTransv M hc d => exact (gammaMinor_mul_transvection M hc d i).symm

private lemma map_polyQuotMk_mul (N : ℕ) {J K L : ℕ}
    (A : Matrix (Fin J) (Fin K) (ZMod 2)[X]) (B : Matrix (Fin K) (Fin L) (ZMod 2)[X]) :
    (A * B).map (polyQuotMk N) = A.map (polyQuotMk N) * B.map (polyQuotMk N) := by
  ext j l
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_polyQuotMk_one (N J : ℕ) :
    (1 : Matrix (Fin J) (Fin J) (ZMod 2)[X]).map (polyQuotMk N) = 1 := by
  ext j₁ j₂
  by_cases h : j₁ = j₂ <;> simp [Matrix.one_apply, h]

private lemma rank_blockCirculant_transvection_mul (N : ℕ) [NeZero N] {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) {r₁ r₂ : Fin J} (hr : r₁ ≠ r₂)
    (c : (ZMod 2)[X]) :
    (blockCirculant N ((Matrix.transvection r₁ r₂ c * M).map (polyQuotMk N))).rank =
      (blockCirculant N (M.map (polyQuotMk N))).rank := by
  set U := blockCirculant N ((Matrix.transvection r₁ r₂ c).map (polyQuotMk N))
  set U' := blockCirculant N ((Matrix.transvection r₁ r₂ (-c)).map (polyQuotMk N))
  set X₀ := blockCirculant N (M.map (polyQuotMk N))
  have hmul : blockCirculant N ((Matrix.transvection r₁ r₂ c * M).map (polyQuotMk N)) =
      U * X₀ := by
    rw [map_polyQuotMk_mul, blockCirculant_mul]
  have hinv : U' * U = 1 := by
    rw [← blockCirculant_mul, ← map_polyQuotMk_mul,
      Matrix.transvection_mul_transvection_same r₁ r₂ hr, neg_add_cancel,
      Matrix.transvection_zero, map_polyQuotMk_one, blockCirculant_one]
  rw [hmul]
  refine le_antisymm (Matrix.rank_mul_le_right U X₀) ?_
  calc
    X₀.rank = ((U' * U) * X₀).rank := by rw [hinv, Matrix.one_mul]
    _ = (U' * (U * X₀)).rank := by rw [Matrix.mul_assoc]
    _ ≤ (U * X₀).rank := Matrix.rank_mul_le_right U' (U * X₀)

private lemma rank_blockCirculant_mul_transvection (N : ℕ) [NeZero N] {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) {c₁ c₂ : Fin L} (hc : c₁ ≠ c₂)
    (d : (ZMod 2)[X]) :
    (blockCirculant N ((M * Matrix.transvection c₁ c₂ d).map (polyQuotMk N))).rank =
      (blockCirculant N (M.map (polyQuotMk N))).rank := by
  set V := blockCirculant N ((Matrix.transvection c₁ c₂ d).map (polyQuotMk N))
  set V' := blockCirculant N ((Matrix.transvection c₁ c₂ (-d)).map (polyQuotMk N))
  set X₀ := blockCirculant N (M.map (polyQuotMk N))
  have hmul : blockCirculant N ((M * Matrix.transvection c₁ c₂ d).map (polyQuotMk N)) =
      X₀ * V := by
    rw [map_polyQuotMk_mul, blockCirculant_mul]
  have hinv : V * V' = 1 := by
    rw [← blockCirculant_mul, ← map_polyQuotMk_mul,
      Matrix.transvection_mul_transvection_same c₁ c₂ hc, add_neg_cancel,
      Matrix.transvection_zero, map_polyQuotMk_one, blockCirculant_one]
  rw [hmul]
  refine le_antisymm (Matrix.rank_mul_le_left X₀ V) ?_
  calc
    X₀.rank = (X₀ * (V * V')).rank := by rw [hinv, Matrix.mul_one]
    _ = ((X₀ * V) * V').rank := by rw [← Matrix.mul_assoc]
    _ ≤ (X₀ * V).rank := Matrix.rank_mul_le_left (X₀ * V) V'

private lemma SNFEquiv.rank_blockCirculant_eq (N : ℕ) [NeZero N] {J L : ℕ}
    {M₁ M₂ : Matrix (Fin J) (Fin L) (ZMod 2)[X]} (h : SNFEquiv M₁ M₂) :
    (blockCirculant N (M₁.map (polyQuotMk N))).rank =
      (blockCirculant N (M₂.map (polyQuotMk N))).rank := by
  induction h with
  | refl _ => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | perm M σ τ =>
    have hsub : blockCirculant N ((M.submatrix σ τ).map (polyQuotMk N)) =
        (blockCirculant N (M.map (polyQuotMk N))).submatrix
          (Equiv.prodCongr σ (Equiv.refl (Fin N)))
          (Equiv.prodCongr τ (Equiv.refl (Fin N))) := by
      ext ⟨j, r⟩ ⟨l, c⟩; simp
    rw [hsub, Matrix.rank_submatrix]
  | rowTransv M hr c => exact (rank_blockCirculant_transvection_mul N M hr c).symm
  | colTransv M hc d => exact (rank_blockCirculant_mul_transvection N M hc d).symm

private def permSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 fun i ↦ (σ i).succ
  invFun := Fin.cases 0 fun i ↦ (σ.symm i).succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

private noncomputable def blockTopLeft {J' L' : ℕ} (p : (ZMod 2)[X])
    (A' : Matrix (Fin J') (Fin L') (ZMod 2)[X]) :
    Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X] :=
  Matrix.of fun j l ↦
    Fin.cases (Fin.cases p (fun _ ↦ 0) l) (fun j' ↦ Fin.cases 0 (fun l' ↦ A' j' l') l) j

private def natCons (p : (ZMod 2)[X]) (s' : ℕ → (ZMod 2)[X]) : ℕ → (ZMod 2)[X]
  | 0 => p
  | k + 1 => s' k

private lemma SNFEquiv.liftBlockTopLeft {J' L' : ℕ} (p : (ZMod 2)[X])
    {A' B' : Matrix (Fin J') (Fin L') (ZMod 2)[X]} (h : SNFEquiv A' B') :
    SNFEquiv (blockTopLeft p A') (blockTopLeft p B') := by
  induction h with
  | refl _ => exact SNFEquiv.refl _
  | trans _ _ ih₁ ih₂ => exact SNFEquiv.trans ih₁ ih₂
  | perm M σ' τ' =>
    have hperm : (blockTopLeft p M).submatrix (permSucc σ') (permSucc τ') =
        blockTopLeft p (M.submatrix σ' τ') := by
      apply Matrix.ext
      intro j l
      cases j using Fin.cases <;> cases l using Fin.cases <;> simp [blockTopLeft, permSucc]
    rw [← hperm]
    exact SNFEquiv.perm _ _ _
  | @rowTransv M r₁ r₂ hr c =>
    have hr' : r₁.succ ≠ r₂.succ := Fin.succ_inj.ne.mpr hr
    have htr : Matrix.transvection r₁.succ r₂.succ c * blockTopLeft p M =
        blockTopLeft p (Matrix.transvection r₁ r₂ c * M) := by
      apply Matrix.ext
      intro j l
      cases j using Fin.cases <;> cases l using Fin.cases <;>
        simp [blockTopLeft, transvection_mul_apply, (Fin.succ_ne_zero _).symm]
    rw [← htr]
    exact SNFEquiv.rowTransv _ hr' c
  | @colTransv M c₁ c₂ hc d =>
    have hc' : c₁.succ ≠ c₂.succ := Fin.succ_inj.ne.mpr hc
    have htr : blockTopLeft p M * Matrix.transvection c₁.succ c₂.succ d =
        blockTopLeft p (M * Matrix.transvection c₁ c₂ d) := by
      apply Matrix.ext
      intro j l
      cases j using Fin.cases <;> cases l using Fin.cases <;>
        simp [blockTopLeft, mul_transvection_apply, (Fin.succ_ne_zero _).symm]
    rw [← htr]
    exact SNFEquiv.colTransv _ hc' d

private lemma blockTopLeft_diagRect {J' L' : ℕ} (p : (ZMod 2)[X]) (s' : ℕ → (ZMod 2)[X]) :
    blockTopLeft p (diagRect J' L' s') = diagRect (J' + 1) (L' + 1) (natCons p s') := by
  apply Matrix.ext
  intro j l
  cases j using Fin.cases <;> cases l using Fin.cases <;> simp [blockTopLeft, diagRect, natCons]

private lemma natDegree_mod_lt {a p : (ZMod 2)[X]} (hp : p ≠ 0) (hr : a % p ≠ 0) :
    (a % p).natDegree < p.natDegree := by
  have hdeg : (a % p).degree < p.degree := Polynomial.degree_mod_lt a hp
  rw [Polynomial.degree_eq_natDegree hr, Polynomial.degree_eq_natDegree hp] at hdeg
  exact WithBot.coe_lt_coe.mp hdeg

private lemma clear_first_row {J' L' : ℕ} :
    ∀ (k : ℕ) (B : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X]),
      B 0 0 ≠ 0 →
      (∀ l : Fin (L' + 1), l ≠ 0 → B 0 0 ∣ B 0 l) →
      (Finset.univ.filter fun l : Fin (L' + 1) ↦ l ≠ 0 ∧ B 0 l ≠ 0).card ≤ k →
      ∃ C : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X],
        SNFEquiv B C ∧ C 0 0 = B 0 0 ∧ (∀ l : Fin (L' + 1), l ≠ 0 → C 0 l = 0)
  | 0, B, _, _, hcard => by
    have hemp : (Finset.univ.filter fun l : Fin (L' + 1) ↦ l ≠ 0 ∧ B 0 l ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨B, SNFEquiv.refl B, rfl, fun l hl0 ↦ ?_⟩
    by_contra hBl
    have hmem : l ∈ Finset.univ.filter fun l : Fin (L' + 1) ↦ l ≠ 0 ∧ B 0 l ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl0, hBl⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty l hmem
  | k + 1, B, hp, hdvd, hcard => by
    by_cases hzero : ∀ l : Fin (L' + 1), l ≠ 0 → B 0 l = 0
    · exact ⟨B, SNFEquiv.refl B, rfl, hzero⟩
    · push Not at hzero
      obtain ⟨l₀, hl0, hBl0⟩ := hzero
      set B' : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X] :=
        B * Matrix.transvection 0 l₀ (-(B 0 l₀ / B 0 0))
      have hB'00 : B' 0 0 = B 0 0 := by
        dsimp only [B']; rw [mul_transvection_apply]; simp [Ne.symm hl0]
      have hB'0l₀ : B' 0 l₀ = 0 := by
        dsimp only [B']; rw [mul_transvection_apply]; simp only [↓reduceIte]
        have hmul : B 0 0 * (B 0 l₀ / B 0 0) = B 0 l₀ :=
          EuclideanDomain.mul_div_cancel' hp (hdvd l₀ hl0)
        calc
          B 0 l₀ + B 0 0 * -(B 0 l₀ / B 0 0) = B 0 l₀ - B 0 0 * (B 0 l₀ / B 0 0) := by ring
          _ = B 0 l₀ - B 0 l₀ := by rw [hmul]
          _ = 0 := sub_self _
      have hB'0_other : ∀ l : Fin (L' + 1), l ≠ l₀ → B' 0 l = B 0 l := fun l hne ↦ by
        dsimp only [B']; rw [mul_transvection_apply]; simp [hne]
      have hdvd' : ∀ l : Fin (L' + 1), l ≠ 0 → B' 0 0 ∣ B' 0 l := by
        intro l hl
        rw [hB'00]
        by_cases hll₀ : l = l₀
        · subst hll₀; rw [hB'0l₀]; exact dvd_zero _
        · rw [hB'0_other l hll₀]; exact hdvd l hl
      have hsub : (Finset.univ.filter fun l : Fin (L' + 1) ↦ l ≠ 0 ∧ B' 0 l ≠ 0) ⊆
          (Finset.univ.filter fun l : Fin (L' + 1) ↦ l ≠ 0 ∧ B 0 l ≠ 0).erase l₀ := by
        intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hl ⊢
        have hll₀ : l ≠ l₀ := fun h ↦ hl.2 (h ▸ hB'0l₀)
        exact ⟨hll₀, hl.1, fun h0 ↦ hl.2 ((hB'0_other l hll₀).trans h0)⟩
      have hmem₀ : l₀ ∈ Finset.univ.filter fun l : Fin (L' + 1) ↦ l ≠ 0 ∧ B 0 l ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hl0, hBl0⟩
      have hcard' : (Finset.univ.filter fun l : Fin (L' + 1) ↦ l ≠ 0 ∧ B' 0 l ≠ 0).card ≤ k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem₀] at h1
        omega
      obtain ⟨C, hBC, hC00, hCrow⟩ := clear_first_row k B' (hB'00 ▸ hp) hdvd' hcard'
      exact ⟨C, SNFEquiv.trans (SNFEquiv.colTransv B hl0.symm _) hBC, hC00.trans hB'00, hCrow⟩

private lemma clear_first_col {J' L' : ℕ} :
    ∀ (k : ℕ) (C : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X]),
      C 0 0 ≠ 0 →
      (∀ l : Fin (L' + 1), l ≠ 0 → C 0 l = 0) →
      (∀ j : Fin (J' + 1), j ≠ 0 → C 0 0 ∣ C j 0) →
      (Finset.univ.filter fun j : Fin (J' + 1) ↦ j ≠ 0 ∧ C j 0 ≠ 0).card ≤ k →
      ∃ D : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X],
        SNFEquiv C D ∧ D 0 0 = C 0 0 ∧
        (∀ l : Fin (L' + 1), l ≠ 0 → D 0 l = 0) ∧
        (∀ j : Fin (J' + 1), j ≠ 0 → D j 0 = 0)
  | 0, C, _, hrow, _, hcard => by
    have hemp : (Finset.univ.filter fun j : Fin (J' + 1) ↦ j ≠ 0 ∧ C j 0 ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨C, SNFEquiv.refl C, rfl, hrow, fun j hj0 ↦ ?_⟩
    by_contra hCj
    have hmem : j ∈ Finset.univ.filter fun j : Fin (J' + 1) ↦ j ≠ 0 ∧ C j 0 ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hCj⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty j hmem
  | k + 1, C, hp, hrow, hdvd, hcard => by
    by_cases hzero : ∀ j : Fin (J' + 1), j ≠ 0 → C j 0 = 0
    · exact ⟨C, SNFEquiv.refl C, rfl, hrow, hzero⟩
    · push Not at hzero
      obtain ⟨j₀, hj0, hCj0⟩ := hzero
      set C' : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X] :=
        Matrix.transvection j₀ 0 (-(C j₀ 0 / C 0 0)) * C
      have hC'0 : ∀ l : Fin (L' + 1), C' 0 l = C 0 l := fun l ↦ by
        dsimp only [C']; rw [transvection_mul_apply]; simp [Ne.symm hj0]
      have hC'j₀0 : C' j₀ 0 = 0 := by
        dsimp only [C']; rw [transvection_mul_apply]; simp only [↓reduceIte]
        have hmul : C 0 0 * (C j₀ 0 / C 0 0) = C j₀ 0 :=
          EuclideanDomain.mul_div_cancel' hp (hdvd j₀ hj0)
        calc
          C j₀ 0 + -(C j₀ 0 / C 0 0) * C 0 0 = C j₀ 0 - C 0 0 * (C j₀ 0 / C 0 0) := by ring
          _ = C j₀ 0 - C j₀ 0 := by rw [hmul]
          _ = 0 := sub_self _
      have hC'_other : ∀ j : Fin (J' + 1), j ≠ j₀ → C' j 0 = C j 0 := fun j hne ↦ by
        dsimp only [C']; rw [transvection_mul_apply]; simp [hne]
      have hdvd' : ∀ j : Fin (J' + 1), j ≠ 0 → C' 0 0 ∣ C' j 0 := by
        intro j hj
        rw [hC'0 0]
        by_cases hjj₀ : j = j₀
        · subst hjj₀; rw [hC'j₀0]; exact dvd_zero _
        · rw [hC'_other j hjj₀]; exact hdvd j hj
      have hsub : (Finset.univ.filter fun j : Fin (J' + 1) ↦ j ≠ 0 ∧ C' j 0 ≠ 0) ⊆
          (Finset.univ.filter fun j : Fin (J' + 1) ↦ j ≠ 0 ∧ C j 0 ≠ 0).erase j₀ := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
        have hjj₀ : j ≠ j₀ := fun h ↦ hj.2 (h ▸ hC'j₀0)
        exact ⟨hjj₀, hj.1, fun h0 ↦ hj.2 ((hC'_other j hjj₀).trans h0)⟩
      have hmem₀ : j₀ ∈ Finset.univ.filter fun j : Fin (J' + 1) ↦ j ≠ 0 ∧ C j 0 ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj0, hCj0⟩
      have hcard' : (Finset.univ.filter fun j : Fin (J' + 1) ↦ j ≠ 0 ∧ C' j 0 ≠ 0).card ≤ k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem₀] at h1
        omega
      obtain ⟨D, hCD, hD00, hDrow, hDcol⟩ :=
        clear_first_col k C' (hC'0 0 ▸ hp) (fun l hl ↦ (hC'0 l).trans (hrow l hl)) hdvd' hcard'
      exact ⟨D, SNFEquiv.trans (SNFEquiv.rowTransv C hj0 _) hCD,
        hD00.trans (hC'0 0), hDrow, hDcol⟩

private lemma exists_pivot_matrix {J' L' : ℕ} (d : ℕ) :
    ∀ A : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X],
      (∃ j₀ l₀, A j₀ l₀ ≠ 0 ∧ (A j₀ l₀).natDegree ≤ d) →
      ∃ A₁ : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X],
        SNFEquiv A A₁ ∧ A₁ 0 0 ≠ 0 ∧
        (∀ l : Fin (L' + 1), l ≠ 0 → A₁ 0 l = 0) ∧
        (∀ j : Fin (J' + 1), j ≠ 0 → A₁ j 0 = 0) ∧
        (∀ j l, A₁ 0 0 ∣ A₁ j l) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro A ⟨j₀, l₀, hne, hdeg⟩
    set B : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X] :=
      A.submatrix (Equiv.swap 0 j₀) (Equiv.swap 0 l₀)
    have hAB : SNFEquiv A B := SNFEquiv.perm A _ _
    have hB00_eq : B 0 0 = A j₀ l₀ := by simp [B]
    have hp : B 0 0 ≠ 0 := hB00_eq ▸ hne
    have hp_deg : (B 0 0).natDegree ≤ d := hB00_eq ▸ hdeg
    by_cases hrow_dvd : ∀ l : Fin (L' + 1), l ≠ 0 → B 0 0 ∣ B 0 l
    · obtain ⟨C, hBC, hC00, hCrow⟩ := clear_first_row (L' + 1) B hp hrow_dvd
        ((Finset.card_le_univ _).trans (by simp))
      have hCp : C 0 0 ≠ 0 := hC00 ▸ hp
      have hCp_deg : (C 0 0).natDegree ≤ d := hC00 ▸ hp_deg
      by_cases hcol_dvd : ∀ j : Fin (J' + 1), j ≠ 0 → C 0 0 ∣ C j 0
      · obtain ⟨D, hCD, hD00, hDrow, hDcol⟩ := clear_first_col (J' + 1) C hCp hCrow hcol_dvd
          ((Finset.card_le_univ _).trans (by simp))
        have hDp : D 0 0 ≠ 0 := hD00 ▸ hCp
        have hDp_deg : (D 0 0).natDegree ≤ d := hD00 ▸ hCp_deg
        by_cases hall_dvd : ∀ (j : Fin (J' + 1)) (l : Fin (L' + 1)), D 0 0 ∣ D j l
        · exact ⟨D, SNFEquiv.trans (SNFEquiv.trans hAB hBC) hCD, hDp, hDrow, hDcol, hall_dvd⟩
        · push Not at hall_dvd
          obtain ⟨j, l, hndvd⟩ := hall_dvd
          have hj0 : j ≠ 0 := by
            rintro rfl
            by_cases hl0 : l = 0
            · subst hl0; exact hndvd dvd_rfl
            · rw [hDrow l hl0] at hndvd; exact hndvd (dvd_zero _)
          have hl0 : l ≠ 0 := by
            rintro rfl
            rw [hDcol j hj0] at hndvd; exact hndvd (dvd_zero _)
          set D' : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X] :=
            Matrix.transvection 0 j (1 : (ZMod 2)[X]) * D
          have hD'00 : D' 0 0 = D 0 0 := by
            dsimp only [D']; rw [transvection_mul_apply]; simp [hDcol j hj0]
          have hD'0l : D' 0 l = D j l := by
            dsimp only [D']; rw [transvection_mul_apply]; simp [hDrow l hl0]
          set D'' : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X] :=
            D' * Matrix.transvection 0 l (-(D' 0 l / D' 0 0))
          have hrem : D'' 0 l = D j l % D 0 0 := by
            dsimp only [D'']
            rw [mul_transvection_apply]
            simp only [↓reduceIte, hD'0l, hD'00]
            have hdiv := EuclideanDomain.div_add_mod (D j l) (D 0 0)
            calc
              D j l + D 0 0 * -(D j l / D 0 0) =
                  (D 0 0 * (D j l / D 0 0) + D j l % D 0 0) + D 0 0 * -(D j l / D 0 0) := by
                rw [hdiv]
              _ = D j l % D 0 0 := by ring
          have hrem_ne : D'' 0 l ≠ 0 := by
            rw [hrem]; exact fun h0 ↦ hndvd (EuclideanDomain.mod_eq_zero.mp h0)
          have hrem_lt : (D'' 0 l).natDegree < d := by
            rw [hrem]; exact lt_of_lt_of_le (natDegree_mod_lt hDp (hrem ▸ hrem_ne)) hDp_deg
          obtain ⟨A₁, hD''A₁, h1, h2, h3, h4⟩ :=
            ih (D'' 0 l).natDegree hrem_lt D'' ⟨0, l, hrem_ne, le_rfl⟩
          have hDD'' : SNFEquiv D D'' :=
            SNFEquiv.trans (SNFEquiv.rowTransv D hj0.symm 1) (SNFEquiv.colTransv D' hl0.symm _)
          have hAD'' : SNFEquiv A D'' :=
            SNFEquiv.trans (SNFEquiv.trans hAB hBC) (SNFEquiv.trans hCD hDD'')
          exact ⟨A₁, SNFEquiv.trans hAD'' hD''A₁, h1, h2, h3, h4⟩
      · push Not at hcol_dvd
        obtain ⟨j, hj0, hndvd⟩ := hcol_dvd
        set C' : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X] :=
          Matrix.transvection j 0 (-(C j 0 / C 0 0)) * C
        have hrem : C' j 0 = C j 0 % C 0 0 := by
          dsimp only [C']; rw [transvection_mul_apply]; simp only [↓reduceIte]
          have hdiv := EuclideanDomain.div_add_mod (C j 0) (C 0 0)
          calc
            C j 0 + -(C j 0 / C 0 0) * C 0 0 =
                (C 0 0 * (C j 0 / C 0 0) + C j 0 % C 0 0) + -(C j 0 / C 0 0) * C 0 0 := by
              rw [hdiv]
            _ = C j 0 % C 0 0 := by ring
        have hrem_ne : C' j 0 ≠ 0 := by
          rw [hrem]; exact fun h0 ↦ hndvd (EuclideanDomain.mod_eq_zero.mp h0)
        have hrem_lt : (C' j 0).natDegree < d := by
          rw [hrem]; exact lt_of_lt_of_le (natDegree_mod_lt hCp (hrem ▸ hrem_ne)) hCp_deg
        obtain ⟨A₁, hC'A₁, h1, h2, h3, h4⟩ :=
          ih (C' j 0).natDegree hrem_lt C' ⟨j, 0, hrem_ne, le_rfl⟩
        exact ⟨A₁, SNFEquiv.trans (SNFEquiv.trans hAB hBC)
          (SNFEquiv.trans (SNFEquiv.rowTransv C hj0 _) hC'A₁), h1, h2, h3, h4⟩
    · push Not at hrow_dvd
      obtain ⟨l, hl0, hndvd⟩ := hrow_dvd
      set B' : Matrix (Fin (J' + 1)) (Fin (L' + 1)) (ZMod 2)[X] :=
        B * Matrix.transvection 0 l (-(B 0 l / B 0 0))
      have hrem : B' 0 l = B 0 l % B 0 0 := by
        dsimp only [B']; rw [mul_transvection_apply]; simp only [↓reduceIte]
        have hdiv := EuclideanDomain.div_add_mod (B 0 l) (B 0 0)
        calc
          B 0 l + B 0 0 * -(B 0 l / B 0 0) =
              (B 0 0 * (B 0 l / B 0 0) + B 0 l % B 0 0) + B 0 0 * -(B 0 l / B 0 0) := by
            rw [hdiv]
          _ = B 0 l % B 0 0 := by ring
      have hrem_ne : B' 0 l ≠ 0 := by
        rw [hrem]; exact fun h0 ↦ hndvd (EuclideanDomain.mod_eq_zero.mp h0)
      have hrem_lt : (B' 0 l).natDegree < d := by
        rw [hrem]; exact lt_of_lt_of_le (natDegree_mod_lt hp (hrem ▸ hrem_ne)) hp_deg
      obtain ⟨A₁, hB'A₁, h1, h2, h3, h4⟩ :=
        ih (B' 0 l).natDegree hrem_lt B' ⟨0, l, hrem_ne, le_rfl⟩
      have hAB' : SNFEquiv A B' := SNFEquiv.trans hAB (SNFEquiv.colTransv B hl0.symm _)
      exact ⟨A₁, SNFEquiv.trans hAB' hB'A₁, h1, h2, h3, h4⟩

private lemma exists_snf_diagRect :
    ∀ (J L : ℕ) (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]),
      ∃ s : ℕ → (ZMod 2)[X], (∀ k, s k ∣ s (k + 1)) ∧ SNFEquiv M (diagRect J L s)
  | 0, L, M => by
    have hM : M = diagRect 0 L (fun _ ↦ 0) := by apply Matrix.ext; intro j; exact Fin.elim0 j
    exact ⟨fun _ ↦ 0, fun _ ↦ dvd_rfl, hM ▸ SNFEquiv.refl _⟩
  | J' + 1, 0, M => by
    have hM : M = diagRect (J' + 1) 0 (fun _ ↦ 0) := by
      apply Matrix.ext; intro _ l; exact Fin.elim0 l
    exact ⟨fun _ ↦ 0, fun _ ↦ dvd_rfl, hM ▸ SNFEquiv.refl _⟩
  | J' + 1, L' + 1, M => by
    by_cases hM0 : M = 0
    · have hM : M = diagRect (J' + 1) (L' + 1) (fun _ ↦ 0) := by
        apply Matrix.ext; intro j l; simp [hM0, diagRect]
      exact ⟨fun _ ↦ 0, fun _ ↦ dvd_rfl, hM ▸ SNFEquiv.refl _⟩
    · obtain ⟨j₀, l₀, hne⟩ : ∃ j₀ l₀, M j₀ l₀ ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hM0 (Matrix.ext fun j l ↦ hnone j l)
      obtain ⟨M₁, hMM₁, _, hrow, hcol, hdvd⟩ :=
        exists_pivot_matrix (M j₀ l₀).natDegree M ⟨j₀, l₀, hne, le_rfl⟩
      let M' : Matrix (Fin J') (Fin L') (ZMod 2)[X] := Matrix.of fun j' l' ↦ M₁ j'.succ l'.succ
      have hM₁_eq : M₁ = blockTopLeft (M₁ 0 0) M' := by
        apply Matrix.ext
        intro j l
        cases j using Fin.cases with
        | zero =>
          cases l using Fin.cases with
          | zero => simp [blockTopLeft]
          | succ l' => simp [blockTopLeft, hrow l'.succ (Fin.succ_ne_zero l')]
        | succ j' =>
          cases l using Fin.cases with
          | zero => simp [blockTopLeft, hcol j'.succ (Fin.succ_ne_zero j')]
          | succ l' => simp [blockTopLeft, M']
      obtain ⟨s', hs', hM's'⟩ := exists_snf_diagRect J' L' M'
      by_cases hpos : 1 ≤ J' ∧ 1 ≤ L'
      · have hdvd_gamma : M₁ 0 0 ∣ gammaMinor M' 1 := by
          refine dvd_gammaMinor M' fun I K hI hK ↦ ?_
          unfold minorDet; rw [Matrix.det_fin_one]; exact hdvd _ _
        have hgamma1 : gammaMinor M' 1 = s' 0 := by
          rw [hM's'.gammaMinor_eq 1, gammaMinor_diagRect hs' hpos.1]
          simp [hpos.2]
        have hs0 : M₁ 0 0 ∣ s' 0 := hgamma1 ▸ hdvd_gamma
        refine ⟨natCons (M₁ 0 0) s', ?_, ?_⟩
        · intro k
          cases k with
          | zero => exact hs0
          | succ k' => exact hs' k'
        · rw [← blockTopLeft_diagRect]
          exact SNFEquiv.trans hMM₁ (hM₁_eq ▸ hM's'.liftBlockTopLeft (M₁ 0 0))
      · refine ⟨natCons (M₁ 0 0) (fun _ ↦ 0), ?_, ?_⟩
        · intro k
          cases k with
          | zero => exact dvd_zero _
          | succ _ => exact dvd_rfl
        · have hdiag_eq : diagRect J' L' s' = diagRect J' L' (fun _ ↦ 0) := by
            rcases Nat.eq_zero_or_pos J' with rfl | hJ'
            · apply Matrix.ext; intro j'; exact Fin.elim0 j'
            · have hL0 : L' = 0 := by omega
              subst hL0
              apply Matrix.ext; intro _ l'; exact Fin.elim0 l'
          have hM'0 : SNFEquiv M' (diagRect J' L' (fun _ ↦ 0)) := hdiag_eq ▸ hM's'
          rw [← blockTopLeft_diagRect]
          exact SNFEquiv.trans hMM₁ (hM₁_eq ▸ hM'0.liftBlockTopLeft (M₁ 0 0))

/-- **Euclidean-domain Smith normal form over `(ZMod 2)[X]`**: every polynomial matrix `M` is
equivalent via row/column permutations and transvections to a rectangular diagonal matrix
`diagRect J L s` with `s 0 ∣ s 1 ∣ …`, preserving all minor gcds `γ_i(M)` and the binary rank of
the `JN × LN` circulant expansion `blockCirculant N (M.map (polyQuotMk N))`. -/
theorem exists_smithNormalForm {J L : ℕ} (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) :
    ∃ s : ℕ → (ZMod 2)[X],
      (∀ k, s k ∣ s (k + 1)) ∧
      (∀ i, gammaMinor M i = gammaMinor (diagRect J L s) i) ∧
      (∀ (N : ℕ) [NeZero N],
        (blockCirculant N (M.map (polyQuotMk N))).rank =
          (blockCirculant N ((diagRect J L s).map (polyQuotMk N))).rank) := by
  obtain ⟨s, hs, hsnf⟩ := exists_snf_diagRect J L M
  exact ⟨s, hs, fun i ↦ hsnf.gammaMinor_eq i, fun N _ ↦ hsnf.rank_blockCirculant_eq N⟩

/-! ### 5. Binary rank of a single circulant block -/

private lemma polyQuotEquivCodeword_X_mul (N : ℕ) [NeZero N] (b : PolyQuotRing N) :
    polyQuotEquivCodeword N (polyQuotMk N X * b) =
      TauCeti.cyclicShift (ZMod 2) N (polyQuotEquivCodeword N b) := by
  apply (polyQuotEquivCodeword N).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  set v := polyQuotEquivCodeword N b
  have hv_poly : TauCeti.codewordToPoly v = polyRep N b := by
    change TauCeti.codewordToPoly (TauCeti.polyToCodeword N (polyRep N b)) = polyRep N b
    exact TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt (natDegree_polyRep_lt N b)
  change polyQuotMk N X * b =
    polyQuotMk N (TauCeti.codewordToPoly (TauCeti.cyclicShift (ZMod 2) N v))
  rw [TauCeti.codewordToPoly_cyclicShift, hv_poly, map_sub, map_mul, map_mul, polyQuotMk_polyRep]
  have hmod0 : polyQuotMk N (X ^ N - 1) = 0 := by
    rw [← polyModulus_eq_X_pow_sub_one, ← map_zero (polyQuotMk N), polyQuotMk_eq_iff, sub_zero]
  rw [hmod0, mul_zero, sub_zero]

private lemma polyCirculant_row_eq (N : ℕ) [NeZero N] (a : PolyQuotRing N) (i : Fin N) :
    (polyCirculant N a).row i =
      polyQuotEquivCodeword N (polyQuotMk N (X ^ (i : ℕ)) * a) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    induction i using Fin.inductionOn with
    | zero =>
      simp only [Fin.val_zero, pow_zero, map_one, one_mul, polyCirculant_row_zero]; rfl
    | succ k ih =>
      calc
        (polyCirculant (m + 1) a).row k.succ
            = TauCeti.cyclicShift (ZMod 2) (m + 1)
                ((polyCirculant (m + 1) a).row k.castSucc) :=
          polyCirculant_row_succ m a k
        _ = TauCeti.cyclicShift (ZMod 2) (m + 1)
              (polyQuotEquivCodeword (m + 1) (polyQuotMk (m + 1) (X ^ (k : ℕ)) * a)) := by
          rw [ih, Fin.val_castSucc]
        _ = polyQuotEquivCodeword (m + 1)
              (polyQuotMk (m + 1) X * (polyQuotMk (m + 1) (X ^ (k : ℕ)) * a)) :=
          (polyQuotEquivCodeword_X_mul (m + 1) _).symm
        _ = polyQuotEquivCodeword (m + 1) (polyQuotMk (m + 1) (X ^ (k.succ : ℕ)) * a) := by
          congr 1
          rw [Fin.val_succ, pow_succ', map_mul, mul_assoc]

private lemma vecMul_polyCirculant (N : ℕ) [NeZero N] (f : (ZMod 2)[X]) (v : Fin N → ZMod 2) :
    v ᵥ* polyCirculant N (polyQuotMk N f) =
      polyQuotEquivCodeword N (polyQuotMk N (TauCeti.codewordToPoly v * f)) := by
  have hrow : v ᵥ* polyCirculant N (polyQuotMk N f) =
      ∑ i : Fin N, v i • (polyCirculant N (polyQuotMk N f)).row i := by
    ext j; simp [Matrix.vecMul, dotProduct, Matrix.row_apply]
  rw [hrow]
  simp_rw [polyCirculant_row_eq, ← map_smul]
  refine (map_sum (polyQuotEquivCodeword N) _ _).symm.trans (congrArg (polyQuotEquivCodeword N) ?_)
  have hcw : TauCeti.codewordToPoly v = ∑ i : Fin N, Polynomial.monomial (i : ℕ) (v i) := rfl
  rw [hcw, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Algebra.smul_def, ← mul_assoc]
  rfl

private lemma generatedBy_polyCirculant (N : ℕ) [NeZero N] (f : (ZMod 2)[X]) :
    (polyCirculant N (polyQuotMk N f)).generatedBy =
      TauCeti.cyclicCodeOfGenPoly N (EuclideanDomain.gcd f (polyModulus N)) := by
  set g := EuclideanDomain.gcd f (polyModulus N)
  have hgf : g ∣ f := EuclideanDomain.gcd_dvd_left f (polyModulus N)
  have hgm : g ∣ polyModulus N := EuclideanDomain.gcd_dvd_right f (polyModulus N)
  ext w
  rw [Matrix.mem_generatedBy_iff, TauCeti.mem_cyclicCodeOfGenPoly]
  constructor
  · rintro ⟨v, rfl⟩
    rw [vecMul_polyCirculant]
    have hsymm : polyQuotMk N (TauCeti.codewordToPoly
        (polyQuotEquivCodeword N (polyQuotMk N (TauCeti.codewordToPoly v * f)))) =
        polyQuotMk N (TauCeti.codewordToPoly v * f) :=
      (polyQuotEquivCodeword N).symm_apply_apply _
    rw [polyQuotMk_eq_iff] at hsymm
    have hdvd_sub : g ∣ TauCeti.codewordToPoly
        (polyQuotEquivCodeword N (polyQuotMk N (TauCeti.codewordToPoly v * f))) -
        TauCeti.codewordToPoly v * f := dvd_trans hgm hsymm
    have hdvd_mul : g ∣ TauCeti.codewordToPoly v * f := dvd_mul_of_dvd_right hgf _
    simpa using dvd_add hdvd_sub hdvd_mul
  · rintro ⟨h, hh⟩
    let u := EuclideanDomain.gcdA f (polyModulus N)
    let q := polyRep N (polyQuotMk N (u * h))
    refine ⟨TauCeti.polyToCodeword N q, ?_⟩
    rw [vecMul_polyCirculant,
      TauCeti.codewordToPoly_polyToCodeword_of_natDegree_lt (natDegree_polyRep_lt N _)]
    have hq_mk : polyQuotMk N (q * f) = polyQuotMk N (TauCeti.codewordToPoly w) := by
      rw [map_mul, polyQuotMk_polyRep, ← map_mul, polyQuotMk_eq_iff]
      have hbez : g = f * u + polyModulus N * EuclideanDomain.gcdB f (polyModulus N) :=
        EuclideanDomain.gcd_eq_gcd_ab f (polyModulus N)
      refine ⟨-(EuclideanDomain.gcdB f (polyModulus N) * h), ?_⟩
      rw [hh, hbez]; ring
    rw [hq_mk]
    exact (polyQuotEquivCodeword N).apply_symm_apply w

/-- The binary rank of a single `N × N` circulant block `polyCirculant N (polyQuotMk N f)` equals
`N - deg gcd(f, x^N + 1)`. -/
theorem rank_polyCirculant (N : ℕ) [NeZero N] (f : (ZMod 2)[X]) :
    (polyCirculant N (polyQuotMk N f)).rank =
      N - (EuclideanDomain.gcd f (polyModulus N)).natDegree := by
  have hdvd : EuclideanDomain.gcd f (polyModulus N) ∣ X ^ N - 1 := by
    rw [← polyModulus_eq_X_pow_sub_one]
    exact EuclideanDomain.gcd_dvd_right f (polyModulus N)
  rw [← Matrix.finrank_generatedBy, generatedBy_polyCirculant,
    TauCeti.finrank_cyclicCodeOfGenPoly (F := ZMod 2) hdvd]

/-! ### 6. Theorem 1: binary rank of circulant polynomial matrices -/

private lemma rank_blockCirculant_diagRect (N : ℕ) [NeZero N] (J L : ℕ) (s : ℕ → (ZMod 2)[X]) :
    (blockCirculant N ((diagRect J L s).map (polyQuotMk N))).rank =
      ∑ k ∈ Finset.range (min J L), (polyCirculant N (polyQuotMk N (s k))).rank := by
  set B := blockCirculant N ((diagRect J L s).map (polyQuotMk N))
  let jIdx : Fin (min J L) → Fin J := fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 (Nat.min_le_left J L)⟩
  let lIdx : Fin (min J L) → Fin L := fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 (Nat.min_le_right J L)⟩
  let W : Fin (min J L) → Submodule (ZMod 2) (Fin L × Fin N → ZMod 2) := fun k ↦
    Submodule.span (ZMod 2) (Set.range fun r : Fin N ↦ B.row (jIdx k, r))
  have hB_off : ∀ (j : Fin J) (r : Fin N) (l : Fin L) (c : Fin N),
      (j : ℕ) ≠ (l : ℕ) → B.row (j, r) (l, c) = 0 := fun j r l c hne ↦ by
    simp [B, blockCirculant_apply, diagRect, hne]
  have hB_diag : ∀ (k : Fin (min J L)) (r c : Fin N),
      B.row (jIdx k, r) (lIdx k, c) = (polyCirculant N (polyQuotMk N (s k.1))).row r c :=
    fun k r c ↦ by simp [B, blockCirculant_apply, diagRect, jIdx, lIdx]
  have hW_supp : ∀ (k : Fin (min J L)) (w : Fin L × Fin N → ZMod 2),
      w ∈ W k → ∀ (l : Fin L) (c : Fin N), l ≠ lIdx k → w (l, c) = 0 := by
    intro k w hw
    induction hw using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨r, rfl⟩ := hmem
      intro l c hl
      exact hB_off _ _ _ _ fun heq ↦ hl (Fin.ext heq.symm)
    | zero => intro _ _ _; rfl
    | add x y _ _ ihx ihy => intro l c hl; simp [ihx l c hl, ihy l c hl]
    | smul a x _ ihx => intro l c hl; simp [ihx l c hl]
  have hspan_eq : Submodule.span (ZMod 2) (Set.range B.row) = ⨆ k : Fin (min J L), W k := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun k ↦ Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨j, r⟩, rfl⟩
      by_cases hj : (j : ℕ) < min J L
      · let k : Fin (min J L) := ⟨j.1, hj⟩
        have hjk : jIdx k = j := Fin.ext rfl
        exact Submodule.mem_iSup_of_mem k (Submodule.subset_span ⟨r, by rw [hjk]⟩)
      · have hzero : B.row (j, r) = 0 := by ext ⟨l, c⟩; apply hB_off; omega
        rw [hzero]; exact Submodule.zero_mem _
    · rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨(jIdx k, r), rfl⟩
  have hindep : iSupIndep W := by
    rw [iSupIndep_def]
    intro k
    rw [disjoint_iff]
    ext w
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hwk, hrest⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    let S : Submodule (ZMod 2) (Fin L × Fin N → ZMod 2) :=
      LinearMap.ker (LinearMap.pi fun c : Fin N ↦ LinearMap.proj (lIdx k, c))
    have hrest_zero : ∀ c : Fin N, w (lIdx k, c) = 0 := by
      have hle : (⨆ (k' : Fin (min J L)) (_ : k' ≠ k), W k') ≤ S := by
        refine iSup₂_le fun k' hk' v hv ↦ ?_
        rw [LinearMap.mem_ker]
        ext c
        exact hW_supp k' v hv (lIdx k) c fun heq ↦ hk' (Fin.ext (congrArg Fin.val heq).symm)
      exact fun c ↦ congrFun (LinearMap.mem_ker.mp (hle hrest)) c
    ext ⟨l, c⟩
    by_cases hl : l = lIdx k
    · subst hl; exact hrest_zero c
    · exact hW_supp k w hwk l c hl
  have hfinrank_W : ∀ k : Fin (min J L),
      Module.finrank (ZMod 2) (W k) = (polyCirculant N (polyQuotMk N (s k.1))).rank := by
    intro k
    let proj : (Fin L × Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) :=
      { toFun := fun w c ↦ w (lIdx k, c), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hmap_eq : (W k).map proj = (polyCirculant N (polyQuotMk N (s k.1))).generatedBy := by
      rw [Matrix.generatedBy_eq_span_rows, Submodule.map_span, ← Set.range_comp]
      congr 1
      ext v
      simp only [Set.mem_range, Function.comp_apply]
      refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩
      · ext c; rw [← hr]; exact (hB_diag k r c).symm
      · ext c; rw [← hr]; exact hB_diag k r c
    have hinj : Function.Injective (proj.domRestrict (W k)) := by
      intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
      apply Subtype.ext
      ext ⟨l, c⟩
      dsimp only
      by_cases hl : l = lIdx k
      · subst hl; exact congrFun h c
      · rw [hW_supp k w₁ hw₁ l c hl, hW_supp k w₂ hw₂ l c hl]
    have hsurj : Function.Surjective
        ((proj.domRestrict (W k)).codRestrict
          (polyCirculant N (polyQuotMk N (s k.1))).generatedBy fun ⟨w, hw⟩ ↦ by
            rw [← hmap_eq]; exact Submodule.mem_map_of_mem hw) := by
      rintro ⟨v, hv⟩
      rw [← hmap_eq, Submodule.mem_map] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact ⟨⟨w, hw⟩, Subtype.ext rfl⟩
    let equiv : W k ≃ₗ[ZMod 2] (polyCirculant N (polyQuotMk N (s k.1))).generatedBy :=
      LinearEquiv.ofBijective _ ⟨fun a b h ↦ hinj (congrArg Subtype.val h), hsurj⟩
    rw [equiv.finrank_eq, Matrix.finrank_generatedBy]
  rw [Matrix.rank_eq_finrank_span_row, hspan_eq,
    TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep]
  simp_rw [hfinrank_W]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ (polyCirculant N (polyQuotMk N (s k))).rank) (min J L)

private lemma natDegree_invariantFactor_diagRect (N : ℕ) {J L : ℕ}
    {s : ℕ → (ZMod 2)[X]} (hs : ∀ k, s k ∣ s (k + 1)) {k : ℕ} (hk : k < J) :
    (invariantFactor N (diagRect J L s) (k + 1)).natDegree =
      if k < min J L then (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree else N := by
  have hs_mono : ∀ a b, a ≤ b → s a ∣ s b := by
    intro a b hab
    induction hab with
    | refl => exact dvd_rfl
    | step _ ih => exact dvd_trans ih (hs _)
  by_cases hkmin : k < min J L
  · simp only [hkmin, ↓reduceIte]
    have hkL : k ≤ L := by omega
    have hk1L : k + 1 ≤ L := by omega
    rw [invariantFactor_def, Nat.add_sub_cancel,
      gammaMinor_diagRect hs (Nat.le_of_lt hk),
      gammaMinor_diagRect hs (Nat.succ_le_of_lt hk)]
    simp only [hkL, hk1L, ↓reduceIte, Finset.prod_range_succ]
    by_cases hp0 : (∏ m ∈ Finset.range k, s m) = 0
    · obtain ⟨m, hm, hsm⟩ := Finset.prod_eq_zero_iff.mp hp0
      have hsk0 : s k = 0 :=
        zero_dvd_iff.mp (hsm ▸ hs_mono m k (Nat.le_of_lt (Finset.mem_range.mp hm)))
      rw [hp0, hsk0, mul_zero, EuclideanDomain.div_zero]
    · rw [mul_div_cancel_left₀ _ hp0]
  · simp only [hkmin, ↓reduceIte]
    have hk1L : ¬ (k + 1 ≤ L) := by omega
    rw [invariantFactor_def, Nat.add_sub_cancel,
      gammaMinor_diagRect hs (Nat.succ_le_of_lt hk)]
    simp only [hk1L, ↓reduceIte, EuclideanDomain.zero_div, EuclideanDomain.gcd_zero_left,
      natDegree_polyModulus]

/-- **Theorem 1** of Nourozi, Smarandache, and Mitchell (`arXiv:2610.19459v1`):
for a `J × L` polynomial matrix `M` over `(ZMod 2)[X]`, the `(ZMod 2)`-rank of its `JN × LN`
circulant expansion `blockCirculant N (M.map (polyQuotMk N))` equals
`J * N - ∑ i ∈ Finset.Icc 1 J, (invariantFactor N M i).natDegree`. -/
theorem rank_blockCirculant_eq (N : ℕ) [NeZero N] {J L : ℕ}
    (M : Matrix (Fin J) (Fin L) (ZMod 2)[X]) :
    (blockCirculant N (M.map (polyQuotMk N))).rank =
      J * N - ∑ i ∈ Finset.Icc 1 J, (invariantFactor N M i).natDegree := by
  obtain ⟨s, hs, hgamma, hrank⟩ := exists_smithNormalForm M
  have hinv : ∀ i, invariantFactor N M i = invariantFactor N (diagRect J L s) i := fun i ↦ by
    rw [invariantFactor_def, invariantFactor_def, hgamma i, hgamma (i - 1)]
  simp_rw [hinv]
  rw [hrank N, rank_blockCirculant_diagRect]
  have hsum_Icc : ∑ i ∈ Finset.Icc 1 J, (invariantFactor N (diagRect J L s) i).natDegree =
      ∑ k ∈ Finset.range J, (invariantFactor N (diagRect J L s) (k + 1)).natDegree := by
    have hIcc : Finset.Icc 1 J = (Finset.range J).image (· + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, hJ⟩ ↦ ⟨i - 1, by omega, by omega⟩, fun ⟨k, hk, hki⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  rw [hsum_Icc]
  have hsplit : ∑ k ∈ Finset.range J, (invariantFactor N (diagRect J L s) (k + 1)).natDegree =
      (∑ k ∈ Finset.range (min J L), (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree) +
        (J - min J L) * N := by
    have hmin_le : min J L ≤ J := Nat.min_le_left J L
    rw [← Finset.sum_range_add_sum_Ico _ hmin_le]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [natDegree_invariantFactor_diagRect N hs (lt_of_lt_of_le hk hmin_le), hk]
    · have hconst : ∀ k ∈ Finset.Ico (min J L) J,
          (invariantFactor N (diagRect J L s) (k + 1)).natDegree = N := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        simp [natDegree_invariantFactor_diagRect N hs hk.2, Nat.not_lt.mpr hk.1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [hsplit]
  have hdeg_le : ∀ k ∈ Finset.range (min J L),
      (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree ≤ N := by
    intro k _
    have hdvd : EuclideanDomain.gcd (s k) (polyModulus N) ∣ polyModulus N :=
      EuclideanDomain.gcd_dvd_right (s k) (polyModulus N)
    calc
      (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree ≤ (polyModulus N).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd (polyModulus_ne_zero N)
      _ = N := natDegree_polyModulus N
  have hsum_sub : (∑ k ∈ Finset.range (min J L),
      (N - (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree)) +
      (∑ k ∈ Finset.range (min J L),
        (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree) =
      min J L * N := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.range (min J L),
        (N - (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree) +
          (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree = N := fun k hk ↦
      Nat.sub_add_cancel (hdeg_le k hk)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hJN : min J L * N + (J - min J L) * N = J * N := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.min_le_left J L)]
  have hrank_sum : (∑ k ∈ Finset.range (min J L), (polyCirculant N (polyQuotMk N (s k))).rank) =
      ∑ k ∈ Finset.range (min J L),
        (N - (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree) :=
    Finset.sum_congr rfl fun k _ ↦ rank_polyCirculant N (s k)
  rw [hrank_sum]
  have htotal : (∑ k ∈ Finset.range (min J L),
      (N - (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree)) +
      ((∑ k ∈ Finset.range (min J L),
        (EuclideanDomain.gcd (s k) (polyModulus N)).natDegree) +
        (J - min J L) * N) = J * N := by
    rw [← add_assoc, hsum_sub, hJN]
  exact Nat.eq_sub_of_add_eq htotal

/-- Specialization of Theorem 1 directly to a polynomial matrix
`H : Matrix (Fin J) (Fin L) (PolyQuotRing N)` via canonical representatives `H.map (polyRep N)`. -/
theorem rank_blockCirculant_eq_of_polyQuotRing (N : ℕ) [NeZero N] {J L : ℕ}
    (H : Matrix (Fin J) (Fin L) (PolyQuotRing N)) :
    (blockCirculant N H).rank =
      J * N - ∑ i ∈ Finset.Icc 1 J, (invariantFactor N (H.map (polyRep N)) i).natDegree := by
  have hmap : (H.map (polyRep N)).map (polyQuotMk N) = H := by
    ext j l
    simp [polyQuotMk_polyRep]
  conv_lhs => rw [← hmap]
  exact rank_blockCirculant_eq N (H.map (polyRep N))

end Papers.arxiv_2610_19459
