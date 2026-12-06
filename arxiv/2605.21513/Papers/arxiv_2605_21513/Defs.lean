module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirali Fatehizadeh, "On the Natural
   Density of Monic Integer Polynomials with Roots in a Fixed Number Field", arXiv:2605.21513,
   https://arxiv.org/abs/2605.21513. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Definitions and Parameter Space for Monic Integer Polynomials with Roots in a Number Field

This module formalizes the foundational definitions of Section 2 and Section 3 of
Amirali Fatehizadeh, *"On the Natural Density of Monic Integer Polynomials with Roots in a
Fixed Number Field"* (`arXiv:2605.21513`):

* `monicIntPolys n` ($\mathcal{P}_n$): the set of monic integer polynomials of degree $n$.
* `coeffVec n` and `ofCoeffVec n`: the bijection identifying $P \in \mathcal{P}_n$ with its
  coefficient vector $(a_0, \dots, a_{n-1}) \in \mathbb{Z}^n$.
* `coeffVecSupNorm n P` and `Polynomial.supNorm P`: the $\ell^\infty$-height $H(P)$ on
  coefficient vectors and on general integer polynomials, together with their compatibility on
  $\mathcal{P}_n$.
* `paramBox n H` ($\mathcal{B}_n(H)$) and `paramBoxFinset n H`: the finite parametric box of
  monic integer polynomials of degree $n$ with height at most $H$, of cardinality $(2H + 1)^n$.
* `densityRatio n S H`, `upperNaturalDensity n S` ($\overline{d}(S)$), `lowerNaturalDensity n S`,
  and `HasNaturalDensity n S d`: the upper natural density and natural density of $S \subseteq
  \mathcal{P}_n$, including finite subadditivity.
* `polysWithRootIn K n`, `targetPolys K n H` ($M_K(H)$), `redPolys K n H` ($\mathrm{red}_n(H)$),
  `irrPolys K n H` ($\mathrm{irr}_n(H)$), and `subfieldsOfDeg K n` ($\mathrm{Sub}_n(K)$).
-/

public section

namespace Papers.arxiv_2605_21513

open Filter Polynomial Set
open scoped BigOperators Topology

/-! ### Parameter Space $\mathcal{P}_n$ and Coefficient Vectors -/

/-- The set $\mathcal{P}_n$ of all monic integer polynomials of degree $n$ (Section 2, p. 3). -/
def monicIntPolys (n : ℕ) : Set ℤ[X] :=
  {P : ℤ[X] | P.Monic ∧ P.natDegree = n}

theorem monicIntPolys_def (n : ℕ) :
    monicIntPolys n = {P : ℤ[X] | P.Monic ∧ P.natDegree = n} := by
  rfl

@[simp]
theorem mem_monicIntPolys {n : ℕ} {P : ℤ[X]} :
    P ∈ monicIntPolys n ↔ P.Monic ∧ P.natDegree = n := by
  rfl

theorem monic_of_mem_monicIntPolys {n : ℕ} {P : ℤ[X]} (hP : P ∈ monicIntPolys n) :
    P.Monic := by
  exact hP.1

theorem natDegree_of_mem_monicIntPolys {n : ℕ} {P : ℤ[X]} (hP : P ∈ monicIntPolys n) :
    P.natDegree = n := by
  exact hP.2

theorem ne_zero_of_mem_monicIntPolys {n : ℕ} {P : ℤ[X]} (hP : P ∈ monicIntPolys n) :
    P ≠ 0 := by
  exact hP.1.ne_zero

theorem coeff_self_of_mem_monicIntPolys {n : ℕ} {P : ℤ[X]} (hP : P ∈ monicIntPolys n) :
    P.coeff n = 1 := by
  rw [← hP.2]
  exact hP.1.leadingCoeff

theorem coeff_eq_zero_of_mem_monicIntPolys_of_lt {n i : ℕ} {P : ℤ[X]}
    (hP : P ∈ monicIntPolys n) (hi : n < i) : P.coeff i = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  simpa [hP.2] using hi

theorem X_pow_mem_monicIntPolys (n : ℕ) : (X ^ n : ℤ[X]) ∈ monicIntPolys n := by
  exact ⟨monic_X_pow n, natDegree_X_pow n⟩

/-- The coefficient vector $\boldsymbol{a} = (a_0, \dots, a_{n-1}) \in \mathbb{Z}^n$ of a degree-$n$
polynomial $P(x) = x^n + a_{n-1}x^{n-1} + \dots + a_0$ (Section 2, p. 3). -/
def coeffVec (n : ℕ) (P : ℤ[X]) : Fin n → ℤ :=
  fun i => P.coeff i.val

theorem coeffVec_def (n : ℕ) (P : ℤ[X]) :
    coeffVec n P = fun i => P.coeff i.val := by
  rfl

@[simp]
theorem coeffVec_apply (n : ℕ) (P : ℤ[X]) (i : Fin n) :
    coeffVec n P i = P.coeff i.val := by
  rfl

/-- The monic integer polynomial $x^n + \sum_{i=0}^{n-1} a_i x^i \in \mathcal{P}_n$ reconstructed
from its coefficient vector $\boldsymbol{a} \in \mathbb{Z}^n$. -/
noncomputable def ofCoeffVec (n : ℕ) (a : Fin n → ℤ) : ℤ[X] :=
  X ^ n + ∑ i : Fin n, monomial i.val (a i)

theorem ofCoeffVec_def (n : ℕ) (a : Fin n → ℤ) :
    ofCoeffVec n a = X ^ n + ∑ i : Fin n, monomial i.val (a i) := by
  rfl

@[simp]
theorem coeff_ofCoeffVec_lt (n : ℕ) (a : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    (ofCoeffVec n a).coeff k = a ⟨k, hk⟩ := by
  rw [ofCoeffVec, coeff_add, coeff_X_pow]
  have hsum : (∑ i : Fin n, monomial i.val (a i)).coeff k =
      ∑ i : Fin n, (monomial i.val (a i)).coeff k := by simp
  rw [hsum, Finset.sum_eq_single ⟨k, hk⟩]
  · simp [hk.ne]
  · rintro ⟨j, hj⟩ _ hne
    have hjk : j ≠ k := fun h => hne (Fin.ext h)
    simp [coeff_monomial, hjk]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

@[simp]
theorem coeff_ofCoeffVec_self (n : ℕ) (a : Fin n → ℤ) :
    (ofCoeffVec n a).coeff n = 1 := by
  rw [ofCoeffVec, coeff_add, coeff_X_pow_self]
  suffices (∑ i : Fin n, monomial i.val (a i)).coeff n = 0 by omega
  simp [coeff_monomial, Fin.is_lt, ne_of_lt]

@[simp]
theorem coeff_ofCoeffVec_gt (n : ℕ) (a : Fin n → ℤ) {k : ℕ} (hk : n < k) :
    (ofCoeffVec n a).coeff k = 0 := by
  rw [ofCoeffVec, coeff_add, coeff_X_pow]
  have hne : ∀ i : Fin n, i.val ≠ k := fun i => (lt_trans i.isLt hk).ne
  simp [hk.ne', coeff_monomial, hne]

theorem ofCoeffVec_mem_monicIntPolys (n : ℕ) (a : Fin n → ℤ) :
    ofCoeffVec n a ∈ monicIntPolys n := by
  have hdeg_le : (ofCoeffVec n a).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    exact coeff_ofCoeffVec_gt n a hN
  have hdeg_eq : (ofCoeffVec n a).natDegree = n := by
    refine le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_ofCoeffVec_self]
    exact one_ne_zero
  refine ⟨?_, hdeg_eq⟩
  rw [Monic, leadingCoeff, hdeg_eq, coeff_ofCoeffVec_self]

@[simp]
theorem coeffVec_ofCoeffVec (n : ℕ) (a : Fin n → ℤ) :
    coeffVec n (ofCoeffVec n a) = a := by
  classical
  ext i
  exact coeff_ofCoeffVec_lt n a i.isLt

theorem ofCoeffVec_coeffVec {n : ℕ} {P : ℤ[X]} (hP : P ∈ monicIntPolys n) :
    ofCoeffVec n (coeffVec n P) = P := by
  classical
  ext k
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · simp [hlt]
  · rw [coeff_ofCoeffVec_self, coeff_self_of_mem_monicIntPolys hP]
  · rw [coeff_ofCoeffVec_gt n _ hgt, coeff_eq_zero_of_mem_monicIntPolys_of_lt hP hgt]

theorem coeffVec_injOn (n : ℕ) : Set.InjOn (coeffVec n) (monicIntPolys n) := by
  intro P hP Q hQ hPQ
  rw [← ofCoeffVec_coeffVec hP, ← ofCoeffVec_coeffVec hQ, hPQ]

@[simp]
theorem ofCoeffVec_injective (n : ℕ) : Function.Injective (ofCoeffVec n) := by
  intro a b hab
  have h := congrArg (coeffVec n) hab
  simpa using h

/-! ### Polynomial Height and the Parametric Box $\mathcal{B}_n(H)$ -/

/-- The $\ell^\infty$-norm $\max_{0 \le i \le n-1} |a_i|$ of the non-leading coefficient vector of
a degree-$n$ monic integer polynomial (Section 2, p. 3). -/
def coeffVecSupNorm (n : ℕ) (P : ℤ[X]) : ℕ :=
  Finset.univ.sup fun i : Fin n => (P.coeff i.val).natAbs

theorem coeffVecSupNorm_def (n : ℕ) (P : ℤ[X]) :
    coeffVecSupNorm n P = Finset.univ.sup fun i : Fin n => (P.coeff i.val).natAbs := by
  rfl

theorem natAbs_coeff_le_coeffVecSupNorm {n : ℕ} (P : ℤ[X]) {i : ℕ} (hi : i < n) :
    (P.coeff i).natAbs ≤ coeffVecSupNorm n P := by
  exact Finset.le_sup (f := fun j : Fin n => (P.coeff j.val).natAbs) (Finset.mem_univ ⟨i, hi⟩)

theorem coeffVecSupNorm_le_iff {n H : ℕ} {P : ℤ[X]} :
    coeffVecSupNorm n P ≤ H ↔ ∀ i < n, (P.coeff i).natAbs ≤ H := by
  rw [coeffVecSupNorm, Finset.sup_le_iff]
  constructor
  · intro h i hi
    exact h ⟨i, hi⟩ (Finset.mem_univ _)
  · rintro h ⟨i, hi⟩ _
    exact h i hi

@[simp]
theorem coeffVecSupNorm_X_pow (n : ℕ) : coeffVecSupNorm n (X ^ n : ℤ[X]) = 0 := by
  rw [← Nat.le_zero, coeffVecSupNorm_le_iff]
  intro i hi
  simp [coeff_X_pow, hi.ne]

theorem coeffVecSupNorm_eq_zero_iff {n : ℕ} {P : ℤ[X]} (hP : P ∈ monicIntPolys n) :
    coeffVecSupNorm n P = 0 ↔ P = X ^ n := by
  constructor
  · intro h0
    have hle : coeffVecSupNorm n P ≤ 0 := le_of_eq h0
    rw [coeffVecSupNorm_le_iff] at hle
    ext k
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · have hk0 : (P.coeff k).natAbs = 0 := Nat.eq_zero_of_le_zero (hle k hlt)
      simp [Int.natAbs_eq_zero.mp hk0, coeff_X_pow, hlt.ne]
    · rw [coeff_self_of_mem_monicIntPolys hP, coeff_X_pow_self]
    · simp [coeff_eq_zero_of_mem_monicIntPolys_of_lt hP hgt, coeff_X_pow, hgt.ne']
  · rintro rfl
    exact coeffVecSupNorm_X_pow n

private theorem norm_int_eq_natAbs (z : ℤ) : ‖z‖ = (z.natAbs : ℝ) := by
  simp [Int.norm_eq_abs]

theorem supNorm_eq_max_coeffVecSupNorm {n : ℕ} {P : ℤ[X]} (hP : P ∈ monicIntPolys n) :
    P.supNorm = max 1 (coeffVecSupNorm n P : ℝ) := by
  apply le_antisymm
  · rw [Polynomial.supNorm_eq_iSup]
    refine ciSup_le fun k => ?_
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · rw [norm_int_eq_natAbs]
      exact le_max_of_le_right (Nat.cast_le.mpr (natAbs_coeff_le_coeffVecSupNorm P hlt))
    · rw [coeff_self_of_mem_monicIntPolys hP, norm_one]
      exact le_max_left _ _
    · rw [coeff_eq_zero_of_mem_monicIntPolys_of_lt hP hgt, norm_zero]
      exact le_max_of_le_left zero_le_one
  · refine max_le ?_ ?_
    · have h1 : ‖P.coeff n‖ ≤ P.supNorm := P.le_supNorm n
      rwa [coeff_self_of_mem_monicIntPolys hP, norm_one] at h1
    · rw [coeffVecSupNorm]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Polynomial.supNorm_nonneg]
      · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun j : Fin n => (P.coeff j.val).natAbs)
        rw [hi, ← norm_int_eq_natAbs]
        exact P.le_supNorm i.val

theorem supNorm_eq_coeffVecSupNorm_of_ne_X_pow {n : ℕ} {P : ℤ[X]}
    (hP : P ∈ monicIntPolys n) (hne : P ≠ X ^ n) :
    P.supNorm = (coeffVecSupNorm n P : ℝ) := by
  rw [supNorm_eq_max_coeffVecSupNorm hP, max_eq_right]
  have hpos : 1 ≤ coeffVecSupNorm n P :=
    Nat.one_le_iff_ne_zero.mpr ((coeffVecSupNorm_eq_zero_iff hP).not.mpr hne)
  exact_mod_cast hpos

theorem supNorm_le_iff_coeffVecSupNorm_le {n H : ℕ} {P : ℤ[X]}
    (hP : P ∈ monicIntPolys n) (hH : 1 ≤ H) :
    P.supNorm ≤ (H : ℝ) ↔ coeffVecSupNorm n P ≤ H := by
  rw [supNorm_eq_max_coeffVecSupNorm hP, max_le_iff]
  have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  simp [h1]

/-- The parametric box $\mathcal{B}_n(H) = \{P \in \mathcal{P}_n \mid H(P) \le H\}$
(Section 2, p. 3). -/
def paramBox (n H : ℕ) : Set ℤ[X] :=
  {P ∈ monicIntPolys n | coeffVecSupNorm n P ≤ H}

theorem paramBox_def (n H : ℕ) :
    paramBox n H = {P ∈ monicIntPolys n | coeffVecSupNorm n P ≤ H} := by
  rfl

@[simp]
theorem mem_paramBox {n H : ℕ} {P : ℤ[X]} :
    P ∈ paramBox n H ↔ P ∈ monicIntPolys n ∧ coeffVecSupNorm n P ≤ H := by
  rfl

theorem mem_paramBox_iff_supNorm_le {n H : ℕ} {P : ℤ[X]} (hH : 1 ≤ H) :
    P ∈ paramBox n H ↔ P ∈ monicIntPolys n ∧ P.supNorm ≤ (H : ℝ) := by
  refine and_congr_right fun hP => ?_
  exact (supNorm_le_iff_coeffVecSupNorm_le hP hH).symm

theorem paramBox_mono {n H₁ H₂ : ℕ} (h : H₁ ≤ H₂) :
    paramBox n H₁ ⊆ paramBox n H₂ := by
  exact fun _ hP => ⟨hP.1, le_trans hP.2 h⟩

/-- The finite set of coefficient vectors in $[ -H, H ]^n \subseteq \mathbb{Z}^n$. -/
def coeffBoxFinset (n H : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n => Finset.Icc (-(H : ℤ)) (H : ℤ)

@[simp]
theorem mem_coeffBoxFinset {n H : ℕ} {a : Fin n → ℤ} :
    a ∈ coeffBoxFinset n H ↔ ∀ i : Fin n, (a i).natAbs ≤ H := by
  rw [coeffBoxFinset, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc]
  omega

@[simp]
theorem card_coeffBoxFinset (n H : ℕ) :
    (coeffBoxFinset n H).card = (2 * H + 1) ^ n := by
  rw [coeffBoxFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  have h : (H : ℤ) + 1 - -(H : ℤ) = ((2 * H + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, Int.toNat_natCast]

/-- The finite set representation of the parametric box $\mathcal{B}_n(H)$. -/
noncomputable def paramBoxFinset (n H : ℕ) : Finset ℤ[X] :=
  (coeffBoxFinset n H).map ⟨ofCoeffVec n, ofCoeffVec_injective n⟩

@[simp]
theorem mem_paramBoxFinset {n H : ℕ} {P : ℤ[X]} :
    P ∈ paramBoxFinset n H ↔ P ∈ paramBox n H := by
  classical
  rw [paramBoxFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_coeffBoxFinset] at ha
    refine ⟨ofCoeffVec_mem_monicIntPolys n a, coeffVecSupNorm_le_iff.mpr ?_⟩
    intro i hi
    rw [coeff_ofCoeffVec_lt n a hi]
    exact ha ⟨i, hi⟩
  · rintro ⟨hP, hH⟩
    refine ⟨coeffVec n P, ?_, ofCoeffVec_coeffVec hP⟩
    rw [mem_coeffBoxFinset]
    intro i
    exact (coeffVecSupNorm_le_iff.mp hH) i.val i.isLt

@[simp]
theorem coe_paramBoxFinset (n H : ℕ) :
    (paramBoxFinset n H : Set ℤ[X]) = paramBox n H := by
  ext P
  exact mem_paramBoxFinset

theorem finite_paramBox (n H : ℕ) : (paramBox n H).Finite := by
  rw [← coe_paramBoxFinset]
  exact Finset.finite_toSet _

@[simp]
theorem card_paramBoxFinset (n H : ℕ) :
    (paramBoxFinset n H).card = (2 * H + 1) ^ n := by
  rw [paramBoxFinset, Finset.card_map, card_coeffBoxFinset]

/-- The cardinality of the parametric box $\mathcal{B}_n(H)$ is $(2H + 1)^n$
(Section 2, p. 3, l. 108). -/
@[simp]
theorem ncard_paramBox (n H : ℕ) :
    (paramBox n H).ncard = (2 * H + 1) ^ n := by
  rw [← coe_paramBoxFinset, Set.ncard_coe_finset, card_paramBoxFinset]

theorem ncard_paramBox_pos (n H : ℕ) : 0 < (paramBox n H).ncard := by
  rw [ncard_paramBox]
  positivity

/-- The number of monic polynomials of degree $d$ whose non-leading coefficient height is
exactly $k \ge 1$ equals $(2k + 1)^d - (2k - 1)^d$ (Section 3, p. 5, l. 202). -/
theorem ncard_monicIntPolys_coeffVecSupNorm_eq (d k : ℕ) (hk : 1 ≤ k) :
    {P ∈ monicIntPolys d | coeffVecSupNorm d P = k}.ncard =
      (2 * k + 1) ^ d - (2 * k - 1) ^ d := by
  have hdiff : {P ∈ monicIntPolys d | coeffVecSupNorm d P = k} =
      paramBox d k \ paramBox d (k - 1) := by
    ext P
    simp only [Set.mem_ofPred, Set.mem_sdiff, mem_paramBox]
    constructor
    · rintro ⟨hP, rfl⟩
      refine ⟨⟨hP, le_rfl⟩, fun h => ?_⟩
      have hlt : coeffVecSupNorm d P ≤ coeffVecSupNorm d P - 1 := h.2
      omega
    · rintro ⟨⟨hP, hle⟩, hnot⟩
      refine ⟨hP, ?_⟩
      have hgt : ¬ coeffVecSupNorm d P ≤ k - 1 := fun h => hnot ⟨hP, h⟩
      omega
  have hsub : paramBox d (k - 1) ⊆ paramBox d k := paramBox_mono (Nat.sub_le k 1)
  rw [hdiff, Set.ncard_sdiff hsub (finite_paramBox d (k - 1)),
    ncard_paramBox, ncard_paramBox]
  congr 2
  omega

/-! ### Statistical Distribution and Upper Natural Density -/

/-- The finite-box density ratio $\#(S \cap \mathcal{B}_n(H)) / \#\mathcal{B}_n(H)$ at height $H$.
-/
noncomputable def densityRatio (n : ℕ) (S : Set ℤ[X]) (H : ℕ) : ℝ :=
  ((S ∩ paramBox n H).ncard : ℝ) / ((paramBox n H).ncard : ℝ)

theorem densityRatio_def (n : ℕ) (S : Set ℤ[X]) (H : ℕ) :
    densityRatio n S H = ((S ∩ paramBox n H).ncard : ℝ) / ((paramBox n H).ncard : ℝ) := by
  rfl

theorem densityRatio_nonneg (n : ℕ) (S : Set ℤ[X]) (H : ℕ) :
    0 ≤ densityRatio n S H := by
  unfold densityRatio
  positivity

theorem densityRatio_le_one (n : ℕ) (S : Set ℤ[X]) (H : ℕ) :
    densityRatio n S H ≤ 1 := by
  unfold densityRatio
  rw [div_le_one (Nat.cast_pos.mpr (ncard_paramBox_pos n H))]
  exact Nat.cast_le.mpr
    (Set.ncard_le_ncard Set.inter_subset_right (ht := finite_paramBox n H))

theorem densityRatio_mono (n : ℕ) {S T : Set ℤ[X]} (hST : S ⊆ T) (H : ℕ) :
    densityRatio n S H ≤ densityRatio n T H := by
  unfold densityRatio
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hST)
    (ht := (finite_paramBox n H).subset Set.inter_subset_right))

theorem densityRatio_union_le (n : ℕ) (S T : Set ℤ[X]) (H : ℕ) :
    densityRatio n (S ∪ T) H ≤ densityRatio n S H + densityRatio n T H := by
  unfold densityRatio
  rw [← add_div, Set.union_inter_distrib_right]
  gcongr
  exact_mod_cast Set.ncard_union_le (S ∩ paramBox n H) (T ∩ paramBox n H)

theorem isBoundedUnder_le_densityRatio (n : ℕ) (S : Set ℤ[X]) :
    IsBoundedUnder (· ≤ ·) atTop (densityRatio n S) := by
  exact ⟨1, eventually_map.mpr (Eventually.of_forall (densityRatio_le_one n S))⟩

theorem isCoboundedUnder_le_densityRatio (n : ℕ) (S : Set ℤ[X]) :
    IsCoboundedUnder (· ≤ ·) atTop (densityRatio n S) := by
  exact isCoboundedUnder_le_of_le atTop (densityRatio_nonneg n S)

theorem isBoundedUnder_ge_densityRatio (n : ℕ) (S : Set ℤ[X]) :
    IsBoundedUnder (· ≥ ·) atTop (densityRatio n S) := by
  exact ⟨0, eventually_map.mpr (Eventually.of_forall (densityRatio_nonneg n S))⟩

theorem isCoboundedUnder_ge_densityRatio (n : ℕ) (S : Set ℤ[X]) :
    IsCoboundedUnder (· ≥ ·) atTop (densityRatio n S) := by
  exact isCoboundedUnder_ge_of_le atTop (densityRatio_le_one n S)

/-- The upper natural density $\overline{d}(S) = \limsup_{H \to \infty}
\frac{\#(S \cap \mathcal{B}_n(H))}{\#\mathcal{B}_n(H)}$ (Section 2, p. 3, l. 110). -/
noncomputable def upperNaturalDensity (n : ℕ) (S : Set ℤ[X]) : ℝ :=
  limsup (densityRatio n S) atTop

theorem upperNaturalDensity_def (n : ℕ) (S : Set ℤ[X]) :
    upperNaturalDensity n S = limsup (densityRatio n S) atTop := by
  rfl

/-- The lower natural density $\underline{d}(S) = \liminf_{H \to \infty}
\frac{\#(S \cap \mathcal{B}_n(H))}{\#\mathcal{B}_n(H)}$. -/
noncomputable def lowerNaturalDensity (n : ℕ) (S : Set ℤ[X]) : ℝ :=
  liminf (densityRatio n S) atTop

theorem lowerNaturalDensity_def (n : ℕ) (S : Set ℤ[X]) :
    lowerNaturalDensity n S = liminf (densityRatio n S) atTop := by
  rfl

/-- The predicate that a subset $S \subseteq \mathcal{P}_n$ has natural density $d$. -/
def HasNaturalDensity (n : ℕ) (S : Set ℤ[X]) (d : ℝ) : Prop :=
  Tendsto (densityRatio n S) atTop (nhds d)

theorem hasNaturalDensity_def (n : ℕ) (S : Set ℤ[X]) (d : ℝ) :
    HasNaturalDensity n S d ↔ Tendsto (densityRatio n S) atTop (nhds d) := by
  rfl

theorem upperNaturalDensity_nonneg (n : ℕ) (S : Set ℤ[X]) :
    0 ≤ upperNaturalDensity n S := by
  exact le_limsup_of_frequently_le (Frequently.of_forall (densityRatio_nonneg n S))
    (isBoundedUnder_le_densityRatio n S)

theorem upperNaturalDensity_le_one (n : ℕ) (S : Set ℤ[X]) :
    upperNaturalDensity n S ≤ 1 := by
  exact limsup_le_of_le (isCoboundedUnder_le_densityRatio n S)
    (Eventually.of_forall (densityRatio_le_one n S))

theorem upperNaturalDensity_mono (n : ℕ) {S T : Set ℤ[X]} (hST : S ⊆ T) :
    upperNaturalDensity n S ≤ upperNaturalDensity n T := by
  exact limsup_le_limsup (Eventually.of_forall (densityRatio_mono n hST))
    (isCoboundedUnder_le_densityRatio n S) (isBoundedUnder_le_densityRatio n T)

/-- Finite subadditivity of the upper natural density (Section 2, p. 3, l. 112). -/
theorem upperNaturalDensity_union_le (n : ℕ) (S T : Set ℤ[X]) :
    upperNaturalDensity n (S ∪ T) ≤ upperNaturalDensity n S + upperNaturalDensity n T := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hS : ∀ᶠ H in atTop, densityRatio n S H < upperNaturalDensity n S + ε / 2 :=
    eventually_lt_of_limsup_lt (by rw [← upperNaturalDensity_def]; linarith)
      (isBoundedUnder_le_densityRatio n S)
  have hT : ∀ᶠ H in atTop, densityRatio n T H < upperNaturalDensity n T + ε / 2 :=
    eventually_lt_of_limsup_lt (by rw [← upperNaturalDensity_def]; linarith)
      (isBoundedUnder_le_densityRatio n T)
  refine limsup_le_of_le (isCoboundedUnder_le_densityRatio n (S ∪ T)) ?_
  filter_upwards [hS, hT] with H hSH hTH
  have hunion := densityRatio_union_le n S T H
  linarith

/-- If $\lim_{H \to \infty} \frac{\#(S \cap \mathcal{B}_n(H))}{\#\mathcal{B}_n(H)} = 0$, then
the upper natural density $\overline{d}(S)$ is $0$ and the natural density exists and equals $0$
(Section 3, p. 6, l. 245). -/
theorem upperNaturalDensity_eq_zero_of_tendsto_zero {n : ℕ} {S : Set ℤ[X]}
    (h : Tendsto (densityRatio n S) atTop (nhds 0)) :
    upperNaturalDensity n S = 0 := by
  exact h.limsup_eq

theorem hasNaturalDensity_zero_of_upperNaturalDensity_eq_zero {n : ℕ} {S : Set ℤ[X]}
    (h : upperNaturalDensity n S = 0) :
    HasNaturalDensity n S 0 := by
  rw [HasNaturalDensity]
  have hb1 := isBoundedUnder_le_densityRatio n S
  have hb2 := isBoundedUnder_ge_densityRatio n S
  have hliminf : liminf (densityRatio n S) atTop = 0 := by
    apply le_antisymm
    · rw [← h]
      exact liminf_le_limsup hb1 hb2
    · exact le_liminf_of_le (isCoboundedUnder_ge_densityRatio n S)
        (Eventually.of_forall (densityRatio_nonneg n S))
  exact tendsto_of_liminf_eq_limsup hliminf h hb1 hb2

/-! ### Target Polynomial Sets $M_K(H)$, $\mathrm{red}_n(H)$, $\mathrm{irr}_n(H)$, and
$\mathrm{Sub}_n(K)$ -/

/-- The family of monic integer polynomials of degree $n$ having at least one root in a field $K$
(Section 1 & Section 3, Theorem 3.1). -/
def polysWithRootIn (K : Type*) [Field K] (n : ℕ) : Set ℤ[X] :=
  {P ∈ monicIntPolys n | ∃ α : K, Polynomial.aeval α P = 0}

theorem polysWithRootIn_def (K : Type*) [Field K] (n : ℕ) :
    polysWithRootIn K n = {P ∈ monicIntPolys n | ∃ α : K, Polynomial.aeval α P = 0} := by
  rfl

@[simp]
theorem mem_polysWithRootIn {K : Type*} [Field K] {n : ℕ} {P : ℤ[X]} :
    P ∈ polysWithRootIn K n ↔ P ∈ monicIntPolys n ∧ ∃ α : K, Polynomial.aeval α P = 0 := by
  rfl

/-- The height-bounded target set $M_K(H) = \{P \in \mathcal{B}_n(H) \mid \exists \alpha \in K,
P(\alpha) = 0\}$ (Section 3, p. 5, l. 186). -/
def targetPolys (K : Type*) [Field K] (n H : ℕ) : Set ℤ[X] :=
  polysWithRootIn K n ∩ paramBox n H

theorem targetPolys_def (K : Type*) [Field K] (n H : ℕ) :
    targetPolys K n H = polysWithRootIn K n ∩ paramBox n H := by
  rfl

@[simp]
theorem mem_targetPolys {K : Type*} [Field K] {n H : ℕ} {P : ℤ[X]} :
    P ∈ targetPolys K n H ↔ P ∈ polysWithRootIn K n ∧ P ∈ paramBox n H := by
  rfl

theorem finite_targetPolys (K : Type*) [Field K] (n H : ℕ) :
    (targetPolys K n H).Finite := by
  exact (finite_paramBox n H).subset Set.inter_subset_right

/-- The reducible component $\mathrm{red}_n(H) \subseteq M_K(H)$ consisting of polynomials in
$M_K(H)$ that are reducible over $\mathbb{Q}$ (Section 3, p. 5, l. 190). -/
def redPolys (K : Type*) [Field K] (n H : ℕ) : Set ℤ[X] :=
  {P ∈ targetPolys K n H | ¬ Irreducible (P.map (algebraMap ℤ ℚ))}

theorem redPolys_def (K : Type*) [Field K] (n H : ℕ) :
    redPolys K n H = {P ∈ targetPolys K n H | ¬ Irreducible (P.map (algebraMap ℤ ℚ))} := by
  rfl

@[simp]
theorem mem_redPolys {K : Type*} [Field K] {n H : ℕ} {P : ℤ[X]} :
    P ∈ redPolys K n H ↔ P ∈ targetPolys K n H ∧ ¬ Irreducible (P.map (algebraMap ℤ ℚ)) := by
  rfl

theorem finite_redPolys (K : Type*) [Field K] (n H : ℕ) :
    (redPolys K n H).Finite := by
  exact (finite_targetPolys K n H).subset fun _ h => h.1

/-- The irreducible component $\mathrm{irr}_n(H) \subseteq M_K(H)$ consisting of polynomials in
$M_K(H)$ that are irreducible over $\mathbb{Q}$ (Section 3, p. 5, l. 190). -/
def irrPolys (K : Type*) [Field K] (n H : ℕ) : Set ℤ[X] :=
  {P ∈ targetPolys K n H | Irreducible (P.map (algebraMap ℤ ℚ))}

theorem irrPolys_def (K : Type*) [Field K] (n H : ℕ) :
    irrPolys K n H = {P ∈ targetPolys K n H | Irreducible (P.map (algebraMap ℤ ℚ))} := by
  rfl

@[simp]
theorem mem_irrPolys {K : Type*} [Field K] {n H : ℕ} {P : ℤ[X]} :
    P ∈ irrPolys K n H ↔ P ∈ targetPolys K n H ∧ Irreducible (P.map (algebraMap ℤ ℚ)) := by
  rfl

theorem finite_irrPolys (K : Type*) [Field K] (n H : ℕ) :
    (irrPolys K n H).Finite := by
  exact (finite_targetPolys K n H).subset fun _ h => h.1

/-- For a monic integer polynomial $P \in \mathcal{P}_n$, irreducibility over $\mathbb{Q}$ is
equivalent to irreducibility over $\mathbb{Z}$ (Gauss's Lemma). -/
theorem monic_irreducible_map_rat_iff {n : ℕ} {P : ℤ[X]} (hP : P ∈ monicIntPolys n) :
    Irreducible (P.map (algebraMap ℤ ℚ)) ↔ Irreducible P := by
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map hP.1).symm

/-- Disjoint decomposition $M_K(H) = \mathrm{red}_n(H) \cup \mathrm{irr}_n(H)$
(Section 3, p. 5, l. 190). -/
theorem targetPolys_eq_redPolys_union_irrPolys (K : Type*) [Field K] (n H : ℕ) :
    targetPolys K n H = redPolys K n H ∪ irrPolys K n H := by
  ext P
  simp only [mem_union, mem_redPolys, mem_irrPolys]
  tauto

theorem disjoint_redPolys_irrPolys (K : Type*) [Field K] (n H : ℕ) :
    Disjoint (redPolys K n H) (irrPolys K n H) := by
  rw [Set.disjoint_iff]
  rintro P ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  exact h1 h2

@[simp]
theorem ncard_targetPolys_eq_add (K : Type*) [Field K] (n H : ℕ) :
    (targetPolys K n H).ncard = (redPolys K n H).ncard + (irrPolys K n H).ncard := by
  rw [targetPolys_eq_redPolys_union_irrPolys,
    Set.ncard_union_eq (disjoint_redPolys_irrPolys K n H)
      (finite_redPolys K n H) (finite_irrPolys K n H)]

/-- The set $\mathrm{Sub}_n(K)$ of subfields $F \subseteq K$ of degree $[F : \mathbb{Q}] = n$
(Section 3, p. 6, l. 230). -/
def subfieldsOfDeg (K : Type*) [Field K] [Algebra ℚ K] (n : ℕ) :
    Set (IntermediateField ℚ K) :=
  {F : IntermediateField ℚ K | Module.finrank ℚ F = n}

theorem subfieldsOfDeg_def (K : Type*) [Field K] [Algebra ℚ K] (n : ℕ) :
    subfieldsOfDeg K n = {F : IntermediateField ℚ K | Module.finrank ℚ F = n} := by
  rfl

@[simp]
theorem mem_subfieldsOfDeg {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}
    {F : IntermediateField ℚ K} :
    F ∈ subfieldsOfDeg K n ↔ Module.finrank ℚ F = n := by
  rfl

/-- Any number field $K$ has only finitely many intermediate subfields $F \subseteq K$, so
$\mathrm{Sub}_n(K)$ is finite (Section 3, p. 6, l. 230). -/
local instance instFiniteIntermediateFieldRat (K : Type*) [Field K] [NumberField K] :
    Finite (IntermediateField ℚ K) := by
  exact (Field.exists_primitive_element_iff_finite_intermediateField (F := ℚ) (E := K)).mp
    ⟨inferInstance, Field.exists_primitive_element ℚ K⟩

theorem finite_subfieldsOfDeg (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (subfieldsOfDeg K n).Finite := by
  exact Set.toFinite (subfieldsOfDeg K n)

/-- If $[K : \mathbb{Q}] < n$, then $\mathrm{Sub}_n(K) = \emptyset$ (Section 3, p. 6, l. 230). -/
theorem subfieldsOfDeg_eq_empty_of_finrank_lt (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (h : Module.finrank ℚ K < n) :
    subfieldsOfDeg K n = ∅ := by
  ext F
  simp only [mem_subfieldsOfDeg, mem_empty_iff_false, iff_false]
  intro hF
  have hle : Module.finrank ℚ F ≤ Module.finrank ℚ K := by
    have hmul := Module.finrank_mul_finrank ℚ F K
    have hpos : 0 < Module.finrank F K := Module.finrank_pos
    nlinarith
  omega

end Papers.arxiv_2605_21513
