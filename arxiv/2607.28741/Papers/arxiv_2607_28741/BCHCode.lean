module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Yaoran Yang, Yutong Zhang, Haode
   Yan, Maosheng Xiong, "Counterexamples to Charpin's Conjecture on BCH codes", arXiv:2607.28741
   (v3), https://arxiv.org/abs/2607.28741v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.LocallyRepairableCode.CyclicBCH
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Papers.arxiv_2607_28741.CyclotomicDigits

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Cyclic Defining Sets, Primitive Narrow-Sense BCH Codes, Bose Distance, and Charpin's Conjecture

This module formalizes Sections I, II-A, and II-B (Eqs. 3–6) of Run Zheng, Yaoran Yang, Yutong
Zhang, Haode Yan, and Maosheng Xiong, *Counterexamples to Charpin's Conjecture on BCH codes*
(`arXiv:2607.28741v3`):

1. **Defining sets of cyclic codes (Section II-A)**:
   * `definingSet n β g`: $T(\mathcal{C}) = \{0 \le i \le n - 1 : g(\beta^i) = 0\}$.
   * `card_definingSet_eq_natDegree`, `finrank_cyclicCodeOfGenPoly_eq_card_sdiff_definingSet`
     (Eq. 3 `\label{dim}`): $\dim(\mathcal{C}) = |\{0, \dots, n - 1\} \setminus T(\mathcal{C})|$.
   * `dvd_iff_definingSet_subset`, `cyclicCodeOfGenPoly_le_iff_definingSet_subset`
     (Eq. 4 `\label{pre2}`):
     $\mathcal{C} \subseteq \mathcal{C}' \iff T(\mathcal{C}') \subseteq T(\mathcal{C})$.
   * `definingSet_eq_image_val_coding_definingSet`: bridge to `Coding.definingSet`.
2. **LCM of minimal polynomials and cyclotomic coset defining sets (Section II-B)**:
   * `aeval_minpoly_pow_eq_zero_iff_mem_cyclotomicCosetNat`: $\beta^i$ is a root of $m_a(x)$
     if and only if $i \in C_a$.
   * `map_minpoly_pow_eq_prod_cyclotomicCosetNat`: $m_a(x) = \prod_{i \in C_a} (x - \beta^i)$.
   * `lcmMinpolyPow`, `definingSet_lcm_minpoly_pow`: the defining set of
     $\mathrm{lcm}_{a \in S} m_a(x)$ is $\bigcup_{a \in S} C_a$.
3. **Primitive narrow-sense BCH codes, Bose distance, and Charpin's conjecture
   (Sections I & II-B)**:
   * `bchGenPoly F β δ`: $g_{(q,m,\delta)}(x) = \mathrm{lcm}(m_1(x), \dots, m_{\delta-1}(x))$.
   * `bchCode F m β δ`: $\mathcal{C}_{(q,m,\delta)} = \langle g_{(q,m,\delta)}(x) \rangle$.
   * `bchGenPoly_eq_coding_bchGenPoly`, `bchCode_eq_coding_bchCode`: bridges to
     `Coding.bchGenPoly` and `Coding.bchCode`.
   * `definingSet_bchGenPoly` (Eq. 5 `\label{pre1}`):
     $T(\mathcal{C}_{(q,m,\delta)}) = \bigcup_{a=1}^{\delta-1} C_a$.
   * `le_hammingNorm_of_mem_bchCode`, `le_hammingMinDist_bchCode`: the BCH bound
     $d(\mathcal{C}_{(q,m,\delta)}) \ge \delta$.
   * `boseDistance F m β δ`, `le_boseDistance`, `boseDistance_le_hammingMinDist`, and
     `boseDistance_eq_self_iff_cosetLeader` (Eq. 6 `\label{db}`):
     $d_B(\mathcal{C}_{(q,m,\delta)}) = \delta \iff \delta = \mathrm{cl}(\delta)$.
   * `CharpinConjecture`: Charpin's conjecture $d(\mathcal{C}_{(q,m,\delta)}) - d_B \le 4$.

## Main declarations

* `Papers.arxiv_2607_28741.definingSet`, `Papers.arxiv_2607_28741.lcmMinpolyPow`
* `Papers.arxiv_2607_28741.bchGenPoly`, `Papers.arxiv_2607_28741.bchCode`
* `Papers.arxiv_2607_28741.boseDistance`, `Papers.arxiv_2607_28741.CharpinConjecture`
* `Papers.arxiv_2607_28741.finrank_cyclicCodeOfGenPoly_eq_card_sdiff_definingSet`,
  `Papers.arxiv_2607_28741.cyclicCodeOfGenPoly_le_iff_definingSet_subset`,
  `Papers.arxiv_2607_28741.map_minpoly_pow_eq_prod_cyclotomicCosetNat`,
  `Papers.arxiv_2607_28741.definingSet_bchGenPoly`,
  `Papers.arxiv_2607_28741.boseDistance_eq_self_iff_cosetLeader`

## Source correspondence

* Sections I, II-A, and II-B (Equations (3) `\label{dim}`, (4) `\label{pre2}`, (5) `\label{pre1}`,
  (6) `\label{db}`, and Charpin's Conjecture) of `arXiv:2607.28741v3`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_28741

open Finset Polynomial

private lemma two_le_pow {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 2 ≤ q ^ m := by
  calc 2 ≤ q ^ 1 := by simp [hq]
    _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm

private lemma neZero_card_pow_sub_one (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    NeZero (Fintype.card F ^ m - 1) :=
  ⟨by have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card; have := two_le_pow hq hm; omega⟩

/-! ### 1. Defining sets of cyclic codes, Eq. (3), and Eq. (4) -/

/-- The defining set $T(\mathcal{C}) = \{0 \le i \le n - 1 : g(\beta^i) = 0\}$ of a cyclic code
$\mathcal{C} = \langle g(x) \rangle$ of length $n$ with respect to $\beta \in E$ (Section II-A). -/
def definingSet (n : ℕ) {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (β : E) (g : F[X]) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun i ↦ Polynomial.aeval (β ^ i) g = 0

@[simp, grind =]
theorem mem_definingSet {n : ℕ} {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {β : E} {g : F[X]} {i : ℕ} :
    i ∈ definingSet n β g ↔ i < n ∧ Polynomial.aeval (β ^ i) g = 0 := by
  classical
  simp [definingSet]

/-- Every element of $T(\langle g \rangle)$ lies in $\{0, \dots, n - 1\}$. -/
theorem definingSet_subset_range (n : ℕ) {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] (β : E) (g : F[X]) :
    definingSet n β g ⊆ Finset.range n := by
  intro i hi
  exact Finset.mem_range.mpr (mem_definingSet.mp hi).1

/-- Monotonicity of defining sets under polynomial divisibility $g_1 \mid g_2$. -/
theorem definingSet_mono {n : ℕ} {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    (β : E) {g₁ g₂ : F[X]} (h : g₁ ∣ g₂) :
    definingSet n β g₁ ⊆ definingSet n β g₂ := by
  intro i hi
  rcases mem_definingSet.mp hi with ⟨hin, hroot⟩
  obtain ⟨q, rfl⟩ := h
  exact mem_definingSet.mpr ⟨hin, by rw [map_mul, hroot, zero_mul]⟩

private lemma card_filter_aeval_eq_zero_le_natDegree {n : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) {p : F[X]} (hp0 : p ≠ 0) :
    #(definingSet n β p) ≤ p.natDegree := by
  classical
  let pE : E[X] := p.map (algebraMap F E)
  have hpE0 : pE ≠ 0 := Polynomial.map_ne_zero hp0
  have hinj : Set.InjOn (fun i : ℕ ↦ β ^ i) (definingSet n β p : Set ℕ) := by
    intro i hi j hj hij
    exact hβ.pow_inj (mem_definingSet.mp hi).1 (mem_definingSet.mp hj).1 hij
  have hsub : (definingSet n β p).image (fun i : ℕ ↦ β ^ i) ⊆ pE.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpE0, Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (mem_definingSet.mp hi).2
  calc
    #(definingSet n β p) = #((definingSet n β p).image (fun i : ℕ ↦ β ^ i)) :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(pE.roots.toFinset) := Finset.card_le_card hsub
    _ ≤ Multiset.card pE.roots := Multiset.toFinset_card_le pE.roots
    _ ≤ pE.natDegree := Polynomial.card_roots' pE
    _ = p.natDegree := Polynomial.natDegree_map (algebraMap F E)

/-- For a primitive $n$-th root of unity $\beta \in E$ (`n ≠ 0`) and any divisor $g \mid X^n - 1$
over a field $F$, $|T(\langle g \rangle)| = \deg(g)$. -/
theorem card_definingSet_eq_natDegree {n : ℕ} [NeZero n] {F E : Type*} [Field F] [Field E]
    [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    #(definingSet n β g) = g.natDegree := by
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg
  obtain ⟨h, hgh⟩ := hg
  have hh_dvd : h ∣ X ^ n - 1 := ⟨g, by rw [mul_comm, ← hgh]⟩
  have hh0 : h ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hh_dvd
  have hle_g : #(definingSet n β g) ≤ g.natDegree :=
    card_filter_aeval_eq_zero_le_natDegree hβ hg0
  have hle_h : #(definingSet n β h) ≤ h.natDegree :=
    card_filter_aeval_eq_zero_le_natDegree hβ hh0
  have hsdiff_sub : Finset.range n \ definingSet n β g ⊆ definingSet n β h := by
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_range, mem_definingSet, not_and] at hi
    rcases hi with ⟨hin, hgnz⟩
    have hgnz' : Polynomial.aeval (β ^ i) g ≠ 0 := hgnz hin
    have hprod : Polynomial.aeval (β ^ i) g * Polynomial.aeval (β ^ i) h = 0 := by
      rw [← map_mul, ← hgh, map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm i n,
        pow_mul, hβ.pow_eq_one, one_pow, sub_self]
    exact mem_definingSet.mpr ⟨hin, (mul_eq_zero.mp hprod).resolve_left hgnz'⟩
  have hcard_sdiff : #(Finset.range n \ definingSet n β g) ≤ h.natDegree :=
    (Finset.card_le_card hsdiff_sub).trans hle_h
  have hsum_card : #(Finset.range n \ definingSet n β g) + #(definingSet n β g) = n := by
    rw [Finset.card_sdiff_add_card_eq_card (definingSet_subset_range n β g), Finset.card_range]
  have hsum_deg : g.natDegree + h.natDegree = n := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, ← C_1,
      Polynomial.natDegree_X_pow_sub_C]
  omega

/-- **Equation (3)**: For a cyclic code $\mathcal{C} = \langle g(x) \rangle$ of
length $n$ generated by $g \mid X^n - 1$ over a field $F$ and a primitive $n$-th root of unity
$\beta \in E$,
$$\dim(\mathcal{C}) = |\{0, 1, \dots, n - 1\} \setminus T(\mathcal{C})|.$$ -/
theorem finrank_cyclicCodeOfGenPoly_eq_card_sdiff_definingSet {n : ℕ} [NeZero n] {F E : Type*}
    [Field F] [Field E] [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]}
    (hg : g ∣ X ^ n - 1) :
    Module.finrank F (TauCeti.cyclicCodeOfGenPoly n g) =
      #(Finset.range n \ definingSet n β g) := by
  rw [TauCeti.finrank_cyclicCodeOfGenPoly hg, ← card_definingSet_eq_natDegree hβ hg]
  have hsum : #(Finset.range n \ definingSet n β g) + #(definingSet n β g) = n := by
    rw [Finset.card_sdiff_add_card_eq_card (definingSet_subset_range n β g), Finset.card_range]
  omega

/-- For a divisor $g_1 \mid X^n - 1$, any $g_2 \in F[X]$, and a primitive $n$-th root of unity
$\beta \in E$, $g_1 \mid g_2 \iff T(\langle g_1 \rangle) \subseteq T(\langle g_2 \rangle)$. -/
theorem dvd_iff_definingSet_subset {n : ℕ} [NeZero n] {F E : Type*} [Field F] [Field E]
    [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) :
    g₁ ∣ g₂ ↔ definingSet n β g₁ ⊆ definingSet n β g₂ := by
  classical
  refine ⟨definingSet_mono β, fun hsub ↦ ?_⟩
  let d := EuclideanDomain.gcd g₁ g₂
  have hd_g₁ : d ∣ g₁ := EuclideanDomain.gcd_dvd_left g₁ g₂
  have hd_g₂ : d ∣ g₂ := EuclideanDomain.gcd_dvd_right g₁ g₂
  have hd_Xn : d ∣ X ^ n - 1 := dvd_trans hd_g₁ hg₁
  have hdef_eq : definingSet n β d = definingSet n β g₁ := by
    refine Subset.antisymm (definingSet_mono β hd_g₁) fun i hi ↦ ?_
    have hi₂ := hsub hi
    rcases mem_definingSet.mp hi with ⟨hin, hr₁⟩
    rcases mem_definingSet.mp hi₂ with ⟨_, hr₂⟩
    refine mem_definingSet.mpr ⟨hin, ?_⟩
    dsimp [d]
    rw [EuclideanDomain.gcd_eq_gcd_ab g₁ g₂, map_add, map_mul, map_mul, hr₁, hr₂,
       zero_mul, zero_mul, add_zero]
  have hdeg_eq : d.natDegree = g₁.natDegree := by
    rw [← card_definingSet_eq_natDegree hβ hd_Xn, ← card_definingSet_eq_natDegree hβ hg₁,
      hdef_eq]
  have hg₁0 : g₁ ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg₁
  obtain ⟨q, hq⟩ := hd_g₁
  have hd0 : d ≠ 0 := fun h0 ↦ hg₁0 (by simpa [h0] using hq)
  have hq0 : q ≠ 0 := fun h0 ↦ hg₁0 (by simpa [h0] using hq)
  have hq_deg : q.natDegree = 0 := by
    have := Polynomial.natDegree_mul hd0 hq0
    rw [← hq, hdeg_eq] at this
    omega
  have hq_unit : IsUnit q := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hc, map_zero])
    exact isUnit_C.mpr (IsUnit.mk0 _ hc0)
  have hg₁_d : g₁ ∣ d := by
    obtain ⟨u, rfl⟩ := hq_unit
    refine ⟨↑u⁻¹, ?_⟩
    rw [hq, mul_assoc, Units.mul_inv, mul_one]
  exact dvd_trans hg₁_d hd_g₂

/-- For divisors $g_1, g_2 \mid X^n - 1$ over a field $F$ (`n ≠ 0`),
$\langle g_1 \rangle \subseteq \langle g_2 \rangle \iff g_2 \mid g_1$. -/
theorem cyclicCodeOfGenPoly_le_iff_dvd {n : ℕ} [NeZero n] {F : Type*} [Field F]
    {g₁ g₂ : F[X]} (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.cyclicCodeOfGenPoly n g₁ ≤ TauCeti.cyclicCodeOfGenPoly n g₂ ↔ g₂ ∣ g₁ := by
  refine ⟨fun hle ↦ ?_, TauCeti.cyclicCodeOfGenPoly_antitone⟩
  have hg₁0 : g₁ ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg₁
  have hg₁_deg_le : g₁.natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hg₁
  rcases eq_or_lt_of_le hg₁_deg_le with hdeg_eq | hdeg_lt
  · obtain ⟨q, hq⟩ := hg₁
    have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := by
      simpa only [C_1] using (Polynomial.monic_X_pow_sub_C (1 : F) (NeZero.ne n)).ne_zero
    have hq0 : q ≠ 0 := fun h0 ↦ hXn0 (by simpa [h0] using hq)
    have hq_deg : q.natDegree = 0 := by
      have := Polynomial.natDegree_mul hg₁0 hq0
      rw [← hq, ← C_1, Polynomial.natDegree_X_pow_sub_C, hdeg_eq] at this
      omega
    have hq_unit : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
      have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hc, map_zero])
      exact isUnit_C.mpr (IsUnit.mk0 _ hc0)
    obtain ⟨u, rfl⟩ := hq_unit
    have hXn_g₁ : X ^ n - 1 ∣ g₁ := ⟨↑u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
    exact dvd_trans hg₂ hXn_g₁
  · have hdeg : g₁.degree < (n : WithBot ℕ) :=
      (Polynomial.degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr hdeg_lt)
    have hmem : TauCeti.polyToCodeword n g₁ ∈ TauCeti.cyclicCodeOfGenPoly n g₁ :=
      TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg dvd_rfl
    have hmem₂ := hle hmem
    rw [TauCeti.mem_cyclicCodeOfGenPoly,
      TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg] at hmem₂
    exact hmem₂

/-- **Equation (4)**: For two cyclic codes $\mathcal{C} = \langle g_1(x) \rangle$
and $\mathcal{C}' = \langle g_2(x) \rangle$ generated by divisors $g_1, g_2 \mid X^n - 1$,
$$\mathcal{C} \subseteq \mathcal{C}' \iff T(\mathcal{C}') \subseteq T(\mathcal{C}).$$ -/
theorem cyclicCodeOfGenPoly_le_iff_definingSet_subset {n : ℕ} [NeZero n] {F E : Type*}
    [Field F] [Field E] [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.cyclicCodeOfGenPoly n g₁ ≤ TauCeti.cyclicCodeOfGenPoly n g₂ ↔
      definingSet n β g₂ ⊆ definingSet n β g₁ :=
  (cyclicCodeOfGenPoly_le_iff_dvd hg₁ hg₂).trans (dvd_iff_definingSet_subset hβ hg₂)

/-- Two cyclic codes $\mathcal{C} = \langle g_1(x) \rangle$ and
$\mathcal{C}' = \langle g_2(x) \rangle$ ($g_1, g_2 \mid X^n - 1$) are equal if and only if they
have the same defining set. -/
theorem cyclicCodeOfGenPoly_eq_iff_definingSet_eq {n : ℕ} [NeZero n] {F E : Type*}
    [Field F] [Field E] [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    TauCeti.cyclicCodeOfGenPoly n g₁ = TauCeti.cyclicCodeOfGenPoly n g₂ ↔
      definingSet n β g₁ = definingSet n β g₂ := by
  rw [le_antisymm_iff, cyclicCodeOfGenPoly_le_iff_definingSet_subset hβ hg₁ hg₂,
    cyclicCodeOfGenPoly_le_iff_definingSet_subset hβ hg₂ hg₁, Subset.antisymm_iff, and_comm]

/-- Bridge between paper-local `definingSet n β g` and `Coding.definingSet` from `PaperLib`. -/
theorem definingSet_eq_image_val_coding_definingSet {n : ℕ} [NeZero n] {F E : Type*}
    [Field F] [Field E] [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]}
    (hg : g ∣ X ^ n - 1) :
    definingSet n β g =
      (Coding.definingSet β (TauCeti.cyclicCodeOfGenPoly n g)).image ZMod.val := by
  ext i
  rw [mem_definingSet, Finset.mem_image]
  constructor
  · rintro ⟨hin, hroot⟩
    refine ⟨(i : ZMod n), ?_, ZMod.val_natCast_of_lt hin⟩
    rw [Coding.mem_definingSet_cyclicCodeOfGenPoly hβ hg, ZMod.val_natCast_of_lt hin]
    exact hroot
  · rintro ⟨j, hj, rfl⟩
    rw [Coding.mem_definingSet_cyclicCodeOfGenPoly hβ hg] at hj
    exact ⟨j.val_lt, hj⟩

/-! ### 2. LCM of minimal polynomials and cyclotomic coset defining sets -/

/-- Every power $\beta^a$ of a primitive $n$-th root of unity (`n ≠ 0`) is integral over $F$. -/
lemma isIntegral_pow_of_isPrimitiveRoot {n : ℕ} [NeZero n] {F E : Type*} [Field F]
    [Field E] [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) (a : ℕ) :
    IsIntegral F (β ^ a) := by
  refine ⟨(X ^ n - 1 : F[X]), Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n), ?_⟩
  rw [← Polynomial.aeval_def, map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm a n,
    pow_mul, hβ.pow_eq_one, one_pow, sub_self]

/-- The minimal polynomial of $\beta^a$ over $F$ divides $X^n - 1$ when $\beta$ is a primitive
$n$-th root of unity. -/
lemma minpoly_pow_dvd_X_pow_sub_one {n : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) (a : ℕ) :
    minpoly F (β ^ a) ∣ (X ^ n - 1 : F[X]) := by
  apply minpoly.dvd F (β ^ a)
  rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm a n, pow_mul, hβ.pow_eq_one,
    one_pow, sub_self]

/-- Over a finite field $F$ ($q = |F|$), for a primitive $(q^m - 1)$-st root of unity $\beta \in E$
and $i, a < q^m - 1$, $\beta^i$ is a root of the minimal polynomial $m_a(x)$ of $\beta^a$ over $F$
if and only if $i \in C_a$. -/
theorem aeval_minpoly_pow_eq_zero_iff_mem_cyclotomicCosetNat {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) {i a : ℕ}
    (hi : i < Fintype.card F ^ m - 1) (ha : a < Fintype.card F ^ m - 1) :
    Polynomial.aeval (β ^ i) (minpoly F (β ^ a)) = 0 ↔
      i ∈ cyclotomicCosetNat (Fintype.card F) m a := by
  classical
  have : NeZero (Fintype.card F ^ m - 1) := neZero_card_pow_sub_one F hm
  set q := Fintype.card F
  set n := q ^ m - 1
  let K := IntermediateField.adjoin F ({β} : Set E)
  have hint : IsIntegral F β := by
    simpa using isIntegral_pow_of_isPrimitiveRoot (F := F) hβ 1
  have : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]; exact hint
  let βK : K := ⟨β, IntermediateField.mem_adjoin_simple_self F β⟩
  have hβK : IsPrimitiveRoot βK n :=
    ⟨by ext; exact hβ.pow_eq_one, fun l hl ↦ hβ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hval_i : ((i : ZMod n).val) = i := ZMod.val_natCast_of_lt hi
  have hval_a : ((a : ZMod n).val) = a := ZMod.val_natCast_of_lt ha
  have hmin_i : minpoly F (β ^ i) = minpoly F (βK ^ (i : ZMod n).val) := by
    rw [hval_i, ← minpoly.algHom_eq K.val K.val.injective (βK ^ i)]
    rfl
  have hmin_a : minpoly F (β ^ a) = minpoly F (βK ^ (a : ZMod n).val) := by
    rw [hval_a, ← minpoly.algHom_eq K.val K.val.injective (βK ^ a)]
    rfl
  have hirr_i : Irreducible (minpoly F (β ^ i)) :=
    minpoly.irreducible (isIntegral_pow_of_isPrimitiveRoot hβ i)
  have hirr_a : Irreducible (minpoly F (β ^ a)) :=
    minpoly.irreducible (isIntegral_pow_of_isPrimitiveRoot hβ a)
  have hmon_i : (minpoly F (β ^ i)).Monic :=
    minpoly.monic (isIntegral_pow_of_isPrimitiveRoot hβ i)
  have hmon_a : (minpoly F (β ^ a)).Monic :=
    minpoly.monic (isIntegral_pow_of_isPrimitiveRoot hβ a)
  rw [← minpoly.dvd_iff]
  have hdvd_iff_eq : minpoly F (β ^ i) ∣ minpoly F (β ^ a) ↔
      minpoly F (β ^ i) = minpoly F (β ^ a) := by
    refine ⟨fun hdvd ↦ ?_, fun heq ↦ heq ▸ dvd_rfl⟩
    have hassoc : Associated (minpoly F (β ^ i)) (minpoly F (β ^ a)) :=
      hirr_i.associated_of_dvd hirr_a hdvd
    exact Polynomial.eq_of_monic_of_associated hmon_i hmon_a hassoc
  rw [hdvd_iff_eq, hmin_i, hmin_a,
    ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset F hβK,
    cyclotomicCosetNat_eq_image_val_zmod Fintype.one_lt_card hm, Finset.mem_image]
  refine ⟨fun hmem ↦ ⟨(i : ZMod n), hmem, hval_i⟩, ?_⟩
  rintro ⟨z, hz, hval⟩
  have hzeq : z = (i : ZMod n) := by
    rw [← ZMod.natCast_zmod_val z, hval]
  rwa [← hzeq]

/-- Minimal polynomial factorization over $q$-cyclotomic cosets (Section II-B, displayed
equation): for $a < q^m - 1$ ($m \ge 1$),
$$m_a(x) = \prod_{i \in C_a} (x - \beta^i) \quad \text{in } E[x].$$ -/
theorem map_minpoly_pow_eq_prod_cyclotomicCosetNat {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) {a : ℕ}
    (ha : a < Fintype.card F ^ m - 1) :
    (minpoly F (β ^ a)).map (algebraMap F E) =
      ∏ i ∈ cyclotomicCosetNat (Fintype.card F) m a, (X - C (β ^ i)) := by
  have : NeZero (Fintype.card F ^ m - 1) := neZero_card_pow_sub_one F hm
  set q := Fintype.card F
  set n := q ^ m - 1
  have hval : ((a : ZMod n).val) = a := ZMod.val_natCast_of_lt ha
  have hmap := ZMod.map_minpoly_pow_val_eq_prod_of_isPrimitiveRoot F hβ (a : ZMod n)
  rw [hval] at hmap
  rw [hmap, cyclotomicCosetNat_eq_image_val_zmod Fintype.one_lt_card hm,
    Finset.prod_image (fun x _ y _ hxy ↦ ZMod.val_injective n hxy)]

private lemma prime_dvd_finset_lcm_iff {R : Type*} [CommRing R]
    [NormalizedGCDMonoid R] {α : Type*} {S : Finset α} {f : α → R} {p : R}
    (hp : Prime p) :
    p ∣ S.lcm f ↔ ∃ a ∈ S, p ∣ f a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [hp.not_dvd_one]
  | insert a s _ ih =>
    rw [Finset.lcm_insert, hp.dvd_lcm, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Least common multiple $\mathrm{lcm}_{a \in S} m_a(x)$ of the minimal polynomials of
$\{\beta^a : a \in S\}$ over $F$. -/
noncomputable def lcmMinpolyPow (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (β : E) (S : Finset ℕ) : F[X] := by
  classical
  exact S.lcm fun a ↦ minpoly F (β ^ a)

/-- For any subset $S \subseteq \mathbb{N}$, the LCM $\mathrm{lcm}_{a \in S} m_a(x)$ divides
$X^n - 1$ whenever $\beta$ is a primitive $n$-th root of unity. -/
theorem lcm_minpoly_pow_dvd_X_pow_sub_one {n : ℕ} {F E : Type*} [Field F] [Field E]
    [Algebra F E] {β : E} (hβ : IsPrimitiveRoot β n) (S : Finset ℕ) :
    lcmMinpolyPow F β S ∣ (X ^ n - 1 : F[X]) := by
  classical
  dsimp [lcmMinpolyPow]
  exact Finset.lcm_dvd fun a _ ↦ minpoly_pow_dvd_X_pow_sub_one hβ a

/-- Each $m_a(x)$ ($a \in S$) divides `lcmMinpolyPow F β S`. -/
theorem minpoly_pow_dvd_lcmMinpolyPow {F E : Type*} [Field F] [Field E] [Algebra F E]
    (β : E) {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) :
    minpoly F (β ^ a) ∣ lcmMinpolyPow F β S := by
  classical
  dsimp [lcmMinpolyPow]
  exact Finset.dvd_lcm ha

/-- Monotonicity of `lcmMinpolyPow` with respect to subset inclusion. -/
theorem lcmMinpolyPow_dvd_of_subset {F E : Type*} [Field F] [Field E] [Algebra F E]
    (β : E) {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    lcmMinpolyPow F β S₁ ∣ lcmMinpolyPow F β S₂ := by
  classical
  dsimp [lcmMinpolyPow]
  exact Finset.lcm_mono h

/-- For any subset $S \subseteq \{0, \dots, n - 1\}$ ($n = q^m - 1$), the defining set of
$\mathrm{lcm}_{a \in S} m_a(x)$ with respect to $\beta$ is $\bigcup_{a \in S} C_a$. -/
theorem definingSet_lcm_minpoly_pow {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hm : 1 ≤ m) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    {S : Finset ℕ} (hS : ∀ a ∈ S, a < Fintype.card F ^ m - 1) :
    definingSet (Fintype.card F ^ m - 1) β (lcmMinpolyPow F β S) =
      S.biUnion (cyclotomicCosetNat (Fintype.card F) m) := by
  classical
  have : NeZero (Fintype.card F ^ m - 1) := neZero_card_pow_sub_one F hm
  ext i
  rw [mem_definingSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨hin, hroot⟩
    rw [← minpoly.dvd_iff] at hroot
    have hp : Prime (minpoly F (β ^ i)) :=
      (minpoly.irreducible (isIntegral_pow_of_isPrimitiveRoot hβ i)).prime
    dsimp [lcmMinpolyPow] at hroot
    obtain ⟨a, haS, hdvd⟩ := (prime_dvd_finset_lcm_iff hp).mp hroot
    rw [minpoly.dvd_iff,
      aeval_minpoly_pow_eq_zero_iff_mem_cyclotomicCosetNat hm hβ hin (hS a haS)] at hdvd
    exact ⟨a, haS, hdvd⟩
  · rintro ⟨a, haS, hiC⟩
    have hin : i < Fintype.card F ^ m - 1 := lt_of_mem_cyclotomicCosetNat Fintype.one_lt_card hm hiC
    refine ⟨hin, ?_⟩
    rw [← minpoly.dvd_iff]
    have hroot : Polynomial.aeval (β ^ i) (minpoly F (β ^ a)) = 0 :=
      (aeval_minpoly_pow_eq_zero_iff_mem_cyclotomicCosetNat hm hβ hin (hS a haS)).mpr hiC
    exact dvd_trans (minpoly.dvd F (β ^ i) hroot) (minpoly_pow_dvd_lcmMinpolyPow β haS)

/-! ### 3. Primitive narrow-sense BCH codes, Bose distance, and Charpin's conjecture -/

/-- The generator polynomial
$$g_{(q,m,\delta)}(x) = \mathrm{lcm}(m_1(x), m_2(x), \dots, m_{\delta-1}(x))$$
of the primitive narrow-sense BCH code $\mathcal{C}_{(q,m,\delta)}$ (Section I). -/
noncomputable def bchGenPoly (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (β : E) (δ : ℕ) : F[X] :=
  lcmMinpolyPow F β (Finset.Ico 1 δ)

/-- Definitional expansion of `bchGenPoly`. -/
theorem bchGenPoly_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (β : E) (δ : ℕ) :
    bchGenPoly F β δ = lcmMinpolyPow F β (Finset.Ico 1 δ) := by rfl

/-- The $q$-ary primitive narrow-sense BCH code $\mathcal{C}_{(q,m,\delta)}$ of length
$n = q^m - 1$ and designed distance $\delta$ with respect to $\beta \in E$ (Section I). -/
noncomputable def bchCode (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (m : ℕ) (β : E) (δ : ℕ) : TauCeti.LinearCode F (Fin (Fintype.card F ^ m - 1)) :=
  TauCeti.cyclicCodeOfGenPoly (Fintype.card F ^ m - 1) (bchGenPoly F β δ)

/-- Definitional expansion of `bchCode`. -/
theorem bchCode_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (m : ℕ) (β : E) (δ : ℕ) :
    bchCode F m β δ =
      TauCeti.cyclicCodeOfGenPoly (Fintype.card F ^ m - 1) (bchGenPoly F β δ) := by
  rfl

/-- The generator polynomial $g_{(q,m,\delta)}(x)$ divides $X^n - 1$. -/
theorem bchGenPoly_dvd_X_pow_sub_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {β : E} (hβ : IsPrimitiveRoot β n) (δ : ℕ) :
    bchGenPoly F β δ ∣ (X ^ n - 1 : F[X]) :=
  lcm_minpoly_pow_dvd_X_pow_sub_one hβ (Finset.Ico 1 δ)

/-- Each minimal polynomial $m_a(x)$ ($1 \le a < \delta$) divides $g_{(q,m,\delta)}(x)$. -/
theorem minpoly_pow_dvd_bchGenPoly {F E : Type*} [Field F] [Field E] [Algebra F E]
    (β : E) {a δ : ℕ} (ha : a ∈ Finset.Ico 1 δ) :
    minpoly F (β ^ a) ∣ bchGenPoly F β δ :=
  minpoly_pow_dvd_lcmMinpolyPow β ha

/-- Consecutive roots property: $g_{(q,m,\delta)}(\beta^a) = 0$ for all $1 \le a < \delta$. -/
theorem aeval_bchGenPoly_eq_zero_of_mem_Ico {F E : Type*} [Field F] [Field E] [Algebra F E]
    (β : E) {a δ : ℕ} (ha : a ∈ Finset.Ico 1 δ) :
    Polynomial.aeval (β ^ a) (bchGenPoly F β δ) = 0 := by
  obtain ⟨q, hq⟩ := minpoly_pow_dvd_bchGenPoly (F := F) β ha
  rw [hq, map_mul, minpoly.aeval, zero_mul]

/-- Divisibility monotonicity $g_{(q,m,\delta_1)} \mid g_{(q,m,\delta_2)}$ for
$\delta_1 \le \delta_2$. -/
theorem bchGenPoly_dvd_of_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    (β : E) {δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    bchGenPoly F β δ₁ ∣ bchGenPoly F β δ₂ :=
  lcmMinpolyPow_dvd_of_subset β (Finset.Ico_subset_Ico_right h)

/-- Antitone inclusion $\mathcal{C}_{(q,m,\delta_2)} \subseteq \mathcal{C}_{(q,m,\delta_1)}$ for
$\delta_1 \le \delta_2$. -/
theorem bchCode_antitone {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (m : ℕ) (β : E) {δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    bchCode F m β δ₂ ≤ bchCode F m β δ₁ :=
  TauCeti.cyclicCodeOfGenPoly_antitone (bchGenPoly_dvd_of_le β h)

/-- **Equation (5)**: The defining set of $\mathcal{C}_{(q,m,\delta)}$ with
respect to $\beta$ is
$$T(\mathcal{C}_{(q,m,\delta)}) = \bigcup_{a=1}^{\delta-1} C_a.$$ -/
theorem definingSet_bchGenPoly {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hm : 1 ≤ m) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    {δ : ℕ} (hδ : δ ≤ Fintype.card F ^ m - 1) :
    definingSet (Fintype.card F ^ m - 1) β (bchGenPoly F β δ) =
      (Finset.Ico 1 δ).biUnion (cyclotomicCosetNat (Fintype.card F) m) :=
  definingSet_lcm_minpoly_pow hm hβ fun _ ha ↦ lt_of_lt_of_le (Finset.mem_Ico.mp ha).2 hδ

/-- Bridge between paper-local `bchCode` and `Coding.bchCode` from `PaperLib`. -/
theorem bchCode_eq_coding_bchCode {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} [NeZero (Fintype.card F ^ m - 1)] (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    {δ : ℕ} (hδ : δ ≤ Fintype.card F ^ m - 1) :
    bchCode F m β δ = Coding.bchCode F (Fintype.card F ^ m - 1) β δ 1 := by
  rw [bchCode_def, Coding.bchCode_def, cyclicCodeOfGenPoly_eq_iff_definingSet_eq hβ
    (bchGenPoly_dvd_X_pow_sub_one hβ δ) (Coding.bchGenPoly_dvd_X_pow_sub_one F hβ δ 1),
    definingSet_bchGenPoly hm hβ hδ,
    definingSet_eq_image_val_coding_definingSet hβ (Coding.bchGenPoly_dvd_X_pow_sub_one F hβ δ 1),
    ← Coding.bchCode_def, Coding.definingSet_bchCode F hβ δ 1]
  ext x
  rw [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, hxa⟩
    rw [Finset.mem_Ico] at ha
    rw [cyclotomicCosetNat_eq_image_val_zmod Fintype.one_lt_card hm, Finset.mem_image] at hxa
    rcases hxa with ⟨y, hy, rfl⟩
    refine ⟨y, Coding.mem_bchDefiningSet.mpr ⟨a - 1, by omega, ?_⟩, rfl⟩
    have hcast : ((1 + (a - 1 : ℕ) : ℤ) : ZMod (Fintype.card F ^ m - 1)) =
        (a : ZMod (Fintype.card F ^ m - 1)) := by
      have ha_eq : (1 : ℤ) + (a - 1 : ℕ) = a := by omega
      rw [ha_eq, Int.cast_natCast]
    rwa [hcast]
  · rintro ⟨y, hy, rfl⟩
    rw [Coding.mem_bchDefiningSet] at hy
    rcases hy with ⟨k, hk, hyk⟩
    refine ⟨1 + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [cyclotomicCosetNat_eq_image_val_zmod Fintype.one_lt_card hm, Finset.mem_image]
    have hcast : ((1 + k : ℤ) : ZMod (Fintype.card F ^ m - 1)) =
        ((1 + k : ℕ) : ZMod (Fintype.card F ^ m - 1)) := by
      push_cast; rfl
    exact ⟨y, hcast ▸ hyk, rfl⟩

/-- Bridge between paper-local `bchGenPoly` and `Coding.bchGenPoly` from `PaperLib`. -/
theorem bchGenPoly_eq_coding_bchGenPoly {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m : ℕ} [NeZero (Fintype.card F ^ m - 1)] (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    {δ : ℕ} (hδ : δ ≤ Fintype.card F ^ m - 1) :
    bchGenPoly F β δ = Coding.bchGenPoly F (Fintype.card F ^ m - 1) β δ 1 := by
  classical
  have hcode : TauCeti.cyclicCodeOfGenPoly (Fintype.card F ^ m - 1) (bchGenPoly F β δ) =
      TauCeti.cyclicCodeOfGenPoly (Fintype.card F ^ m - 1)
        (Coding.bchGenPoly F (Fintype.card F ^ m - 1) β δ 1) := by
    simpa only [bchCode_def, Coding.bchCode_def] using bchCode_eq_coding_bchCode hm hβ hδ
  have hg₁ : bchGenPoly F β δ ∣ X ^ (Fintype.card F ^ m - 1) - 1 :=
    bchGenPoly_dvd_X_pow_sub_one hβ δ
  have hg₂ : Coding.bchGenPoly F (Fintype.card F ^ m - 1) β δ 1 ∣
      X ^ (Fintype.card F ^ m - 1) - 1 :=
    Coding.bchGenPoly_dvd_X_pow_sub_one F hβ δ 1
  have hdvd1 : bchGenPoly F β δ ∣ Coding.bchGenPoly F (Fintype.card F ^ m - 1) β δ 1 :=
    (cyclicCodeOfGenPoly_le_iff_dvd hg₂ hg₁).mp hcode.ge
  have hdvd2 : Coding.bchGenPoly F (Fintype.card F ^ m - 1) β δ 1 ∣ bchGenPoly F β δ :=
    (cyclicCodeOfGenPoly_le_iff_dvd hg₁ hg₂).mp hcode.le
  have hmon1 : (bchGenPoly F β δ).Monic := by
    rw [bchGenPoly_def, lcmMinpolyPow]
    have hne : ((Finset.Ico 1 δ).lcm fun a ↦ minpoly F (β ^ a)) ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr fun a _ ↦
        minpoly.ne_zero (isIntegral_pow_of_isPrimitiveRoot hβ a)
    simpa only [Finset.normalize_lcm] using Polynomial.monic_normalize hne
  exact eq_of_monic_of_associated hmon1 (Coding.bchGenPoly_monic F hβ δ 1)
    (associated_of_dvd_dvd hdvd1 hdvd2)

/-- For narrow-sense BCH codes with $\delta \le q^m - 1$,
$0 \notin T(\mathcal{C}_{(q,m,\delta)})$. -/
theorem zero_notMem_definingSet_bchGenPoly {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) {δ : ℕ}
    (hδ : δ ≤ Fintype.card F ^ m - 1) :
    0 ∉ definingSet (Fintype.card F ^ m - 1) β (bchGenPoly F β δ) := by
  rw [definingSet_bchGenPoly hm hβ hδ, Finset.mem_biUnion]
  rintro ⟨a, haIco, h0a⟩
  have h1a : 1 ≤ a := (Finset.mem_Ico.mp haIco).1
  have han : a < Fintype.card F ^ m - 1 := lt_of_lt_of_le (Finset.mem_Ico.mp haIco).2 hδ
  have hpos := pos_cosetLeader_of_pos Fintype.one_lt_card hm h1a han
  have hle := cosetLeader_le_of_mem h0a
  omega

/-- Every narrow-sense BCH code $\mathcal{C}_{(q,m,\delta)}$ with $\delta \le q^m - 1$ is
nontrivial (`≠ ⊥`, since the all-ones codeword index $0 \notin T(\mathcal{C})$). -/
theorem bchCode_ne_bot {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (hm : 1 ≤ m) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1))
    {δ : ℕ} (hδ : δ ≤ Fintype.card F ^ m - 1) :
    bchCode F m β δ ≠ ⊥ := by
  have : NeZero (Fintype.card F ^ m - 1) := neZero_card_pow_sub_one F hm
  set n := Fintype.card F ^ m - 1
  intro hbot
  have hfin : Module.finrank F (bchCode F m β δ) = 0 := by
    rw [hbot, finrank_bot]
  rw [bchCode, finrank_cyclicCodeOfGenPoly_eq_card_sdiff_definingSet hβ
    (bchGenPoly_dvd_X_pow_sub_one hβ δ)] at hfin
  have h0_mem : 0 ∈ Finset.range n \ definingSet n β (bchGenPoly F β δ) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (NeZero.pos n),
      zero_notMem_definingSet_bchGenPoly hm hβ hδ⟩
  have hpos : 0 < #(Finset.range n \ definingSet n β (bchGenPoly F β δ)) :=
    Finset.card_pos.mpr ⟨0, h0_mem⟩
  omega

/-- **BCH Codeword Weight Bound** for $\mathcal{C}_{(q,m,\delta)}$: every nonzero codeword
$c \in \mathcal{C}_{(q,m,\delta)}$ has Hamming weight $\mathrm{wt}(c) \ge \delta$. -/
theorem le_hammingNorm_of_mem_bchCode {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) {δ : ℕ} (hδ : 1 ≤ δ)
    {c : Fin (Fintype.card F ^ m - 1) → F} (hc : c ∈ bchCode F m β δ) (hc0 : c ≠ 0) :
    δ ≤ hammingNorm c := by
  have : NeZero (Fintype.card F ^ m - 1) := neZero_card_pow_sub_one F hm
  refine TauCeti.le_hammingNorm_of_consecutive_roots_of_mem_cyclicCodeOfGenPoly hβ 1 hδ
    (fun j hj ↦ ?_) hc hc0
  have hpow_eq : β ^ ((1 : ℤ) + (j : ℤ)) = β ^ (1 + j) := by
    rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast]
  rw [hpow_eq]
  exact aeval_bchGenPoly_eq_zero_of_mem_Ico β (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- **BCH Minimum Distance Bound** (Section I): for $1 \le \delta \le q^m - 1$,
$d(\mathcal{C}_{(q,m,\delta)}) \ge \delta$. -/
theorem le_hammingMinDist_bchCode {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) {δ : ℕ} (hδ₁ : 1 ≤ δ)
    (hδ₂ : δ ≤ Fintype.card F ^ m - 1) :
    δ ≤ (bchCode F m β δ : Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist := by
  have : NeZero (Fintype.card F ^ m - 1) := neZero_card_pow_sub_one F hm
  refine TauCeti.bch_le_hammingMinDist_cyclicCodeOfGenPoly (bchCode_ne_bot hm hβ hδ₂) hβ 1 hδ₁
    fun j hj ↦ ?_
  have hpow_eq : β ^ ((1 : ℤ) + (j : ℤ)) = β ^ (1 + j) := by
    rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast]
  rw [hpow_eq]
  exact aeval_bchGenPoly_eq_zero_of_mem_Ico β (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- The Bose distance $d_B(\mathcal{C}_{(q,m,\delta)})$ of $\mathcal{C}_{(q,m,\delta)}$: the largest
designed distance $\delta' \le n = q^m - 1$ such that
$\mathcal{C}_{(q,m,\delta')} = \mathcal{C}_{(q,m,\delta)}$ (Section I). -/
noncomputable def boseDistance (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (m : ℕ) (β : E) (δ : ℕ) : ℕ :=
  sSup {δ' : ℕ | δ' ≤ Fintype.card F ^ m - 1 ∧ bchCode F m β δ' = bchCode F m β δ}

/-- Definitional expansion of `boseDistance`. -/
theorem boseDistance_def (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (m : ℕ) (β : E) (δ : ℕ) :
    boseDistance F m β δ =
      sSup {δ' : ℕ | δ' ≤ Fintype.card F ^ m - 1 ∧ bchCode F m β δ' = bchCode F m β δ} := by
  rfl

private lemma bddAbove_boseDistance_set (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] (m : ℕ) (β : E) (δ : ℕ) :
    BddAbove {δ' : ℕ | δ' ≤ Fintype.card F ^ m - 1 ∧ bchCode F m β δ' = bchCode F m β δ} :=
  ⟨Fintype.card F ^ m - 1, fun _ h ↦ h.1⟩

private lemma nonempty_boseDistance_set {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m : ℕ} (β : E) {δ : ℕ} (hδ : δ ≤ Fintype.card F ^ m - 1) :
    {δ' : ℕ | δ' ≤ Fintype.card F ^ m - 1 ∧ bchCode F m β δ' = bchCode F m β δ}.Nonempty :=
  ⟨δ, hδ, rfl⟩

/-- The Bose distance never exceeds the code length $q^m - 1$. -/
theorem boseDistance_le_length {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (β : E) {δ : ℕ} (hδ : δ ≤ Fintype.card F ^ m - 1) :
    boseDistance F m β δ ≤ Fintype.card F ^ m - 1 :=
  (Nat.sSup_mem (nonempty_boseDistance_set β hδ) (bddAbove_boseDistance_set F m β δ)).1

/-- Designing $\mathcal{C}$ at its Bose distance $d_B(\mathcal{C}_{(q,m,\delta)})$ yields the same
code $\mathcal{C}_{(q,m,\delta)}$. -/
theorem bchCode_boseDistance_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (β : E) {δ : ℕ} (hδ : δ ≤ Fintype.card F ^ m - 1) :
    bchCode F m β (boseDistance F m β δ) = bchCode F m β δ :=
  (Nat.sSup_mem (nonempty_boseDistance_set β hδ) (bddAbove_boseDistance_set F m β δ)).2

/-- For $\delta \le q^m - 1$, $\delta \le d_B(\mathcal{C}_{(q,m,\delta)})$. -/
theorem le_boseDistance {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (β : E) {δ : ℕ} (hδ : δ ≤ Fintype.card F ^ m - 1) :
    δ ≤ boseDistance F m β δ :=
  le_csSup (bddAbove_boseDistance_set F m β δ) ⟨hδ, rfl⟩

/-- Any designed distance $\delta' \le q^m - 1$ defining the same BCH code satisfies
$\delta' \le d_B(\mathcal{C}_{(q,m,\delta)})$. -/
theorem le_boseDistance_of_bchCode_eq {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m : ℕ} (β : E) {δ δ' : ℕ} (hδ' : δ' ≤ Fintype.card F ^ m - 1)
    (heq : bchCode F m β δ' = bchCode F m β δ) :
    δ' ≤ boseDistance F m β δ :=
  le_csSup (bddAbove_boseDistance_set F m β δ) ⟨hδ', heq⟩

/-- Section I inequality chain:
$d(\mathcal{C}_{(q,m,\delta)}) \ge d_B(\mathcal{C}_{(q,m,\delta)}) \ge \delta$. -/
theorem boseDistance_le_hammingMinDist {F E : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field E] [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) {δ : ℕ} (hδ₁ : 1 ≤ δ)
    (hδ₂ : δ ≤ Fintype.card F ^ m - 1) :
    boseDistance F m β δ ≤
      (bchCode F m β δ : Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist := by
  rw [← bchCode_boseDistance_eq β hδ₂]
  exact le_hammingMinDist_bchCode hm hβ (hδ₁.trans (le_boseDistance β hδ₂))
    (boseDistance_le_length β hδ₂)

/-- **Equation (6)**: For $2 \le \delta \le n - 1$ ($n = q^m - 1$),
$$d_B(\mathcal{C}_{(q,m,\delta)}) = \delta \iff \delta = \mathrm{cl}(\delta).$$ -/
theorem boseDistance_eq_self_iff_cosetLeader {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m : ℕ} (hm : 1 ≤ m) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) {δ : ℕ} (hδ₁ : 2 ≤ δ)
    (hδ₂ : δ < Fintype.card F ^ m - 1) :
    boseDistance F m β δ = δ ↔ cosetLeader (Fintype.card F) m δ = δ := by
  have : NeZero (Fintype.card F ^ m - 1) := neZero_card_pow_sub_one F hm
  set q := Fintype.card F
  set n := q ^ m - 1
  have hq : 2 ≤ q := Fintype.one_lt_card
  constructor
  · intro hdb
    have hcl_le : cosetLeader q m δ ≤ δ := cosetLeader_le_self hm hδ₂
    rcases eq_or_lt_of_le hcl_le with heq | hlt
    · exact heq
    · exfalso
      set a := cosetLeader q m δ
      have ha_pos : 0 < a := pos_cosetLeader_of_pos hq hm (by omega) hδ₂
      have ha_mem_Ico : a ∈ Finset.Ico 1 δ := Finset.mem_Ico.mpr ⟨ha_pos, hlt⟩
      have ha_mem_C : a ∈ cyclotomicCosetNat q m δ := cosetLeader_mem hm
      have hC_eq : cyclotomicCosetNat q m a = cyclotomicCosetNat q m δ :=
        cyclotomicCosetNat_eq_of_mem hq hm ha_mem_C
      have hT_eq : definingSet n β (bchGenPoly F β (δ + 1)) =
          definingSet n β (bchGenPoly F β δ) := by
        rw [definingSet_bchGenPoly hm hβ (Nat.succ_le_of_lt hδ₂),
          definingSet_bchGenPoly hm hβ (le_of_lt hδ₂)]
        refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · rcases Finset.mem_biUnion.mp hx with ⟨b, hbIco, hxb⟩
          rw [Finset.mem_Ico] at hbIco
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hbIco.2) with rfl | hblt
          · rw [← hC_eq] at hxb
            exact Finset.mem_biUnion.mpr ⟨a, ha_mem_Ico, hxb⟩
          · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_Ico.mpr ⟨hbIco.1, hblt⟩, hxb⟩
        · rcases Finset.mem_biUnion.mp hx with ⟨b, hbIco, hxb⟩
          exact Finset.mem_biUnion.mpr
            ⟨b, Finset.Ico_subset_Ico_right (Nat.le_succ δ) hbIco, hxb⟩
      have hcode_eq : bchCode F m β (δ + 1) = bchCode F m β δ :=
        (cyclicCodeOfGenPoly_eq_iff_definingSet_eq hβ
          (bchGenPoly_dvd_X_pow_sub_one hβ (δ + 1))
          (bchGenPoly_dvd_X_pow_sub_one hβ δ)).mpr hT_eq
      have hle := le_boseDistance_of_bchCode_eq β (Nat.succ_le_of_lt hδ₂) hcode_eq
      omega
  · intro hcl
    refine le_antisymm ?_ (le_boseDistance β (le_of_lt hδ₂))
    refine csSup_le (nonempty_boseDistance_set β (le_of_lt hδ₂)) ?_
    rintro δ' ⟨hδ'n, hcode_eq⟩
    by_contra hgt
    have hlt : δ < δ' := Nat.lt_of_not_ge hgt
    have hT_eq : definingSet n β (bchGenPoly F β δ') =
        definingSet n β (bchGenPoly F β δ) :=
      (cyclicCodeOfGenPoly_eq_iff_definingSet_eq hβ
        (bchGenPoly_dvd_X_pow_sub_one hβ δ')
        (bchGenPoly_dvd_X_pow_sub_one hβ δ)).mp hcode_eq
    rw [definingSet_bchGenPoly hm hβ hδ'n, definingSet_bchGenPoly hm hβ (le_of_lt hδ₂)] at hT_eq
    have hδ_in_lhs : δ ∈ (Finset.Ico 1 δ').biUnion (cyclotomicCosetNat q m) :=
      Finset.mem_biUnion.mpr
        ⟨δ, Finset.mem_Ico.mpr ⟨by omega, hlt⟩, self_mem_cyclotomicCosetNat hm hδ₂⟩
    rw [hT_eq, Finset.mem_biUnion] at hδ_in_lhs
    rcases hδ_in_lhs with ⟨a, haIco, hδa⟩
    have hcl_eq : cosetLeader q m δ = cosetLeader q m a :=
      cosetLeader_eq_of_mem hq hm hδa
    have ha_lt : a < δ := (Finset.mem_Ico.mp haIco).2
    have hcl_a_le : cosetLeader q m a ≤ a := cosetLeader_le_self hm (by omega)
    omega

/-- Bridge between `ZMod.cosetLeader` from `PaperLib` and `cosetLeader q m a`. -/
theorem val_zmod_cosetLeader_eq_cosetLeader {q m : ℕ} [NeZero (q ^ m - 1)]
    (hq : 2 ≤ q) (hm : 1 ≤ m) (a : ℕ) :
    (ZMod.cosetLeader (q ^ m - 1) q (a : ZMod (q ^ m - 1))).val = cosetLeader q m a := by
  rw [ZMod.cosetLeader_def]
  set S := (ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1))).image ZMod.val
  have hne : S.Nonempty :=
    Finset.Nonempty.image (ZMod.cyclotomicCoset_nonempty _ _ _) ZMod.val
  have hS_eq : S = cyclotomicCosetNat q m a :=
    (cyclotomicCosetNat_eq_image_val_zmod hq hm).symm
  have hmin_eq : S.min' hne = cosetLeader q m a :=
    le_antisymm
      (Finset.min'_le S _ (hS_eq ▸ cosetLeader_mem hm))
      (cosetLeader_le_of_mem (hS_eq ▸ Finset.min'_mem S hne))
  rw [ZMod.val_natCast_of_lt (hmin_eq ▸ cosetLeader_lt hq hm), hmin_eq]

/-- Displayed observation in Section II-B: for $2 \le \delta \le n - 1$ ($n = q^m - 1$),
$\bigcup_{a=1}^{\delta-1} C_a \neq \bigcup_{a=1}^{\delta} C_a$ if and only if $\delta$ is a
coset leader. -/
theorem biUnion_cyclotomicCosetNat_ne_iff_cosetLeader {q m δ : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hδ₁ : 2 ≤ δ) (hδ₂ : δ < q ^ m - 1) :
    (Finset.Ico 1 δ).biUnion (cyclotomicCosetNat q m) ≠
        (Finset.Ico 1 (δ + 1)).biUnion (cyclotomicCosetNat q m) ↔
      cosetLeader q m δ = δ := by
  constructor
  · intro hne
    have hcl_le : cosetLeader q m δ ≤ δ := cosetLeader_le_self hm hδ₂
    rcases eq_or_lt_of_le hcl_le with heq | hlt
    · exact heq
    · exfalso
      apply hne
      set a := cosetLeader q m δ
      have ha_pos : 0 < a := pos_cosetLeader_of_pos hq hm (by omega) hδ₂
      have ha_mem_Ico : a ∈ Finset.Ico 1 δ := Finset.mem_Ico.mpr ⟨ha_pos, hlt⟩
      have hC_eq : cyclotomicCosetNat q m a = cyclotomicCosetNat q m δ :=
        cyclotomicCosetNat_eq_of_mem hq hm (cosetLeader_mem hm)
      refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rcases Finset.mem_biUnion.mp hx with ⟨b, hbIco, hxb⟩
        exact Finset.mem_biUnion.mpr ⟨b, Finset.Ico_subset_Ico_right (Nat.le_succ δ) hbIco, hxb⟩
      · rcases Finset.mem_biUnion.mp hx with ⟨b, hbIco, hxb⟩
        rw [Finset.mem_Ico] at hbIco
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hbIco.2) with rfl | hblt
        · rw [← hC_eq] at hxb
          exact Finset.mem_biUnion.mpr ⟨a, ha_mem_Ico, hxb⟩
        · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_Ico.mpr ⟨hbIco.1, hblt⟩, hxb⟩
  · intro hcl heq
    have hδ_in : δ ∈ (Finset.Ico 1 (δ + 1)).biUnion (cyclotomicCosetNat q m) :=
      Finset.mem_biUnion.mpr
        ⟨δ, Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self δ⟩, self_mem_cyclotomicCosetNat hm hδ₂⟩
    rw [← heq, Finset.mem_biUnion] at hδ_in
    rcases hδ_in with ⟨a, haIco, hδa⟩
    have hcl_eq : cosetLeader q m δ = cosetLeader q m a := cosetLeader_eq_of_mem hq hm hδa
    have ha_lt : a < δ := (Finset.mem_Ico.mp haIco).2
    have hcl_a_le : cosetLeader q m a ≤ a := cosetLeader_le_self hm (by omega)
    omega

/-- **Charpin's Conjecture** (Section I, Conjecture): for a finite field $F$ ($q = |F|$), every
integer $m \ge 2$, every finite field extension $E / F$ of order $q^m$, every primitive element
$\beta \in E$ of order $q^m - 1$, and every designed distance $2 \le \delta \le q^m - 1$,
$$d(\mathcal{C}_{(q,m,\delta)}) - d_B(\mathcal{C}_{(q,m,\delta)}) \le 4.$$ -/
def CharpinConjecture.{u} (F : Type u) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (E : Type u) [Field E] [Fintype E] [Algebra F E] (β : E),
    Fintype.card E = Fintype.card F ^ m →
    IsPrimitiveRoot β (Fintype.card F ^ m - 1) → ∀ (δ : ℕ),
    2 ≤ δ → δ ≤ Fintype.card F ^ m - 1 →
    (bchCode F m β δ : Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist -
      boseDistance F m β δ ≤ 4

/-- Unfolding equivalence for `CharpinConjecture`. -/
@[simp]
theorem charpinConjecture_iff.{u} (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    CharpinConjecture F ↔
      ∀ (m : ℕ), 2 ≤ m → ∀ (E : Type u) [Field E] [Fintype E] [Algebra F E] (β : E),
        Fintype.card E = Fintype.card F ^ m →
        IsPrimitiveRoot β (Fintype.card F ^ m - 1) → ∀ (δ : ℕ),
        2 ≤ δ → δ ≤ Fintype.card F ^ m - 1 →
        (bchCode F m β δ : Set (Fin (Fintype.card F ^ m - 1) → F)).hammingMinDist -
          boseDistance F m β δ ≤ 4 := by
  rfl

end Papers.arxiv_2607_28741
