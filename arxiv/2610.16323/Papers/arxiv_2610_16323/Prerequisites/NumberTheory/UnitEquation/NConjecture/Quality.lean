module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
   Companion mechanization note: incorporates definitions presented in arXiv:2610.16323 from Jeremy Tan's Redhill Lean 4 library (https://github.com/Parcly-Taxel/Redhill; Copyright (c) 2026 Jeremy Tan, MIT / Apache-2.0).
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Tuple Quality and Set Quality

This module develops the arithmetic quality invariants underlying higher-arity generalizations of
the Masser–Oesterlé $abc$-conjecture over $\mathbb{Z}^n$:

1. **Integer radical bounds**: power invariance, absolute-value upper bound, submultiplicativity
   on products and finite products, and multiplicativity on coprime integers for
   `UniqueFactorizationMonoid.radical` on $\mathbb{Z}$ (`Int.radical_pow_eq`,
   `Int.radical_le_natAbs`, `Int.radical_mul_le`, `Int.radical_prod_le`,
   `Int.radical_mul_of_isCoprime`).
2. **Maximum absolute value and tuple quality**: the supremum $M(a) = \max_i |a_i|$ of coordinate
   magnitudes (`DiophantineQuality.maxAbs`) and the extended-real logarithmic ratio
   $q(a) = \log M(a) / \log \mathrm{rad}(\prod_i a_i) \in [0, \infty]$
   (`DiophantineQuality.tupleQuality`), together with its vanishing locus $|\prod_i a_i| \le 1$,
   finiteness, positivity characterization, and invariance under coordinate permutations and sign
   changes.
3. **Set quality and cofinite limit superior**: the set quality
   $\mathrm{quality}(A) = \inf \{q \in [0, \infty] : \{a \in A : q(a) > q\} \text{ is finite}\}$
   (`DiophantineQuality.quality`), restriction invariance to tuples with $|\prod_i a_i| > 1$,
   monotonicity, finite-union max law, vanishing on finite sets, and equality with the limit
   superior along the cofinite filter (`DiophantineQuality.quality_eq_limsup_cofinite`) and along
   bijective enumerations (`DiophantineQuality.quality_eq_limsup_atTop_of_equiv`).
4. **Asymptotic polynomial-degree sequence criterion**: lower-bounding $\mathrm{quality}(A) \ge c/d$
   from a sequence of tuples in $A$ whose maximum absolute value grows at least like $x_k^c$ while
   the product radical grows at most like $C x_k^d$ as $x_k \to +\infty$
   (`DiophantineQuality.div_le_quality_of_seq_bound`).

## Main declarations

- `Int.radical_pow_eq`, `Int.radical_le_natAbs`, `Int.radical_mul_le`, `Int.radical_prod_le`,
  `Int.radical_mul_of_isCoprime`: power invariance, magnitude bound, submultiplicativity, and
  coprime multiplicativity of the radical on $\mathbb{Z}$.
- `DiophantineQuality.maxAbs`, `DiophantineQuality.natAbs_le_maxAbs`,
  `DiophantineQuality.maxAbs_le_iff`, `DiophantineQuality.exists_natAbs_eq_maxAbs`,
  `DiophantineQuality.maxAbs_comp_equiv`, `DiophantineQuality.maxAbs_sign_mul`:
  maximum coordinate absolute value on $\mathbb{Z}^n$ and its order and symmetry properties.
- `DiophantineQuality.tupleQuality`, `DiophantineQuality.tupleQuality_lt_top`,
  `DiophantineQuality.tupleQuality_pos_iff`, `DiophantineQuality.tupleQuality_eq_zero_iff`,
  `DiophantineQuality.tupleQuality_comp_equiv`, `DiophantineQuality.tupleQuality_sign_mul`:
  tuple quality in $[0, \infty]$ and its basic properties.
- `DiophantineQuality.quality`, `DiophantineQuality.quality_restrict_one_lt_prod_natAbs`,
  `DiophantineQuality.quality_mono`, `DiophantineQuality.quality_union`,
  `DiophantineQuality.quality_eq_zero_of_finite`,
  `DiophantineQuality.quality_eq_limsup_cofinite`,
  `DiophantineQuality.quality_eq_limsup_atTop_of_equiv`:
  set quality of subsets $A \subseteq \mathbb{Z}^n$ and its cofinite limit superior
  characterizations.
- `DiophantineQuality.div_le_quality_of_seq_bound`: asymptotic polynomial-degree sequence criterion
  establishing $\mathrm{quality}(A) \ge c / d$.
-/

public section

open UniqueFactorizationMonoid

namespace Int

/-- For every integer $z \in \mathbb{Z}$ and nonzero exponent $e \in \mathbb{N}$,
$\mathrm{rad}(z^e) = \mathrm{rad}(z)$. -/
theorem radical_pow_eq (z : ℤ) {e : ℕ} (he : e ≠ 0) : radical (z ^ e) = radical z :=
  radical_pow z he

/-- For every nonzero integer $z \in \mathbb{Z}$, $\mathrm{rad}(z) \le |z|$. -/
theorem radical_le_natAbs {z : ℤ} (hz : z ≠ 0) : radical z ≤ z.natAbs := by
  rw [← radical_natAbs_eq_radical, Nat.cast_le]
  exact Nat.radical_le_self_iff.mpr (natAbs_ne_zero.mpr hz)

/-- Submultiplicativity of the integer radical:
$\mathrm{rad}(u v) \le \mathrm{rad}(u)\,\mathrm{rad}(v)$ for all $u, v \in \mathbb{Z}$. -/
theorem radical_mul_le (u v : ℤ) : radical (u * v) ≤ radical u * radical v :=
  le_of_dvd (mul_pos (radical_pos u) (radical_pos v)) radical_mul_dvd

/-- Finite-product submultiplicativity of the integer radical:
$\mathrm{rad}\bigl(\prod_{i \in s} f(i)\bigr) \le \prod_{i \in s} \mathrm{rad}(f(i))$. -/
theorem radical_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    radical (∏ i ∈ s, f i) ≤ ∏ i ∈ s, radical (f i) :=
  le_of_dvd (Finset.prod_pos fun i _ ↦ radical_pos (f i)) radical_prod_dvd

/-- Multiplicativity of the integer radical on coprime integers: if $u, v \in \mathbb{Z}$ are
coprime, then $\mathrm{rad}(u v) = \mathrm{rad}(u)\,\mathrm{rad}(v)$. -/
theorem radical_mul_of_isCoprime {u v : ℤ} (h : IsCoprime u v) :
    radical (u * v) = radical u * radical v :=
  radical_mul h.isRelPrime

end Int

namespace DiophantineQuality

/-! ### Maximum coordinate absolute value -/

/-- The maximum coordinate absolute value $M(a) = \sup_{i} |a_i| \in \mathbb{N}$ of an integer
$n$-tuple $a \in \mathbb{Z}^n$, equal to $0$ when $n = 0$. -/
def maxAbs {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (a i).natAbs

/-- Definitional expansion of `DiophantineQuality.maxAbs`. -/
theorem maxAbs_def {n : ℕ} (a : Fin n → ℤ) :
    maxAbs a = Finset.univ.sup fun i ↦ (a i).natAbs := by
  rfl

/-- On the empty arity $n = 0$, the maximum coordinate absolute value vanishes. -/
@[simp, grind =]
theorem maxAbs_zero_arity (a : Fin 0 → ℤ) : maxAbs a = 0 := by
  simp [maxAbs_def]

/-- The zero tuple has maximum coordinate absolute value $0$. -/
@[simp, grind =]
theorem maxAbs_zero {n : ℕ} : maxAbs (0 : Fin n → ℤ) = 0 := by
  simp [maxAbs_def]

/-- Negating all coordinates preserves the maximum coordinate absolute value. -/
@[simp, grind =]
theorem maxAbs_neg {n : ℕ} (a : Fin n → ℤ) : maxAbs (-a) = maxAbs a := by
  simp [maxAbs_def]

/-- Every coordinate's absolute value is bounded above by `maxAbs a`. -/
theorem natAbs_le_maxAbs {n : ℕ} (a : Fin n → ℤ) (i : Fin n) : (a i).natAbs ≤ maxAbs a :=
  Finset.le_sup (f := fun j ↦ (a j).natAbs) (Finset.mem_univ i)

/-- Upper-bound characterization of `maxAbs`: $M(a) \le B$ if and only if $|a_i| \le B$ for every
coordinate $i$. -/
theorem maxAbs_le_iff {n : ℕ} {a : Fin n → ℤ} {B : ℕ} :
    maxAbs a ≤ B ↔ ∀ i, (a i).natAbs ≤ B := by
  simp [maxAbs_def]

/-- For positive arity $n > 0$, some coordinate attains the maximum absolute value `maxAbs a`. -/
theorem exists_natAbs_eq_maxAbs {n : ℕ} (hn : 0 < n) (a : Fin n → ℤ) :
    ∃ i, (a i).natAbs = maxAbs a := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j ↦ (a j).natAbs)
  exact ⟨i, hi.symm⟩

/-- Reindexing coordinates along an equivalence `Fin m ≃ Fin n` preserves `maxAbs`. -/
@[simp]
theorem maxAbs_comp_equiv {n m : ℕ} (e : Fin m ≃ Fin n) (a : Fin n → ℤ) :
    maxAbs (a ∘ e) = maxAbs a := by
  refine le_antisymm ?_ ?_
  · exact maxAbs_le_iff.mpr fun i ↦ natAbs_le_maxAbs a (e i)
  · refine maxAbs_le_iff.mpr fun j ↦ ?_
    simpa using natAbs_le_maxAbs (a ∘ e) (e.symm j)

/-- Multiplying each coordinate by a sign $\varepsilon_i \in \{-1, 1\}$ (satisfying
$|\varepsilon_i| = 1$) preserves `maxAbs`. -/
theorem maxAbs_sign_mul {n : ℕ} {ε a : Fin n → ℤ} (hε : ∀ i, (ε i).natAbs = 1) :
    maxAbs (fun i ↦ ε i * a i) = maxAbs a := by
  simp only [maxAbs_def, Int.natAbs_mul, hε, one_mul]

/-! ### Tuple quality -/

/-- The quality $q(a) \in [0, \infty]$ of an integer $n$-tuple $a \in \mathbb{Z}^n$, given by
$\log M(a) / \log \mathrm{rad}(\prod_i a_i)$ when $|\prod_i a_i| > 1$ and $0$ when
$|\prod_i a_i| \le 1$. -/
noncomputable def tupleQuality {n : ℕ} (a : Fin n → ℤ) : ENNReal :=
  ENNReal.ofReal
    (Real.log (maxAbs a) / Real.log (radical (∏ i, a i) : ℤ))

/-- Definitional expansion of `DiophantineQuality.tupleQuality`. -/
theorem tupleQuality_def {n : ℕ} (a : Fin n → ℤ) :
    tupleQuality a = ENNReal.ofReal
      (Real.log (maxAbs a) / Real.log (radical (∏ i, a i) : ℤ)) := by
  rfl

/-- Whenever $|\prod_i a_i| \le 1$, the tuple quality vanishes. -/
theorem tupleQuality_eq_zero_of_prod_natAbs_le_one {n : ℕ} {a : Fin n → ℤ}
    (h : (∏ i, a i).natAbs ≤ 1) : tupleQuality a = 0 := by
  have hrad : radical (∏ i, a i) = 1 := Int.radical_eq_one_iff.mpr h
  simp [tupleQuality_def, hrad]

/-- On the empty arity $n = 0$, the tuple quality vanishes. -/
@[simp]
theorem tupleQuality_zero_arity (a : Fin 0 → ℤ) : tupleQuality a = 0 :=
  tupleQuality_eq_zero_of_prod_natAbs_le_one (by simp)

/-- Any tuple having at least one zero coordinate has tuple quality $0$. -/
theorem tupleQuality_eq_zero_of_exists_eq_zero {n : ℕ} {a : Fin n → ℤ} (h : ∃ i, a i = 0) :
    tupleQuality a = 0 := by
  rcases h with ⟨i, hi⟩
  apply tupleQuality_eq_zero_of_prod_natAbs_le_one
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
  simp

/-- Every integer tuple has finite quality $q(a) < \infty$. -/
theorem tupleQuality_lt_top {n : ℕ} (a : Fin n → ℤ) : tupleQuality a < ⊤ :=
  ENNReal.ofReal_lt_top

/-- The quality of an integer tuple is never $\infty$. -/
@[simp]
theorem tupleQuality_ne_top {n : ℕ} (a : Fin n → ℤ) : tupleQuality a ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private lemma natAbs_prod_univ {n : ℕ} (a : Fin n → ℤ) :
    (∏ i, a i).natAbs = ∏ i, (a i).natAbs := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Int.natAbs_mul, ih, Fin.prod_univ_succ]

/-- If $|\prod_i a_i| > 1$, then the maximum coordinate absolute value satisfies $M(a) \ge 2$. -/
theorem two_le_maxAbs_of_one_lt_prod_natAbs {n : ℕ} {a : Fin n → ℤ}
    (h : 1 < (∏ i, a i).natAbs) : 2 ≤ maxAbs a := by
  by_contra hlt
  have hle : maxAbs a ≤ 1 := by omega
  have hcoord : ∀ i, (a i).natAbs ≤ 1 := maxAbs_le_iff.mp hle
  have hprod : (∏ i, a i).natAbs ≤ 1 := by
    rw [natAbs_prod_univ]
    exact Finset.prod_le_one fun i _ ↦ hcoord i
  omega

/-- Tuple quality is strictly positive if and only if $|\prod_i a_i| > 1$. -/
@[simp, grind =]
theorem tupleQuality_pos_iff {n : ℕ} {a : Fin n → ℤ} :
    0 < tupleQuality a ↔ 1 < (∏ i, a i).natAbs := by
  constructor
  · intro hpos
    by_contra hle
    rw [tupleQuality_eq_zero_of_prod_natAbs_le_one (not_lt.mp hle)] at hpos
    exact lt_irrefl 0 hpos
  · intro hgt
    have hmax : (1 : ℝ) < (maxAbs a : ℝ) := by
      exact_mod_cast (show 1 < maxAbs a from two_le_maxAbs_of_one_lt_prod_natAbs hgt)
    have hrad : (1 : ℝ) < ((radical (∏ i, a i) : ℤ) : ℝ) := by
      exact_mod_cast Int.one_lt_radical_iff.mpr hgt
    rw [tupleQuality_def, ENNReal.ofReal_pos]
    exact div_pos (Real.log_pos hmax) (Real.log_pos hrad)

/-- Tuple quality vanishes if and only if $|\prod_i a_i| \le 1$. -/
@[simp]
theorem tupleQuality_eq_zero_iff {n : ℕ} {a : Fin n → ℤ} :
    tupleQuality a = 0 ↔ (∏ i, a i).natAbs ≤ 1 := by
  rw [← not_iff_not, ← ne_eq, ← pos_iff_ne_zero, tupleQuality_pos_iff, not_le]

/-- Reindexing coordinates along an equivalence `Fin m ≃ Fin n` preserves `tupleQuality`. -/
@[simp]
theorem tupleQuality_comp_equiv {n m : ℕ} (e : Fin m ≃ Fin n) (a : Fin n → ℤ) :
    tupleQuality (a ∘ e) = tupleQuality a := by
  have hprod : (∏ i, (a ∘ e) i) = ∏ i, a i := Equiv.prod_comp e a
  simp only [tupleQuality_def, maxAbs_comp_equiv, hprod]

/-- Multiplying each coordinate by a sign $\varepsilon_i \in \{-1, 1\}$ (satisfying
$|\varepsilon_i| = 1$) preserves `tupleQuality`. -/
theorem tupleQuality_sign_mul {n : ℕ} {ε a : Fin n → ℤ} (hε : ∀ i, (ε i).natAbs = 1) :
    tupleQuality (fun i ↦ ε i * a i) = tupleQuality a := by
  have hunit : IsUnit (∏ i, ε i) :=
    IsUnit.prod_univ_iff.mpr fun i ↦ Int.isUnit_iff_natAbs_eq.mpr (hε i)
  have hrad : radical (∏ i, (ε i * a i)) = radical (∏ i, a i) := by
    rw [Finset.prod_mul_distrib]
    exact radical_mul_of_isUnit_left hunit
  simp only [tupleQuality_def, maxAbs_sign_mul hε, hrad]

/-- Negating all coordinates preserves `tupleQuality`. -/
@[simp]
theorem tupleQuality_neg {n : ℕ} (a : Fin n → ℤ) : tupleQuality (-a) = tupleQuality a := by
  have hneg : (-a) = fun i ↦ (-1 : ℤ) * a i := by
    ext i
    simp
  rw [hneg]
  exact tupleQuality_sign_mul fun _ ↦ rfl

/-! ### Set quality and cofinite limit superior -/

/-- The set quality $\mathrm{quality}(A) \in [0, \infty]$ of a subset $A \subseteq \mathbb{Z}^n$,
defined as the infimum of all thresholds $q \in [0, \infty]$ for which only finitely many tuples
$a \in A$ satisfy $q(a) > q$. -/
noncomputable def quality {n : ℕ} (A : Set (Fin n → ℤ)) : ENNReal :=
  sInf {q : ENNReal | {a ∈ A | q < tupleQuality a}.Finite}

/-- Definitional expansion of `DiophantineQuality.quality`. -/
theorem quality_def {n : ℕ} (A : Set (Fin n → ℤ)) :
    quality A = sInf {q : ENNReal | {a ∈ A | q < tupleQuality a}.Finite} := by
  rfl

/-- Restricting a set $A \subseteq \mathbb{Z}^n$ to tuples with $|\prod_i a_i| > 1$ leaves its set
quality unchanged. -/
theorem quality_restrict_one_lt_prod_natAbs {n : ℕ} (A : Set (Fin n → ℤ)) :
    quality {a ∈ A | 1 < (∏ i, a i).natAbs} = quality A := by
  rw [quality_def, quality_def]
  congr 1
  ext q
  have hset : {a ∈ {b ∈ A | 1 < (∏ i, b i).natAbs} | q < tupleQuality a} =
      {a ∈ A | q < tupleQuality a} := by
    ext a
    exact ⟨fun ⟨⟨haA, _⟩, hq⟩ ↦ ⟨haA, hq⟩,
      fun ⟨haA, hq⟩ ↦ ⟨⟨haA, tupleQuality_pos_iff.mp (zero_le.trans_lt hq)⟩, hq⟩⟩
  change {a ∈ {b ∈ A | 1 < (∏ i, b i).natAbs} | q < tupleQuality a}.Finite ↔
    {a ∈ A | q < tupleQuality a}.Finite
  rw [hset]

/-- Set quality is monotone under subset inclusion. -/
theorem quality_mono {n : ℕ} {A B : Set (Fin n → ℤ)} (h : A ⊆ B) :
    quality A ≤ quality B :=
  sInf_le_sInf fun _ hfin ↦ hfin.subset fun _ ⟨haA, hq⟩ ↦ ⟨h haA, hq⟩

/-- Set quality of a binary union equals the maximum of the two set qualities. -/
@[simp]
theorem quality_union {n : ℕ} (A B : Set (Fin n → ℤ)) :
    quality (A ∪ B) = max (quality A) (quality B) := by
  refine le_antisymm ?_ (max_le (quality_mono Set.subset_union_left)
    (quality_mono Set.subset_union_right))
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, hmr, hrq⟩ := exists_between hlt
  obtain ⟨q₁, hq₁A, hq₁r⟩ := sInf_lt_iff.mp ((le_max_left _ _).trans_lt hmr)
  obtain ⟨q₂, hq₂B, hq₂r⟩ := sInf_lt_iff.mp ((le_max_right _ _).trans_lt hmr)
  have hfinA : {a ∈ A | r < tupleQuality a}.Finite :=
    hq₁A.subset fun a ⟨ha, hra⟩ ↦ ⟨ha, hq₁r.trans hra⟩
  have hfinB : {a ∈ B | r < tupleQuality a}.Finite :=
    hq₂B.subset fun a ⟨ha, hra⟩ ↦ ⟨ha, hq₂r.trans hra⟩
  have hfinU : {a ∈ A ∪ B | r < tupleQuality a}.Finite :=
    (hfinA.union hfinB).subset fun a ⟨hab, hra⟩ ↦
      hab.elim (fun ha ↦ Or.inl ⟨ha, hra⟩) (fun hb ↦ Or.inr ⟨hb, hra⟩)
  exact hrq.not_ge (sInf_le hfinU)

/-- Every finite subset $A \subseteq \mathbb{Z}^n$ has set quality $0$. -/
theorem quality_eq_zero_of_finite {n : ℕ} {A : Set (Fin n → ℤ)} (hA : A.Finite) :
    quality A = 0 :=
  le_antisymm (sInf_le (hA.subset fun _ ha ↦ ha.1)) zero_le

/-- The empty subset of $\mathbb{Z}^n$ has set quality $0$. -/
@[simp]
theorem quality_empty (n : ℕ) : quality (∅ : Set (Fin n → ℤ)) = 0 :=
  quality_eq_zero_of_finite Set.finite_empty

/-- Upper-bound criterion for set quality: if only finitely many $a \in A$ satisfy $q < q(a)$,
then $\mathrm{quality}(A) \le q$. -/
theorem quality_le_of_finite_gt {n : ℕ} {A : Set (Fin n → ℤ)} {q : ENNReal}
    (h : {a ∈ A | q < tupleQuality a}.Finite) : quality A ≤ q :=
  sInf_le h

/-- Lower-bound criterion for set quality: if infinitely many $a \in A$ satisfy $r < q(a)$ for
every $r < q$, then $q \le \mathrm{quality}(A)$. -/
theorem le_quality_of_infinite_gt {n : ℕ} {A : Set (Fin n → ℤ)} {q : ENNReal}
    (h : ∀ r < q, {a ∈ A | r < tupleQuality a}.Infinite) : q ≤ quality A :=
  le_sInf fun r hr ↦ not_lt.mp fun hrq ↦ h r hrq hr

/-- Set quality coincides with the limit superior of `tupleQuality` along the cofinite filter on
$A$. -/
theorem quality_eq_limsup_cofinite {n : ℕ} (A : Set (Fin n → ℤ)) :
    quality A = Filter.limsup (fun a : A ↦ tupleQuality a.1) Filter.cofinite := by
  rw [quality_def, Filter.limsup_eq]
  congr 1 with q
  simp only [Set.mem_ofPred_eq, Filter.eventually_cofinite, not_le]
  have himg : {a ∈ A | q < tupleQuality a} =
      Subtype.val '' {x : A | q < tupleQuality x.1} := by
    ext a
    exact ⟨fun ⟨ha, hq⟩ ↦ ⟨⟨a, ha⟩, hq, rfl⟩,
      fun ⟨⟨b, hb⟩, hq, hba⟩ ↦ hba ▸ ⟨hb, hq⟩⟩
  rw [himg]
  exact Set.finite_image_iff Subtype.val_injective.injOn

/-- For any bijective enumeration $e : \mathbb{N} \simeq A$ of a countably infinite subset
$A \subseteq \mathbb{Z}^n$, the set quality equals $\limsup_{k \to \infty} q(e(k))$. -/
theorem quality_eq_limsup_atTop_of_equiv {n : ℕ} {A : Set (Fin n → ℤ)} (e : ℕ ≃ A) :
    quality A = Filter.limsup (fun k ↦ tupleQuality (e k).1) Filter.atTop := by
  rw [quality_eq_limsup_cofinite]
  have hmap : Filter.map e Filter.atTop = Filter.cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact e.injective.tendsto_cofinite.antisymm e.surjective.le_map_cofinite
  rw [← hmap, ← Filter.limsup_comp]
  rfl

/-! ### Asymptotic polynomial-degree sequence criterion -/

/-- Asymptotic polynomial-degree sequence criterion: if $(a^{(k)})_{k \ge 0}$ is a sequence in
$\mathbb{Z}^n$ eventually lying in $A$ with $|\prod_i a^{(k)}_i| > 1$, $M(a^{(k)}) \ge x_k^c$, and
$\mathrm{rad}(\prod_i a^{(k)}_i) \le C x_k^d$ for constants $c, d, C > 0$ along a real sequence
$x_k \to +\infty$, then $\mathrm{quality}(A) \ge c / d$. -/
theorem div_le_quality_of_seq_bound {n : ℕ} {A : Set (Fin n → ℤ)}
    (a : ℕ → Fin n → ℤ) (x : ℕ → ℝ) (hx : Filter.Tendsto x Filter.atTop Filter.atTop)
    {c d C : ℝ} (hc : 0 < c) (hd : 0 < d) (hC : 0 < C)
    (hmem : ∀ᶠ k in Filter.atTop, a k ∈ A)
    (hprod : ∀ᶠ k in Filter.atTop, 1 < (∏ i, a k i).natAbs)
    (hmax : ∀ᶠ k in Filter.atTop, x k ^ c ≤ (maxAbs (a k) : ℝ))
    (hrad : ∀ᶠ k in Filter.atTop,
      ((radical (∏ i, a k i) : ℤ) : ℝ) ≤ C * x k ^ d) :
    ENNReal.ofReal (c / d) ≤ quality A := by
  refine le_quality_of_infinite_gt fun r hr ↦ ?_
  have hr_ne : r ≠ ⊤ := (hr.trans ENNReal.ofReal_lt_top).ne
  set q : ℝ := r.toReal
  have hqr : ENNReal.ofReal q = r := ENNReal.ofReal_toReal hr_ne
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hqcd : q < c / d := by
    by_contra hge
    exact hr.not_ge (hqr ▸ ENNReal.ofReal_le_ofReal (not_lt.mp hge))
  set ε : ℝ := c / d - q
  have hε : 0 < ε := sub_pos.mpr hqcd
  have hdε : 0 < d * ε := mul_pos hd hε
  have hdc : d * (q + ε) = c := by
    have hqe : q + ε = c / d := add_sub_cancel q (c / d)
    rw [hqe, mul_div_cancel₀ c hd.ne']
  set M₀ : ℝ := max 2 (Real.exp (q * Real.log C / (d * ε) + 1))
  have hxM : ∀ᶠ k in Filter.atTop, M₀ ≤ x k := Filter.tendsto_atTop.mp hx M₀
  have hall : ∀ᶠ k in Filter.atTop, a k ∈ A ∧ 1 < (∏ i, a k i).natAbs ∧
      x k ^ c ≤ (maxAbs (a k) : ℝ) ∧
      ((radical (∏ i, a k i) : ℤ) : ℝ) ≤ C * x k ^ d ∧
      M₀ ≤ x k :=
    hmem.and (hprod.and (hmax.and (hrad.and hxM)))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hall
  have hmem_super : ∀ k ≥ K₁, a k ∈ {b ∈ A | r < tupleQuality b} := by
    intro k hk
    obtain ⟨hkA, hkprod, hkmax, hkrad, hkM⟩ := hK₁ k hk
    refine ⟨hkA, ?_⟩
    have hx2 : 2 ≤ x k := (le_max_left _ _).trans hkM
    have hx0 : 0 < x k := by linarith
    have hexp_le : Real.exp (q * Real.log C / (d * ε) + 1) ≤ x k :=
      (le_max_right _ _).trans hkM
    have hlog_x : q * Real.log C / (d * ε) < Real.log (x k) := by
      have hle := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp] at hle
      linarith
    have hqlogC : q * Real.log C < d * ε * Real.log (x k) := by
      linarith [(div_lt_iff₀ hdε).mp hlog_x]
    set R : ℝ := ((radical (∏ i, a k i) : ℤ) : ℝ)
    have hR1 : 1 < R := by
      change (1 : ℝ) < ((radical (∏ i, a k i) : ℤ) : ℝ)
      exact_mod_cast Int.one_lt_radical_iff.mpr hkprod
    have hR0 : 0 < R := zero_lt_one.trans hR1
    have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
    have hxd_pos : 0 < x k ^ d := Real.rpow_pos_of_pos hx0 d
    have hlogR_le : Real.log R ≤ Real.log C + d * Real.log (x k) := by
      calc Real.log R ≤ Real.log (C * x k ^ d) := Real.log_le_log hR0 hkrad
        _ = Real.log C + Real.log (x k ^ d) := Real.log_mul hC.ne' hxd_pos.ne'
        _ = Real.log C + d * Real.log (x k) := by rw [Real.log_rpow hx0]
    have hxc_pos : 0 < x k ^ c := Real.rpow_pos_of_pos hx0 c
    have hlogM_ge : c * Real.log (x k) ≤ Real.log (maxAbs (a k)) := by
      calc c * Real.log (x k) = Real.log (x k ^ c) := (Real.log_rpow hx0 c).symm
        _ ≤ Real.log (maxAbs (a k)) := Real.log_le_log hxc_pos hkmax
    have hstrict : q * Real.log R < Real.log (maxAbs (a k)) := by
      have h1 : q * Real.log R ≤ q * (Real.log C + d * Real.log (x k)) :=
        mul_le_mul_of_nonneg_left hlogR_le hq0
      have h2 : d * ε * Real.log (x k) + d * q * Real.log (x k) = c * Real.log (x k) := by
        calc d * ε * Real.log (x k) + d * q * Real.log (x k)
            = d * (q + ε) * Real.log (x k) := by ring
          _ = c * Real.log (x k) := by rw [hdc]
      linarith
    have hdiv : q < Real.log (maxAbs (a k)) / Real.log R := (lt_div_iff₀ hlogR_pos).mpr hstrict
    rw [← hqr, tupleQuality_def]
    exact (ENNReal.ofReal_lt_ofReal_iff (hq0.trans_lt hdiv)).mpr hdiv
  intro hfin
  set s : Finset ℕ := (hfin.image maxAbs).toFinset
  set B : ℕ := s.sup id
  set X : ℝ := ((B : ℝ) + 1) ^ c⁻¹
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hx X)
  set k := max K₁ K₂
  have hk1 : K₁ ≤ k := le_max_left K₁ K₂
  have hk2 : K₂ ≤ k := le_max_right K₁ K₂
  have hmem_s : maxAbs (a k) ∈ s :=
    (Set.Finite.mem_toFinset _).mpr ⟨a k, hmem_super k hk1, rfl⟩
  have hmax_le_B : (maxAbs (a k) : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast Finset.le_sup (f := id) hmem_s
  have hB_pos : 0 < (B : ℝ) + 1 := by positivity
  have hX_nonneg : 0 ≤ X := Real.rpow_nonneg hB_pos.le _
  have hXc : (B : ℝ) + 1 ≤ x k ^ c := by
    calc (B : ℝ) + 1 = (((B : ℝ) + 1) ^ c⁻¹) ^ c := by
          rw [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ hc.ne', Real.rpow_one]
      _ ≤ x k ^ c := Real.rpow_le_rpow hX_nonneg (hK₂ k hk2) hc.le
  have hkmax := (hK₁ k hk1).2.2.1
  linarith

end DiophantineQuality
