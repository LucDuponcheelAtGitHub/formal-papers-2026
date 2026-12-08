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

public import Papers.arxiv_2610_16323.Prerequisites.NumberTheory.UnitEquation.NConjecture.Quality
public import Papers.arxiv_2610_16323.Prerequisites.NumberTheory.UnitEquation.NConjecture.Subsum
public import TauCeti.NumberTheory.AbcConjecture

/-!
# The $n$-Conjecture, Strong $n$-Conjecture, and Ramaekers's Conjecture

This module formulates the admissible zero-sum integer tuple families and open quality conjectures
generalizing the Masser–Oesterlé $abc$-conjecture to arbitrary arities $n \in \mathbb{N}$:

1. **Admissible tuple sets and conjecture statements**:
   - Browkin and Brzeziński's (1994) globally coprime subsum-admissible set $A(n)$
     (`DiophantineQuality.nConjectureTuples`) and the $n$-conjecture
     $\mathrm{quality}(A(n)) = 2n - 5$ (`DiophantineQuality.NConjecture`).
   - Browkin's (2000) pairwise-coprime zero-sum set $B(n)$
     (`DiophantineQuality.strongNConjectureTuples`) and the strong $n$-conjecture
     $\mathrm{quality}(B(n)) < \infty$ (`DiophantineQuality.StrongNConjecture`).
   - Ramaekers's (2009) pairwise-coprime subsum-admissible set $R(n)$
     (`DiophantineQuality.ramaekersTuples`), Ramaekers's conjecture $\mathrm{quality}(R(n)) = 1$
     (`DiophantineQuality.RamaekersConjecture`), and Hölzl, Kleine, and Stephan's (2025)
     factor-free strongly subsum-admissible set $U(F, n)$ (`DiophantineQuality.factorFreeTuples`).
2. **Inclusion and quality hierarchy**: the inclusions $U(F, n) \subseteq R(n) \subseteq B(n)$ for
   all $n \in \mathbb{N}$ and $R(n) \subseteq A(n)$ for all $n \ge 2$ (with sharpness witnesses at
   $n = 0$ and $n = 1$), together with the induced inequalities on set quality.
3. **Coincidence at $n = 3$ and equivalence with `TauCeti.AbcConjecture`**: at $n = 3$ one has
   $A(3) = R(3)$ and $\mathrm{quality}(B(3)) = \mathrm{quality}(A(3))$, and the upper bound
   $\mathrm{quality}(A(3)) \le 1$ is equivalent to the Masser–Oesterlé $abc$-conjecture
   (`DiophantineQuality.quality_nConjectureTuples_three_le_one_iff_abcConjecture`), yielding
   conditional equivalences for `NConjecture 3` and `RamaekersConjecture 3` given
   $1 \le \mathrm{quality}(A(3))$.

## Main declarations

- `DiophantineQuality.nConjectureTuples`, `DiophantineQuality.NConjecture`,
  `DiophantineQuality.strongNConjectureTuples`, `DiophantineQuality.StrongNConjecture`,
  `DiophantineQuality.ramaekersTuples`, `DiophantineQuality.RamaekersConjecture`,
  `DiophantineQuality.factorFreeTuples`, `DiophantineQuality.factorFreeTuples_anti`: admissible
  zero-sum tuple sets and conjecture predicates across arity $n$.
- `DiophantineQuality.factorFreeTuples_subset_ramaekersTuples`,
  `DiophantineQuality.ramaekersTuples_subset_strongNConjectureTuples`,
  `DiophantineQuality.ramaekersTuples_subset_nConjectureTuples`,
  `DiophantineQuality.quality_factorFreeTuples_le_ramaekersTuples`,
  `DiophantineQuality.quality_ramaekersTuples_le_strongNConjectureTuples`,
  `DiophantineQuality.quality_ramaekersTuples_le_nConjectureTuples`,
  `DiophantineQuality.not_ramaekersTuples_subset_nConjectureTuples_zero`,
  `DiophantineQuality.not_ramaekersTuples_subset_nConjectureTuples_one`: inclusion hierarchy,
  quality monotonicity bounds, and low-arity sharpness counterexamples.
- `DiophantineQuality.nConjectureTuples_three_eq_ramaekersTuples`,
  `DiophantineQuality.quality_strongNConjectureTuples_three`,
  `DiophantineQuality.quality_nConjectureTuples_three_le_one_iff_abcConjecture`,
  `DiophantineQuality.nConjecture_three_iff_abcConjecture_of_one_le`,
  `DiophantineQuality.ramaekersConjecture_three_iff_abcConjecture_of_one_le`: coincidence of the
  three formulations at $n = 3$ and equivalence with `TauCeti.AbcConjecture`.
-/

public section

open UniqueFactorizationMonoid
open TauCeti (AbcConjecture abcConjecture_iff)

namespace DiophantineQuality

/-! ### Admissible tuple sets and conjecture statements -/

/-- Browkin and Brzeziński's admissible set $A(n) \subseteq \mathbb{Z}^n$ of integer $n$-tuples
with vanishing total sum, satisfying the subsum condition `SSC`, and having global greatest common
divisor `Finset.univ.gcd a = 1`. -/
def nConjectureTuples (n : ℕ) : Set (Fin n → ℤ) :=
  {a | ∑ i, a i = 0 ∧ SSC a ∧ Finset.univ.gcd a = 1}

/-- Membership characterization for `DiophantineQuality.nConjectureTuples`. -/
@[simp, grind =]
theorem mem_nConjectureTuples_iff {n : ℕ} {a : Fin n → ℤ} :
    a ∈ nConjectureTuples n ↔ ∑ i, a i = 0 ∧ SSC a ∧ Finset.univ.gcd a = 1 :=
  Iff.rfl

/-- Definitional expansion of `DiophantineQuality.nConjectureTuples`. -/
theorem nConjectureTuples_def (n : ℕ) :
    nConjectureTuples n = {a | ∑ i, a i = 0 ∧ SSC a ∧ Finset.univ.gcd a = 1} := by
  rfl

/-- **Browkin and Brzeziński's $n$-conjecture** (J. Browkin and J. Brzeziński, *Some remarks on the
$abc$-conjecture*, Math. Comp. 62 (1994), no. 206, 931–939): for arity $n$ (formulated in the
literature for $n \ge 3$), the set quality of $A(n)$ equals $2n - 5$. -/
def NConjecture (n : ℕ) : Prop :=
  quality (nConjectureTuples n) = (2 * n - 5 : ℕ)

/-- Definitional unfolding of `DiophantineQuality.NConjecture`. -/
theorem nConjecture_def (n : ℕ) :
    NConjecture n ↔ quality (nConjectureTuples n) = (2 * n - 5 : ℕ) :=
  Iff.rfl

/-- Browkin's set $B(n) \subseteq \mathbb{Z}^n$ of pairwise-coprime zero-sum integer $n$-tuples. -/
def strongNConjectureTuples (n : ℕ) : Set (Fin n → ℤ) :=
  {a | ∑ i, a i = 0 ∧ PairwiseCoprime a}

/-- Membership characterization for `DiophantineQuality.strongNConjectureTuples`. -/
@[simp, grind =]
theorem mem_strongNConjectureTuples_iff {n : ℕ} {a : Fin n → ℤ} :
    a ∈ strongNConjectureTuples n ↔ ∑ i, a i = 0 ∧ PairwiseCoprime a :=
  Iff.rfl

/-- Definitional expansion of `DiophantineQuality.strongNConjectureTuples`. -/
theorem strongNConjectureTuples_def (n : ℕ) :
    strongNConjectureTuples n = {a | ∑ i, a i = 0 ∧ PairwiseCoprime a} := by
  rfl

/-- **Browkin's strong $n$-conjecture** (J. Browkin, *The $abc$-conjecture*, in *Number Theory*,
Birkhäuser Basel, 2000, pp. 75–105): for arity $n$ (formulated for $n \ge 3$), the set quality of
the pairwise-coprime zero-sum set $B(n)$ is finite. -/
def StrongNConjecture (n : ℕ) : Prop :=
  quality (strongNConjectureTuples n) < ⊤

/-- Definitional unfolding of `DiophantineQuality.StrongNConjecture`. -/
theorem strongNConjecture_def (n : ℕ) :
    StrongNConjecture n ↔ quality (strongNConjectureTuples n) < ⊤ :=
  Iff.rfl

/-- Ramaekers's set $R(n) \subseteq \mathbb{Z}^n$ of pairwise-coprime zero-sum integer $n$-tuples
satisfying the subsum condition `SSC`. -/
def ramaekersTuples (n : ℕ) : Set (Fin n → ℤ) :=
  {a | ∑ i, a i = 0 ∧ SSC a ∧ PairwiseCoprime a}

/-- Membership characterization for `DiophantineQuality.ramaekersTuples`. -/
@[simp, grind =]
theorem mem_ramaekersTuples_iff {n : ℕ} {a : Fin n → ℤ} :
    a ∈ ramaekersTuples n ↔ ∑ i, a i = 0 ∧ SSC a ∧ PairwiseCoprime a :=
  Iff.rfl

/-- Definitional expansion of `DiophantineQuality.ramaekersTuples`. -/
theorem ramaekersTuples_def (n : ℕ) :
    ramaekersTuples n = {a | ∑ i, a i = 0 ∧ SSC a ∧ PairwiseCoprime a} := by
  rfl

/-- **Ramaekers's conjecture** (C. A. J. Ramaekers, *The $abc$-conjecture and the $n$-conjecture*,
Master's thesis, Eindhoven University of Technology, 2009; refuted for larger arities by R. Hölzl,
S. Kleine, and F. Stephan, *Improved lower bounds for strong $n$-conjectures*, J. Aust. Math. Soc.
119 (2025), no. 1, 61–81): for arity $n$ (formulated for $n \ge 3$), the set quality of $R(n)$
equals $1$. -/
def RamaekersConjecture (n : ℕ) : Prop :=
  quality (ramaekersTuples n) = 1

/-- Definitional unfolding of `DiophantineQuality.RamaekersConjecture`. -/
theorem ramaekersConjecture_def (n : ℕ) :
    RamaekersConjecture n ↔ quality (ramaekersTuples n) = 1 :=
  Iff.rfl

/-- Hölzl, Kleine, and Stephan's factor-free set $U(F, n) \subseteq \mathbb{Z}^n$ (R. Hölzl,
S. Kleine, and F. Stephan, *Improved lower bounds for strong $n$-conjectures*, J. Aust. Math. Soc.
119 (2025), no. 1, 61–81) consisting of pairwise-coprime zero-sum $n$-tuples satisfying `StrongSSC`
whose coordinates avoid all divisors in $F$. -/
def factorFreeTuples (F : Finset ℕ) (n : ℕ) : Set (Fin n → ℤ) :=
  {a | ∑ i, a i = 0 ∧ StrongSSC a ∧ PairwiseCoprime a ∧ ∀ f ∈ F, ∀ i, ¬(f : ℤ) ∣ a i}

/-- Membership characterization for `DiophantineQuality.factorFreeTuples`. -/
@[simp, grind =]
theorem mem_factorFreeTuples_iff {F : Finset ℕ} {n : ℕ} {a : Fin n → ℤ} :
    a ∈ factorFreeTuples F n ↔
      ∑ i, a i = 0 ∧ StrongSSC a ∧ PairwiseCoprime a ∧ ∀ f ∈ F, ∀ i, ¬(f : ℤ) ∣ a i :=
  Iff.rfl

/-- Definitional expansion of `DiophantineQuality.factorFreeTuples`. -/
theorem factorFreeTuples_def (F : Finset ℕ) (n : ℕ) :
    factorFreeTuples F n =
      {a | ∑ i, a i = 0 ∧ StrongSSC a ∧ PairwiseCoprime a ∧ ∀ f ∈ F, ∀ i, ¬(f : ℤ) ∣ a i} := by
  rfl

/-- Enlarging the forbidden-factor set $F$ shrinks `factorFreeTuples F n`. -/
theorem factorFreeTuples_anti {F₁ F₂ : Finset ℕ} (h : F₁ ⊆ F₂) (n : ℕ) :
    factorFreeTuples F₂ n ⊆ factorFreeTuples F₁ n :=
  fun _ ⟨hsum, hssc, hpc, hf⟩ ↦ ⟨hsum, hssc, hpc, fun f hf₁ ↦ hf f (h hf₁)⟩

/-! ### Inclusion hierarchy and low-arity sharpness -/

private lemma finset_gcd_eq_one_of_isUnit {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (h : IsUnit (s.gcd f)) : s.gcd f = 1 := by
  rw [← Finset.normalize_gcd, normalize_eq_one.mpr h]

/-- Every factor-free tuple in $U(F, n)$ belongs to Ramaekers's set $R(n)$. -/
theorem factorFreeTuples_subset_ramaekersTuples (F : Finset ℕ) (n : ℕ) :
    factorFreeTuples F n ⊆ ramaekersTuples n :=
  fun _ ⟨hsum, hssc, hpc, _⟩ ↦ ⟨hsum, hssc.ssc, hpc⟩

/-- Every tuple in Ramaekers's set $R(n)$ belongs to Browkin's set $B(n)$. -/
theorem ramaekersTuples_subset_strongNConjectureTuples (n : ℕ) :
    ramaekersTuples n ⊆ strongNConjectureTuples n :=
  fun _ ⟨hsum, _, hpc⟩ ↦ ⟨hsum, hpc⟩

/-- For every arity $n \ge 2$, Ramaekers's set $R(n)$ is contained in Browkin and Brzeziński's set
$A(n)$. -/
theorem ramaekersTuples_subset_nConjectureTuples {n : ℕ} (hn : 2 ≤ n) :
    ramaekersTuples n ⊆ nConjectureTuples n := by
  intro a ⟨hsum, hssc, hpc⟩
  refine ⟨hsum, hssc, ?_⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [i₀, i₁] at hval
  have hcop : IsCoprime (a i₀) (a i₁) := (pairwiseCoprime_def a).mp hpc hne
  exact finset_gcd_eq_one_of_isUnit
    (hcop.isUnit_of_dvd' (Finset.gcd_dvd (Finset.mem_univ i₀))
      (Finset.gcd_dvd (Finset.mem_univ i₁)))

/-- Set quality inequality $\mathrm{quality}(U(F, n)) \le \mathrm{quality}(R(n))$ induced by
$U(F, n) \subseteq R(n)$. -/
theorem quality_factorFreeTuples_le_ramaekersTuples (F : Finset ℕ) (n : ℕ) :
    quality (factorFreeTuples F n) ≤ quality (ramaekersTuples n) :=
  quality_mono (factorFreeTuples_subset_ramaekersTuples F n)

/-- Set quality inequality $\mathrm{quality}(R(n)) \le \mathrm{quality}(B(n))$ induced by
$R(n) \subseteq B(n)$. -/
theorem quality_ramaekersTuples_le_strongNConjectureTuples (n : ℕ) :
    quality (ramaekersTuples n) ≤ quality (strongNConjectureTuples n) :=
  quality_mono (ramaekersTuples_subset_strongNConjectureTuples n)

/-- For $n \ge 2$, set quality satisfies $\mathrm{quality}(R(n)) \le \mathrm{quality}(A(n))$. -/
theorem quality_ramaekersTuples_le_nConjectureTuples {n : ℕ} (hn : 2 ≤ n) :
    quality (ramaekersTuples n) ≤ quality (nConjectureTuples n) :=
  quality_mono (ramaekersTuples_subset_nConjectureTuples hn)

/-- Sharpness of $n \ge 2$ at $n = 0$: the empty tuple belongs to $R(0)$ but not to $A(0)$, since
its empty gcd equals $0 \neq 1$. -/
theorem not_ramaekersTuples_subset_nConjectureTuples_zero :
    ¬(ramaekersTuples 0 ⊆ nConjectureTuples 0) := by
  intro hsub
  have hmem : (0 : Fin 0 → ℤ) ∈ ramaekersTuples 0 := by
    rw [mem_ramaekersTuples_iff, ssc_def, pairwiseCoprime_def]
    exact ⟨by simp, fun b ⟨i, _⟩ ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hgcd := (mem_nConjectureTuples_iff.mp (hsub hmem)).2.2
  simp at hgcd

/-- Sharpness of $n \ge 2$ at $n = 1$: the $1$-tuple $(0)$ belongs to $R(1)$ but not to $A(1)$,
since $\gcd(0) = 0 \neq 1$. -/
theorem not_ramaekersTuples_subset_nConjectureTuples_one :
    ¬(ramaekersTuples 1 ⊆ nConjectureTuples 1) := by
  intro hsub
  have hmem : (0 : Fin 1 → ℤ) ∈ ramaekersTuples 1 := by
    rw [mem_ramaekersTuples_iff, ssc_def, pairwiseCoprime_def]
    refine ⟨by simp, fun b ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
    rw [Subsingleton.elim j i] at hj
    exact (Finset.mem_compl.mp hj hi).elim
  have hgcd := (mem_nConjectureTuples_iff.mp (hsub hmem)).2.2
  simp at hgcd

/-! ### Coincidence at $n = 3$ and equivalence with the $abc$-conjecture -/

private lemma ssc_three_of_sum_eq_zero_of_ne_zero {t : Fin 3 → ℤ} (hsum : ∑ i, t i = 0)
    (hne : ∀ i, t i ≠ 0) : SSC t := by
  rw [ssc_def]
  intro b hb hbc
  have hb_pos : 0 < b.card := Finset.card_pos.mpr hb
  have hbc_pos : 0 < bᶜ.card := Finset.card_pos.mpr hbc
  have hcard_compl : bᶜ.card = 3 - b.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have h12 : b.card = 1 ∨ b.card = 2 := by omega
  rcases h12 with h1 | h2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simpa using hne i
  · have hc1 : bᶜ.card = 1 := by omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
    have hsplit : ∑ i ∈ b, t i + ∑ j ∈ bᶜ, t j = 0 := by
      rw [Finset.sum_add_sum_compl, hsum]
    rw [hk, Finset.sum_singleton] at hsplit
    have heq : ∑ i ∈ b, t i = -t k := eq_neg_of_add_eq_zero_left hsplit
    rw [heq]
    exact neg_ne_zero.mpr (hne k)

/-- At arity $n = 3$, Browkin and Brzeziński's set $A(3)$ coincides with Ramaekers's set $R(3)$. -/
theorem nConjectureTuples_three_eq_ramaekersTuples :
    nConjectureTuples 3 = ramaekersTuples 3 := by
  refine Set.Subset.antisymm ?_ (ramaekersTuples_subset_nConjectureTuples (by decide))
  intro a ⟨hsum, hssc, hgcd⟩
  refine ⟨hsum, hssc, ?_⟩
  rw [Fin.sum_univ_three] at hsum
  rw [pairwiseCoprime_def]
  intro i j hij
  refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
  let d : ℤ := Int.gcd (a i) (a j)
  have hdi : d ∣ a i := Int.gcd_dvd_left (a i) (a j)
  have hdj : d ∣ a j := Int.gcd_dvd_right (a i) (a j)
  have hdvd_all : ∀ k : Fin 3, d ∣ a k := by
    intro k
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · fin_cases k
      · exact hdi
      · exact hdj
      · have h2 : a 2 = -(a 0 + a 1) := by omega
        exact h2 ▸ dvd_neg.mpr (dvd_add hdi hdj)
    · fin_cases k
      · exact hdi
      · have h1 : a 1 = -(a 0 + a 2) := by omega
        exact h1 ▸ dvd_neg.mpr (dvd_add hdi hdj)
      · exact hdj
    · fin_cases k
      · exact hdj
      · exact hdi
      · have h2 : a 2 = -(a 1 + a 0) := by omega
        exact h2 ▸ dvd_neg.mpr (dvd_add hdi hdj)
    · exact (hij rfl).elim
    · fin_cases k
      · have h0 : a 0 = -(a 1 + a 2) := by omega
        exact h0 ▸ dvd_neg.mpr (dvd_add hdi hdj)
      · exact hdi
      · exact hdj
    · fin_cases k
      · exact hdj
      · have h1 : a 1 = -(a 2 + a 0) := by omega
        exact h1 ▸ dvd_neg.mpr (dvd_add hdi hdj)
      · exact hdi
    · fin_cases k
      · have h0 : a 0 = -(a 2 + a 1) := by omega
        exact h0 ▸ dvd_neg.mpr (dvd_add hdi hdj)
      · exact hdj
      · exact hdi
    · exact (hij rfl).elim
  have hdvd_one : d ∣ 1 := hgcd ▸ Finset.dvd_gcd fun k _ ↦ hdvd_all k
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd_one)

/-- At arity $n = 3$, the pairwise-coprime zero-sum set $B(3)$ has the same set quality as $A(3)$.
-/
theorem quality_strongNConjectureTuples_three :
    quality (strongNConjectureTuples 3) = quality (nConjectureTuples 3) := by
  rw [← quality_restrict_one_lt_prod_natAbs (strongNConjectureTuples 3),
    nConjectureTuples_three_eq_ramaekersTuples,
    ← quality_restrict_one_lt_prod_natAbs (ramaekersTuples 3)]
  congr 1
  ext t
  refine ⟨fun ⟨⟨hsum, hpc⟩, hprod⟩ ↦ ⟨⟨hsum, ?_, hpc⟩, hprod⟩,
    fun ⟨⟨hsum, _, hpc⟩, hprod⟩ ↦ ⟨⟨hsum, hpc⟩, hprod⟩⟩
  refine ssc_three_of_sum_eq_zero_of_ne_zero hsum fun i hti ↦ ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hti] at hprod
  simp at hprod

private lemma mem_nConjectureTuples_three_iff {t : Fin 3 → ℤ} :
    t ∈ nConjectureTuples 3 ↔ t 0 + t 1 + t 2 = 0 ∧ (∀ i, t i ≠ 0) ∧ IsCoprime (t 0) (t 1) := by
  constructor
  · intro ht
    have htR : t ∈ ramaekersTuples 3 := nConjectureTuples_three_eq_ramaekersTuples ▸ ht
    rcases htR with ⟨hsum, hssc, hpc⟩
    refine ⟨by simpa [Fin.sum_univ_three] using hsum,
      fun i ↦ hssc.entry_ne_zero (by decide) i,
      (pairwiseCoprime_def t).mp hpc (by decide : (0 : Fin 3) ≠ 1)⟩
  · rintro ⟨hsum3, hne, hcop01⟩
    have hsum : ∑ i, t i = 0 := by rw [Fin.sum_univ_three, hsum3]
    refine ⟨hsum, ssc_three_of_sum_eq_zero_of_ne_zero hsum hne, ?_⟩
    exact finset_gcd_eq_one_of_isUnit
      (hcop01.isUnit_of_dvd' (Finset.gcd_dvd (Finset.mem_univ 0))
        (Finset.gcd_dvd (Finset.mem_univ 1)))

private lemma one_lt_prod_natAbs_of_mem_nConjectureTuples_three {t : Fin 3 → ℤ}
    (ht : t ∈ nConjectureTuples 3) : 1 < (∏ i, t i).natAbs := by
  obtain ⟨hsum, hne, -⟩ := mem_nConjectureTuples_three_iff.mp ht
  have h0 : 0 < (t 0).natAbs := Int.natAbs_pos.mpr (hne 0)
  have h1 : 0 < (t 1).natAbs := Int.natAbs_pos.mpr (hne 1)
  have h2 : 0 < (t 2).natAbs := Int.natAbs_pos.mpr (hne 2)
  rw [Fin.prod_univ_three, Int.natAbs_mul, Int.natAbs_mul]
  by_contra hle
  have hpos_prod : 0 < (t 0).natAbs * (t 1).natAbs * (t 2).natAbs :=
    Nat.mul_pos (Nat.mul_pos h0 h1) h2
  have heq_prod : (t 0).natAbs * (t 1).natAbs * (t 2).natAbs = 1 := by omega
  have h12 : 1 ≤ (t 1).natAbs * (t 2).natAbs := Nat.mul_pos h1 h2
  have heq0 : (t 0).natAbs = 1 := by nlinarith
  rw [heq0, one_mul] at heq_prod
  have heq1 : (t 1).natAbs = 1 := by nlinarith
  have heq2 : (t 2).natAbs = 1 := by nlinarith
  rcases Int.natAbs_eq_iff.mp heq0 with h0' | h0' <;>
    rcases Int.natAbs_eq_iff.mp heq1 with h1' | h1' <;>
    rcases Int.natAbs_eq_iff.mp heq2 with h2' | h2' <;>
    omega

private lemma maxAbs_fin_three (t : Fin 3 → ℤ) :
    maxAbs t = max (max (t 0).natAbs (t 1).natAbs) (t 2).natAbs := by
  refine le_antisymm (maxAbs_le_iff.mpr fun i ↦ ?_)
    (max_le (max_le (natAbs_le_maxAbs t 0) (natAbs_le_maxAbs t 1)) (natAbs_le_maxAbs t 2))
  fin_cases i <;> simp

private lemma ofReal_one_add_lt_tupleQuality_iff {t : Fin 3 → ℤ} (ht : t ∈ nConjectureTuples 3)
    (ε : ℝ) :
    ENNReal.ofReal (1 + ε) < tupleQuality t ↔
      ((radical (∏ i, t i).natAbs : ℕ) : ℝ) ^ (1 + ε) < (maxAbs t : ℝ) := by
  have hprod : 1 < (∏ i, t i).natAbs := one_lt_prod_natAbs_of_mem_nConjectureTuples_three ht
  have hM2 : 2 ≤ maxAbs t := two_le_maxAbs_of_one_lt_prod_natAbs hprod
  have hM0 : (0 : ℝ) < (maxAbs t : ℝ) := by exact_mod_cast (show 0 < maxAbs t by omega)
  set R : ℝ := ((radical (∏ i, t i).natAbs : ℕ) : ℝ)
  have hR1 : 1 < R := Nat.one_lt_cast.mpr (Nat.one_lt_radical_iff.mpr hprod)
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  have hR_eq : ((radical (∏ i, t i) : ℤ) : ℝ) = R := by
    rw [← Int.radical_natAbs_eq_radical]
    exact Int.cast_natCast _
  have hdiv_pos : 0 < Real.log (maxAbs t) / Real.log R :=
    div_pos (Real.log_pos (by exact_mod_cast (show 1 < maxAbs t by omega))) hlogR
  rw [tupleQuality_def, hR_eq, ENNReal.ofReal_lt_ofReal_iff hdiv_pos, lt_div_iff₀ hlogR,
    ← Real.log_rpow hR0, Real.log_lt_log_iff (Real.rpow_pos_of_pos hR0 _) hM0]

private lemma quality_le_one_iff_forall_finite {n : ℕ} (A : Set (Fin n → ℤ)) :
    quality A ≤ 1 ↔
      ∀ ε : ℝ, 0 < ε → {a ∈ A | ENNReal.ofReal (1 + ε) < tupleQuality a}.Finite := by
  refine ⟨fun hq ε hε ↦ ?_, fun H ↦ ?_⟩
  · have hlt : quality A < ENNReal.ofReal (1 + ε) := by
      refine hq.trans_lt ?_
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [quality_def] at hlt
    obtain ⟨q₀, hq₀_fin, hq₀_lt⟩ := sInf_lt_iff.mp hlt
    exact hq₀_fin.subset fun a ⟨haA, haq⟩ ↦ ⟨haA, hq₀_lt.trans haq⟩
  · by_contra hgt
    rw [not_le] at hgt
    have hle2 : quality A ≤ ENNReal.ofReal (1 + 1) := quality_le_of_finite_gt (H 1 zero_lt_one)
    have hne_top : quality A ≠ ⊤ := (hle2.trans_lt ENNReal.ofReal_lt_top).ne
    have h1_lt : (1 : ℝ) < (quality A).toReal := by
      by_contra hle1
      have hle' : quality A ≤ 1 := by
        rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (not_lt.mp hle1)
      exact hgt.not_ge hle'
    set ε : ℝ := ((quality A).toReal - 1) / 2 with hε_def
    have hε : 0 < ε := by linarith [hε_def]
    have hle_eps : quality A ≤ ENNReal.ofReal (1 + ε) := quality_le_of_finite_gt (H ε hε)
    have hlt_eps : ENNReal.ofReal (1 + ε) < quality A := by
      rw [← ENNReal.ofReal_toReal hne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hε_def])).mpr (by linarith [hε_def])
    exact hlt_eps.not_ge hle_eps

/-- The upper bound $\mathrm{quality}(A(3)) \le 1$ holds if and only if the Masser–Oesterlé
$abc$-conjecture (`TauCeti.AbcConjecture`) holds. -/
theorem quality_nConjectureTuples_three_le_one_iff_abcConjecture :
    quality (nConjectureTuples 3) ≤ 1 ↔ AbcConjecture := by
  rw [quality_le_one_iff_forall_finite, abcConjecture_iff]
  refine ⟨fun H ε hε ↦ ?_, fun H ε hε ↦ ?_⟩
  · have hE : {t ∈ nConjectureTuples 3 | ENNReal.ofReal (1 + ε) < tupleQuality t}.Finite := H ε hε
    set s : Finset ℕ := (hE.image maxAbs).toFinset
    set C : ℝ := max 1 (s.sup id : ℕ)
    have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
    have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC1
    refine ⟨C, fun x y z hcop hxyz ↦ ?_⟩
    set R : ℝ := ((radical (x * y * z).natAbs : ℕ) : ℝ)
    have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr (Nat.radical_pos (x * y * z).natAbs)
    have hRpow1 : (1 : ℝ) ≤ R ^ (1 + ε) := Real.one_le_rpow hR1 (by linarith)
    by_cases h0 : x = 0 ∨ y = 0 ∨ z = 0
    · have hxy_cop : x.natAbs.Coprime y.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
      have hmax1 : max (max x.natAbs y.natAbs) z.natAbs ≤ 1 := by
        rcases h0 with rfl | rfl | rfl
        · simp only [Int.natAbs_zero, Nat.coprime_zero_left] at hxy_cop
          have hzx : z = y := by omega
          subst hzx
          omega
        · simp only [Int.natAbs_zero, Nat.coprime_zero_right] at hxy_cop
          have hzx : z = x := by omega
          subst hzx
          omega
        · have hyx : y = -x := by omega
          subst hyx
          simp only [Int.natAbs_neg, Nat.coprime_self] at hxy_cop
          omega
      exact (Nat.cast_le_one.mpr hmax1).trans (one_le_mul_of_one_le_of_one_le hC1 hRpow1)
    · push Not at h0
      rcases h0 with ⟨hx0, hy0, hz0⟩
      let t : Fin 3 → ℤ := ![x, y, -z]
      have htA : t ∈ nConjectureTuples 3 := by
        refine mem_nConjectureTuples_three_iff.mpr ⟨by simp [t]; omega, ?_, hcop⟩
        intro i
        fin_cases i
        · exact hx0
        · exact hy0
        · exact neg_ne_zero.mpr hz0
      have hmax_eq : maxAbs t = max (max x.natAbs y.natAbs) z.natAbs := by
        simp [maxAbs_fin_three, t]
      have hprod_eq : (∏ i, t i).natAbs = (x * y * z).natAbs := by
        simp [Fin.prod_univ_three, t, Int.natAbs_mul, mul_assoc]
      rw [← hmax_eq]
      by_cases hqt : ENNReal.ofReal (1 + ε) < tupleQuality t
      · have hmem_s : maxAbs t ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨t, ⟨htA, hqt⟩, rfl⟩
        have hle_sup : (maxAbs t : ℝ) ≤ (s.sup id : ℕ) := by
          exact_mod_cast Finset.le_sup (f := id) hmem_s
        have hle_C : (maxAbs t : ℝ) ≤ C := hle_sup.trans (le_max_right _ _)
        exact hle_C.trans (le_mul_of_one_le_right hC0 hRpow1)
      · have hle_R : (maxAbs t : ℝ) ≤ R ^ (1 + ε) := by
          have hnot := mt (ofReal_one_add_lt_tupleQuality_iff htA ε).mpr hqt
          rw [hprod_eq] at hnot
          exact not_lt.mp hnot
        exact hle_R.trans (le_mul_of_one_le_left (zero_le_one.trans hRpow1) hC1)
  · obtain ⟨C, hC⟩ := H (ε / 2) (by positivity)
    set C₁ : ℝ := max C 1
    have hC₁1 : (1 : ℝ) ≤ C₁ := le_max_right C 1
    have hC₁0 : (0 : ℝ) < C₁ := zero_lt_one.trans_le hC₁1
    set B : ℝ := C₁ * (C₁ ^ (ε / 2)⁻¹) ^ (1 + ε / 2)
    set N : ℕ := ⌈B⌉₊
    have hbox_fin : (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-(N : ℤ)) (N : ℤ)).Finite :=
      Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
    refine hbox_fin.subset fun t ⟨htA, hqt⟩ ↦ ?_
    obtain ⟨hsum, -, hcop⟩ := mem_nConjectureTuples_three_iff.mp htA
    have hxyz : t 0 + t 1 = -t 2 := by omega
    have hprod_eq : (∏ i, t i).natAbs = (t 0 * t 1 * (-t 2)).natAbs := by
      simp [Fin.prod_univ_three, Int.natAbs_mul, mul_assoc]
    have hmax_eq : maxAbs t = max (max (t 0).natAbs (t 1).natAbs) (-t 2).natAbs := by
      simp [maxAbs_fin_three]
    set R : ℝ := ((radical (∏ i, t i).natAbs : ℕ) : ℝ)
    have hR0 : 0 < R := Nat.cast_pos.mpr (Nat.radical_pos (∏ i, t i).natAbs)
    have hlt_M : R ^ (1 + ε) < (maxAbs t : ℝ) :=
      (ofReal_one_add_lt_tupleQuality_iff htA ε).mp hqt
    have hle_C : (maxAbs t : ℝ) ≤ C₁ * R ^ (1 + ε / 2) := by
      have h1 := hC (t 0) (t 1) (-t 2) hcop hxyz
      rw [← hmax_eq, ← hprod_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hR0.le _))
    have hsplit : R ^ (1 + ε) = R ^ (1 + ε / 2) * R ^ (ε / 2) := by
      rw [← Real.rpow_add hR0]
      congr 1
      ring
    have hRe_lt : R ^ (ε / 2) < C₁ := by
      have hpos_half : 0 < R ^ (1 + ε / 2) := Real.rpow_pos_of_pos hR0 _
      have hmul_lt : R ^ (1 + ε / 2) * R ^ (ε / 2) < C₁ * R ^ (1 + ε / 2) := by linarith
      nlinarith
    have hR_lt : R < C₁ ^ (ε / 2)⁻¹ := by
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hR0.le _) hRe_lt
        (inv_pos.mpr (by positivity : 0 < ε / 2))
      rwa [Real.rpow_rpow_inv hR0.le (by positivity : ε / 2 ≠ 0)] at hpow
    have hM_le_B : (maxAbs t : ℝ) ≤ B :=
      hle_C.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR0.le hR_lt.le (by positivity)) hC₁0.le)
    have hM_le_N : maxAbs t ≤ N := by exact_mod_cast hM_le_B.trans (Nat.le_ceil B)
    intro i _
    have hi : (t i).natAbs ≤ N := (natAbs_le_maxAbs t i).trans hM_le_N
    exact ⟨by omega, by omega⟩

/-- Given the lower bound $1 \le \mathrm{quality}(A(3))$, Browkin and Brzeziński's $3$-conjecture
(`NConjecture 3`) is equivalent to `TauCeti.AbcConjecture`. -/
theorem nConjecture_three_iff_abcConjecture_of_one_le
    (h : 1 ≤ quality (nConjectureTuples 3)) :
    NConjecture 3 ↔ AbcConjecture := by
  rw [nConjecture_def]
  have hnum : ((2 * 3 - 5 : ℕ) : ENNReal) = 1 := by norm_num
  rw [hnum, ← quality_nConjectureTuples_three_le_one_iff_abcConjecture]
  exact ⟨le_of_eq, fun hle ↦ le_antisymm hle h⟩

/-- Given the lower bound $1 \le \mathrm{quality}(A(3))$, Ramaekers's conjecture at $n = 3$
(`RamaekersConjecture 3`) is equivalent to `TauCeti.AbcConjecture`. -/
theorem ramaekersConjecture_three_iff_abcConjecture_of_one_le
    (h : 1 ≤ quality (nConjectureTuples 3)) :
    RamaekersConjecture 3 ↔ AbcConjecture := by
  rw [ramaekersConjecture_def, ← nConjectureTuples_three_eq_ramaekersTuples,
    ← quality_nConjectureTuples_three_le_one_iff_abcConjecture]
  exact ⟨le_of_eq, fun hle ↦ le_antisymm hle h⟩

end DiophantineQuality
