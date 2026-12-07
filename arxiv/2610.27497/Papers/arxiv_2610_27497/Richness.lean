module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chance Sanford, "On a Notion of Density
   Related to Restricted Diophantine Approximation", arXiv:2610.27497v1,
   https://arxiv.org/abs/2610.27497v1. Original paper copyright (c) 2026 Chance Sanford, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27497.LogarithmicBounds

/-!
# Richness of Diophantine Density

Formalizes Section 4 of *On a Notion of Density Related to Restricted Diophantine Approximation*
(`arXiv:2610.27497v1`, `main_generalized.tex`, lines 474–558),
constructing for every $x \in (0, 1)$ a subset $\mathcal{A}_x \subseteq \mathbb{N}^+$ with
Diophantine density $\delta(\mathcal{A}_x) = x$:

- **Prescribed-density construction**: defines the block sizes $N_k = \lfloor 2^{xk} \rfloor$
  (`prescribedSeqN`), step sizes $d_k = \lfloor 2^k / N_k \rfloor$ (`prescribedStep`),
  arithmetic-progression blocks $\mathcal{A}_{x,k} = \{d_k, 2d_k, \dots, N_k d_k\}$
  (`prescribedBlock`), and their union $\mathcal{A}_x = \bigcup_{k \ge 0} \mathcal{A}_{x,k}$
  (`prescribedDensitySet`).
- **Diophantine lower bound**: establishes $x \le \delta(\mathcal{A}_x)$ for $x \in (0, 1)$ by
  locating $2^k < q \le 2^{k+1}$ and applying Dirichlet's approximation theorem
  (`le_diophantineDensity_prescribedDensitySet`).
- **Counting upper bound and exact density (Theorem 6)**: proves $\mathcal{A}_x(n) = O(n^x)$ by
  splitting the finite active block sum at $L = \lfloor \log_2 n \rfloor$
  (`countingFn_prescribedDensitySet_isBigO`), deduces $\delta(\mathcal{A}_x) = x$
  (`diophantineDensity_prescribedDensitySet`), and concludes that Diophantine density is rich
  (`exists_diophantineDensity_eq`, `isRich_diophantineDensity`).
- **Concrete witness at $x = 1/2$ (Example 1)**: proves $\delta(\mathcal{A}_{1/2}) = 1/2$
  (`diophantineDensity_prescribedDensitySet_half`) together with explicit membership and
  non-membership witnesses on $\mathcal{A}_{1/2}$.

## Main declarations

- `Papers.arxiv_2610_27497.prescribedSeqN`, `Papers.arxiv_2610_27497.prescribedStep`,
  `Papers.arxiv_2610_27497.prescribedBlock`, `Papers.arxiv_2610_27497.prescribedDensitySet`:
  parameters, blocks, and union of the prescribed-density set $\mathcal{A}_x$.
- `Papers.arxiv_2610_27497.le_diophantineDensity_prescribedDensitySet`: lower bound
  $x \le \delta(\mathcal{A}_x)$.
- `Papers.arxiv_2610_27497.countingFn_prescribedDensitySet_isBigO`: asymptotic prefix bound
  $\mathcal{A}_x(n) = O(n^x)$.
- `Papers.arxiv_2610_27497.diophantineDensity_prescribedDensitySet`,
  `Papers.arxiv_2610_27497.exists_diophantineDensity_eq`,
  `Papers.arxiv_2610_27497.isRich_diophantineDensity`: exact density $\delta(\mathcal{A}_x) = x$
  and richness of `diophantineDensity`.
- `Papers.arxiv_2610_27497.diophantineDensity_prescribedDensitySet_half`,
  `Papers.arxiv_2610_27497.one_mem_prescribedDensitySet_half`,
  `Papers.arxiv_2610_27497.two_mem_prescribedDensitySet_half`,
  `Papers.arxiv_2610_27497.four_mem_prescribedDensitySet_half`,
  `Papers.arxiv_2610_27497.four_le_of_mem_prescribedBlock_half`,
  `Papers.arxiv_2610_27497.three_notMem_prescribedDensitySet_half`: concrete verification at
  $x = 1/2$.

## Source correspondence

- `main_generalized.tex` (Section 4, lines 474–558):
  - Construction in Theorem 6 (lines 480–491): `prescribedSeqN`, `prescribedStep`,
    `prescribedBlock`, `prescribedDensitySet`.
  - Theorem 6 (lines 476–551): `le_diophantineDensity_prescribedDensitySet`,
    `countingFn_prescribedDensitySet_isBigO`, `diophantineDensity_prescribedDensitySet`,
    `exists_diophantineDensity_eq`, `isRich_diophantineDensity`.
  - Example 1 ($x = 1/2$, lines 553–558): `diophantineDensity_prescribedDensitySet_half`,
    `one_mem_prescribedDensitySet_half`, `two_mem_prescribedDensitySet_half`,
    `four_mem_prescribedDensitySet_half`, `four_le_of_mem_prescribedBlock_half`,
    `three_notMem_prescribedDensitySet_half`.
-/

public section

open Asymptotics Filter PNat Set
open scoped Topology

namespace Papers.arxiv_2610_27497

/-! ### Prescribed-Density Construction -/

section Construction

/-- Block length $N_k := \lfloor 2^{xk} \rfloor$ in the prescribed-density construction. -/
@[expose]
noncomputable def prescribedSeqN (x : ℝ) (k : ℕ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ (x * (k : ℝ)))

/-- Definitional unfolding of `prescribedSeqN`. -/
theorem prescribedSeqN_def (x : ℝ) (k : ℕ) :
    prescribedSeqN x k = Nat.floor ((2 : ℝ) ^ (x * (k : ℝ))) :=
  rfl

/-- For $x \ge 0$ and every $k \in \mathbb{N}$, $1 \le N_k$. -/
theorem one_le_prescribedSeqN {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 1 ≤ prescribedSeqN x k := by
  rw [prescribedSeqN_def]
  refine Nat.le_floor ?_
  rw [Nat.cast_one]
  exact Real.one_le_rpow one_le_two (mul_nonneg hx (Nat.cast_nonneg k))

/-- Upper bound $N_k \le 2^{xk}$ for all $x \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem prescribedSeqN_le_rpow (x : ℝ) (k : ℕ) :
    (prescribedSeqN x k : ℝ) ≤ (2 : ℝ) ^ (x * (k : ℝ)) := by
  rw [prescribedSeqN_def]
  exact Nat.floor_le (Real.rpow_nonneg zero_le_two _)

/-- Step size $d_k := \lfloor 2^k / N_k \rfloor$ in the prescribed-density construction. -/
@[expose]
noncomputable def prescribedStep (x : ℝ) (k : ℕ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ k / (prescribedSeqN x k : ℝ))

/-- Definitional unfolding of `prescribedStep`. -/
theorem prescribedStep_def (x : ℝ) (k : ℕ) :
    prescribedStep x k = Nat.floor ((2 : ℝ) ^ k / (prescribedSeqN x k : ℝ)) :=
  rfl

/-- For $0 \le x \le 1$ and every $k \in \mathbb{N}$, $1 \le d_k$. -/
theorem one_le_prescribedStep {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 ≤ prescribedStep x k := by
  rw [prescribedStep_def]
  refine Nat.le_floor ?_
  rw [Nat.cast_one]
  have hN_pos : (0 : ℝ) < (prescribedSeqN x k : ℝ) := by
    exact_mod_cast one_le_prescribedSeqN hx0 k
  refine (one_le_div hN_pos).mpr ?_
  calc (prescribedSeqN x k : ℝ)
      ≤ (2 : ℝ) ^ (x * (k : ℝ)) := prescribedSeqN_le_rpow x k
    _ ≤ (2 : ℝ) ^ (1 * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_right hx1 (Nat.cast_nonneg k))
    _ = (2 : ℝ) ^ k := by rw [one_mul, Real.rpow_natCast]

/-- Product bound $N_k d_k \le 2^k$ for all $x \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem prescribedSeqN_mul_prescribedStep_le (x : ℝ) (k : ℕ) :
    prescribedSeqN x k * prescribedStep x k ≤ 2 ^ k := by
  rcases Nat.eq_zero_or_pos (prescribedSeqN x k) with h0 | hpos
  · simp [h0]
  · have hN_pos : (0 : ℝ) < (prescribedSeqN x k : ℝ) := by exact_mod_cast hpos
    have hd_le : (prescribedStep x k : ℝ) ≤ (2 : ℝ) ^ k / (prescribedSeqN x k : ℝ) := by
      rw [prescribedStep_def]
      exact Nat.floor_le (by positivity)
    have hmul : (prescribedSeqN x k : ℝ) * (prescribedStep x k : ℝ) ≤ (2 : ℝ) ^ k :=
      (le_div_iff₀' hN_pos).mp hd_le
    exact_mod_cast hmul

/-- Lower bound $\tfrac{1}{2} 2^{(1 - x) k} \le d_k$ for $0 \le x \le 1$ and $k \in \mathbb{N}$. -/
theorem half_rpow_le_prescribedStep {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 - x) * (k : ℝ)) ≤ (prescribedStep x k : ℝ) := by
  have hN_pos : (0 : ℝ) < (prescribedSeqN x k : ℝ) := by
    exact_mod_cast one_le_prescribedSeqN hx0 k
  have hd_one : (1 : ℝ) ≤ (prescribedStep x k : ℝ) := by
    exact_mod_cast one_le_prescribedStep hx0 hx1 k
  have hlt : (2 : ℝ) ^ k / (prescribedSeqN x k : ℝ) < (prescribedStep x k : ℝ) + 1 := by
    rw [prescribedStep_def]
    exact Nat.lt_floor_add_one _
  have hhalf_div : (1 / 2 : ℝ) * ((2 : ℝ) ^ k / (prescribedSeqN x k : ℝ)) ≤
      (prescribedStep x k : ℝ) := by
    linarith
  have hrpow_le : (2 : ℝ) ^ ((1 - x) * (k : ℝ)) ≤ (2 : ℝ) ^ k / (prescribedSeqN x k : ℝ) := by
    have hsplit : (2 : ℝ) ^ ((1 - x) * (k : ℝ)) = (2 : ℝ) ^ k / (2 : ℝ) ^ (x * (k : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_sub zero_lt_two]
      congr 1
      ring
    rw [hsplit]
    exact div_le_div_of_nonneg_left (by positivity) hN_pos (prescribedSeqN_le_rpow x k)
  exact (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)).trans hhalf_div

/-- The $k$-th arithmetic-progression block $\mathcal{A}_{x,k} := \{d_k, 2d_k, \dots,
N_k d_k\} \subseteq \mathbb{N}^+$. -/
@[expose]
def prescribedBlock (x : ℝ) (k : ℕ) : Set ℕ+ :=
  {v : ℕ+ | ∃ n : ℕ, 1 ≤ n ∧ n ≤ prescribedSeqN x k ∧ (v : ℕ) = n * prescribedStep x k}

/-- Definitional unfolding of `prescribedBlock`. -/
theorem prescribedBlock_def (x : ℝ) (k : ℕ) :
    prescribedBlock x k =
      {v : ℕ+ | ∃ n : ℕ, 1 ≤ n ∧ n ≤ prescribedSeqN x k ∧ (v : ℕ) = n * prescribedStep x k} :=
  rfl

/-- Membership characterization for `prescribedBlock`. -/
@[simp, grind =]
theorem mem_prescribedBlock {x : ℝ} {k : ℕ} {v : ℕ+} :
    v ∈ prescribedBlock x k ↔
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ prescribedSeqN x k ∧ (v : ℕ) = n * prescribedStep x k :=
  Iff.rfl

/-- Every block $\mathcal{A}_{x,k}$ is nonempty when $0 \le x \le 1$. -/
theorem prescribedBlock_nonempty {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (prescribedBlock x k).Nonempty := by
  refine ⟨⟨prescribedStep x k, one_le_prescribedStep hx0 hx1 k⟩, ?_⟩
  exact mem_prescribedBlock.mpr ⟨1, le_rfl, one_le_prescribedSeqN hx0 k, (one_mul _).symm⟩

/-- The prescribed-density set $\mathcal{A}_x := \bigcup_{k \ge 0} \mathcal{A}_{x,k} \subseteq
\mathbb{N}^+$. -/
@[expose]
def prescribedDensitySet (x : ℝ) : Set ℕ+ :=
  ⋃ k : ℕ, prescribedBlock x k

/-- Definitional unfolding of `prescribedDensitySet`. -/
theorem prescribedDensitySet_def (x : ℝ) :
    prescribedDensitySet x = ⋃ k : ℕ, prescribedBlock x k :=
  rfl

/-- Membership characterization for `prescribedDensitySet`. -/
@[simp, grind =]
theorem mem_prescribedDensitySet {x : ℝ} {v : ℕ+} :
    v ∈ prescribedDensitySet x ↔ ∃ k : ℕ, v ∈ prescribedBlock x k := by
  simp only [prescribedDensitySet_def, Set.mem_iUnion]

/-- The prescribed-density set $\mathcal{A}_x$ is nonempty when $0 \le x \le 1$. -/
theorem prescribedDensitySet_nonempty {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (prescribedDensitySet x).Nonempty := by
  obtain ⟨v, hv⟩ := prescribedBlock_nonempty hx0 hx1 0
  exact ⟨v, mem_prescribedDensitySet.mpr ⟨0, hv⟩⟩

end Construction

/-! ### Diophantine Lower Bound, Counting Upper Bound, and Richness -/

section RichnessTheorem

/-- Lower bound on Diophantine density: for $0 < x < 1$, $x \le \delta(\mathcal{A}_x)$. -/
theorem le_diophantineDensity_prescribedDensitySet {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x ≤ diophantineDensity (prescribedDensitySet x) := by
  refine le_diophantineDensity ?_
  refine ⟨(2 : ℝ) ^ x, 2, fun p q _ hq ↦ ?_⟩
  have hq2 : 2 ≤ (q : ℕ) := hq
  let k : ℕ := Nat.log 2 ((q : ℕ) - 1)
  have hpow_lt_q : 2 ^ k < (q : ℕ) := by
    have hle := Nat.pow_log_le_self 2 (by omega : (q : ℕ) - 1 ≠ 0)
    change 2 ^ k ≤ (q : ℕ) - 1 at hle
    omega
  have hq_le_pow : (q : ℕ) ≤ 2 ^ (k + 1) := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ((q : ℕ) - 1)
    change (q : ℕ) - 1 < 2 ^ (k + 1) at hlt
    omega
  let d : ℕ := prescribedStep x k
  have hd1 : 1 ≤ d := one_le_prescribedStep hx0.le hx1.le k
  have hN1 : 1 ≤ prescribedSeqN x k := one_le_prescribedSeqN hx0.le k
  obtain ⟨n, hn1, hnN, hdir⟩ :=
    dirichlet_distInt_nat (((d : ℝ) * (p : ℝ)) / ((q : ℕ) : ℝ)) hN1
  let v : ℕ+ := ⟨n * d, Nat.mul_pos hn1 hd1⟩
  have hv_mem : v ∈ prescribedDensitySet x :=
    mem_prescribedDensitySet.mpr ⟨k, mem_prescribedBlock.mpr ⟨n, hn1, hnN, rfl⟩⟩
  have hv_lt : (v : ℕ) < (q : ℕ) := by
    have hmul : n * d ≤ prescribedSeqN x k * d := Nat.mul_le_mul_right d hnN
    have hle : prescribedSeqN x k * d ≤ 2 ^ k := prescribedSeqN_mul_prescribedStep_le x k
    change n * d < (q : ℕ)
    omega
  have hq_pos : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  have hv_eq : (v : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ) =
      (n : ℝ) * (((d : ℝ) * (p : ℝ)) / ((q : ℕ) : ℝ)) := by
    change ((n * d : ℕ) : ℝ) * (p : ℝ) / ((q : ℕ) : ℝ) = _
    push_cast
    ring
  refine ⟨v, hv_mem, hv_lt, ?_⟩
  rw [hv_eq]
  have hinv_lt : ((prescribedSeqN x k : ℝ) + 1)⁻¹ ≤ (2 : ℝ) ^ (-(x * (k : ℝ))) := by
    have hrpow_pos : (0 : ℝ) < (2 : ℝ) ^ (x * (k : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hlt_floor : (2 : ℝ) ^ (x * (k : ℝ)) < (prescribedSeqN x k : ℝ) + 1 := by
      rw [prescribedSeqN_def]
      exact Nat.lt_floor_add_one _
    rw [Real.rpow_neg zero_le_two]
    exact (inv_strictAnti₀ hrpow_pos hlt_floor).le
  have hq_rpow : (2 : ℝ) ^ (-(x * (k : ℝ))) ≤ (2 : ℝ) ^ x * ((q : ℕ) : ℝ) ^ (-x) := by
    have hq_le_real : ((q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1 : ℕ) := by exact_mod_cast hq_le_pow
    have hrpow_q : (2 : ℝ) ^ (-(x * ((k : ℝ) + 1))) ≤ ((q : ℕ) : ℝ) ^ (-x) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hq_pos hq_le_real (neg_nonpos.mpr hx0.le)
      have h2 : ((2 : ℝ) ^ (k + 1 : ℕ)) ^ (-x) = (2 : ℝ) ^ (-(x * ((k : ℝ) + 1))) := by
        rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two]
        congr 1
        push_cast
        ring
      exact h2 ▸ h1
    have hmul := mul_le_mul_of_nonneg_left hrpow_q (Real.rpow_nonneg zero_le_two x)
    have hlhs : (2 : ℝ) ^ x * (2 : ℝ) ^ (-(x * ((k : ℝ) + 1))) = (2 : ℝ) ^ (-(x * (k : ℝ))) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1
      ring
    linarith
  exact hdir.trans (hinv_lt.trans hq_rpow)

private lemma countingFn_biUnion_le (B : ℕ → Set ℕ+) (s : Finset ℕ) (n : ℕ) :
    countingFn (⋃ k ∈ (s : Set ℕ), B k) n ≤ ∑ k ∈ s, countingFn (B k) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty,
      countingFn_empty, Finset.sum_empty, le_refl]
  | @insert a s has ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert has]
    exact (countingFn_union_le _ _ _).trans (Nat.add_le_add_left ih _)

private lemma countingFn_le_sum_of_inter_subset_biUnion {A : Set ℕ+} {B : ℕ → Set ℕ+}
    {s : Finset ℕ} {n : ℕ}
    (hsub : A ∩ {v : ℕ+ | (v : ℕ) < n} ⊆ ⋃ k ∈ (s : Set ℕ), B k) :
    countingFn A n ≤ ∑ k ∈ s, countingFn (B k) n := by
  have hsub' : A ∩ {v : ℕ+ | (v : ℕ) < n} ⊆
      (⋃ k ∈ (s : Set ℕ), B k) ∩ {v : ℕ+ | (v : ℕ) < n} :=
    fun v hv ↦ ⟨hsub hv, hv.2⟩
  have hle : countingFn A n ≤ countingFn (⋃ k ∈ (s : Set ℕ), B k) n := by
    rw [countingFn_def, countingFn_def]
    exact Set.ncard_le_ncard hsub' ((finite_setOf_val_lt n).subset Set.inter_subset_right)
  exact hle.trans (countingFn_biUnion_le B s n)

private lemma countingFn_prescribedBlock_le_seqN (x : ℝ) (k n : ℕ) :
    countingFn (prescribedBlock x k) n ≤ prescribedSeqN x k := by
  have himg : (PNat.val : ℕ+ → ℕ) '' (prescribedBlock x k ∩ {v : ℕ+ | (v : ℕ) < n}) ⊆
      (fun m : ℕ ↦ m * prescribedStep x k) '' (Finset.Icc 1 (prescribedSeqN x k) : Set ℕ) := by
    rintro y ⟨v, ⟨hv, _⟩, rfl⟩
    obtain ⟨m, hm1, hmN, hvm⟩ := mem_prescribedBlock.mp hv
    exact ⟨m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm1, hmN⟩), hvm.symm⟩
  have hfin : ((fun m : ℕ ↦ m * prescribedStep x k) ''
      (Finset.Icc 1 (prescribedSeqN x k) : Set ℕ)).Finite :=
    (Finset.finite_toSet _).image _
  rw [countingFn_def, ← Set.ncard_image_of_injective _ PNat.coe_injective]
  calc ((PNat.val : ℕ+ → ℕ) '' (prescribedBlock x k ∩ {v : ℕ+ | (v : ℕ) < n})).ncard
      ≤ ((fun m : ℕ ↦ m * prescribedStep x k) ''
          (Finset.Icc 1 (prescribedSeqN x k) : Set ℕ)).ncard :=
        Set.ncard_le_ncard himg hfin
    _ ≤ (Finset.Icc 1 (prescribedSeqN x k) : Set ℕ).ncard := Set.ncard_image_le
    _ = (Finset.Icc 1 (prescribedSeqN x k)).card := Set.ncard_coe_finset _
    _ = prescribedSeqN x k := by rw [Nat.card_Icc]; omega

private lemma countingFn_prescribedBlock_le_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (k n : ℕ) :
    countingFn (prescribedBlock x k) n ≤ n / prescribedStep x k := by
  let d : ℕ := prescribedStep x k
  have hd1 : 1 ≤ d := one_le_prescribedStep hx0 hx1 k
  have himg : (PNat.val : ℕ+ → ℕ) '' (prescribedBlock x k ∩ {v : ℕ+ | (v : ℕ) < n}) ⊆
      (fun m : ℕ ↦ m * d) '' (Finset.Icc 1 (n / d) : Set ℕ) := by
    rintro y ⟨v, ⟨hv, hvn⟩, rfl⟩
    obtain ⟨m, hm1, _, hvm⟩ := mem_prescribedBlock.mp hv
    have hvn' : (v : ℕ) < n := hvn
    have hm_le : m ≤ n / d := (Nat.le_div_iff_mul_le hd1).mpr (by rw [← hvm]; omega)
    exact ⟨m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm1, hm_le⟩), hvm.symm⟩
  have hfin : ((fun m : ℕ ↦ m * d) '' (Finset.Icc 1 (n / d) : Set ℕ)).Finite :=
    (Finset.finite_toSet _).image _
  rw [countingFn_def, ← Set.ncard_image_of_injective _ PNat.coe_injective]
  calc ((PNat.val : ℕ+ → ℕ) '' (prescribedBlock x k ∩ {v : ℕ+ | (v : ℕ) < n})).ncard
      ≤ ((fun m : ℕ ↦ m * d) '' (Finset.Icc 1 (n / d) : Set ℕ)).ncard :=
        Set.ncard_le_ncard himg hfin
    _ ≤ (Finset.Icc 1 (n / d) : Set ℕ).ncard := Set.ncard_image_le
    _ = (Finset.Icc 1 (n / d)).card := Set.ncard_coe_finset _
    _ = n / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_prescribedBlock_range_le {x : ℝ} (hx0 : 0 < x) (n L : ℕ) (hpow : 2 ^ L ≤ n) :
    (∑ k ∈ Finset.range (L + 1), (countingFn (prescribedBlock x k) n : ℝ)) ≤
      ((2 : ℝ) ^ x / ((2 : ℝ) ^ x - 1)) * (n : ℝ) ^ x := by
  let r₁ : ℝ := (2 : ℝ) ^ x
  have hr₁_gt : 1 < r₁ := Real.one_lt_rpow one_lt_two hx0
  have hr₁_sub_pos : 0 < r₁ - 1 := sub_pos.mpr hr₁_gt
  have hr₁_ne : r₁ ≠ 1 := hr₁_gt.ne'
  have hterm : ∀ k ∈ Finset.range (L + 1),
      (countingFn (prescribedBlock x k) n : ℝ) ≤ r₁ ^ k := by
    intro k _
    have hc : (countingFn (prescribedBlock x k) n : ℝ) ≤ (prescribedSeqN x k : ℝ) := by
      exact_mod_cast countingFn_prescribedBlock_le_seqN x k n
    have hrpow : (2 : ℝ) ^ (x * (k : ℝ)) = r₁ ^ k := by
      dsimp only [r₁]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ x) k, ← Real.rpow_mul zero_le_two]
    exact hc.trans ((prescribedSeqN_le_rpow x k).trans_eq hrpow)
  have hr₁_L : r₁ ^ L ≤ (n : ℝ) ^ x := by
    have hpow_real : ((2 ^ L : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpow
    have heq : r₁ ^ L = ((2 ^ L : ℕ) : ℝ) ^ x := by
      dsimp only [r₁]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ x) L,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul zero_le_two,
        mul_comm]
    rw [heq]
    exact Real.rpow_le_rpow (by positivity) hpow_real hx0.le
  calc ∑ k ∈ Finset.range (L + 1), (countingFn (prescribedBlock x k) n : ℝ)
      ≤ ∑ k ∈ Finset.range (L + 1), r₁ ^ k := Finset.sum_le_sum hterm
    _ = (r₁ ^ (L + 1) - 1) / (r₁ - 1) := geom_sum_eq hr₁_ne (L + 1)
    _ ≤ r₁ ^ (L + 1) / (r₁ - 1) := by
        exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hr₁_sub_pos.le
    _ = (r₁ / (r₁ - 1)) * r₁ ^ L := by rw [pow_succ']; ring
    _ ≤ (r₁ / (r₁ - 1)) * (n : ℝ) ^ x :=
        mul_le_mul_of_nonneg_left hr₁_L (div_nonneg (by positivity) hr₁_sub_pos.le)

private lemma sum_prescribedBlock_Ico_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {n L M : ℕ}
    (hn1 : 1 ≤ n) (hn_lt : n < 2 ^ (L + 1)) :
    (∑ k ∈ Finset.Ico (L + 1) M, (countingFn (prescribedBlock x k) n : ℝ)) ≤
      (2 / (1 - (2 : ℝ) ^ (-(1 - x)))) * (n : ℝ) ^ x := by
  let r₂ : ℝ := (2 : ℝ) ^ (-(1 - x))
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hr₂_lt : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_iff_pos.mpr h1mx)
  have hr₂_sub_pos : 0 < 1 - r₂ := sub_pos.mpr hr₂_lt
  have hr₂_ne : r₂ ≠ 1 := hr₂_lt.ne
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hterm : ∀ k ∈ Finset.Ico (L + 1) M,
      (countingFn (prescribedBlock x k) n : ℝ) ≤ 2 * (n : ℝ) * r₂ ^ k := by
    intro k _
    have hc : (countingFn (prescribedBlock x k) n : ℝ) ≤ ((n / prescribedStep x k : ℕ) : ℝ) := by
      exact_mod_cast countingFn_prescribedBlock_le_div hx0.le hx1.le k n
    have hdiv : ((n / prescribedStep x k : ℕ) : ℝ) ≤ (n : ℝ) / (prescribedStep x k : ℝ) :=
      Nat.cast_div_le
    have hstep := half_rpow_le_prescribedStep hx0.le hx1.le k
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 - x) * (k : ℝ)) := by positivity
    have hdiv2 : (n : ℝ) / (prescribedStep x k : ℝ) ≤
        (n : ℝ) / ((1 / 2 : ℝ) * (2 : ℝ) ^ ((1 - x) * (k : ℝ))) :=
      div_le_div_of_nonneg_left hn_pos.le hhalf_pos hstep
    have heq : (n : ℝ) / ((1 / 2 : ℝ) * (2 : ℝ) ^ ((1 - x) * (k : ℝ))) = 2 * (n : ℝ) * r₂ ^ k := by
      dsimp only [r₂]
      rw [div_eq_mul_inv, mul_inv, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num,
        ← Real.rpow_neg zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - x))) k,
        ← Real.rpow_mul zero_le_two, ← neg_mul]
      ring
    exact hc.trans (hdiv.trans (hdiv2.trans_eq heq))
  have hr₂_pow : r₂ ^ (L + 1) ≤ (n : ℝ) ^ (-(1 - x)) := by
    have hn_le_real : (n : ℝ) ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast hn_lt.le
    have heq : r₂ ^ (L + 1) = ((2 ^ (L + 1) : ℕ) : ℝ) ^ (-(1 - x)) := by
      dsimp only [r₂]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - x))) (L + 1),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) (L + 1),
        ← Real.rpow_mul zero_le_two, mul_comm]
    rw [heq]
    exact Real.rpow_le_rpow_of_nonpos hn_pos hn_le_real (neg_nonpos.mpr h1mx.le)
  have hgeom_le : ∑ j ∈ Finset.range (M - (L + 1)), r₂ ^ j ≤ 1 / (1 - r₂) := by
    rw [geom_sum_eq hr₂_ne, show (r₂ ^ (M - (L + 1)) - 1) / (r₂ - 1) =
        (1 - r₂ ^ (M - (L + 1))) / (1 - r₂) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr₂_pos.le _)) hr₂_sub_pos.le
  have hsum_Ico : ∑ k ∈ Finset.Ico (L + 1) M, 2 * (n : ℝ) * r₂ ^ k =
      2 * (n : ℝ) * (r₂ ^ (L + 1) * ∑ j ∈ Finset.range (M - (L + 1)), r₂ ^ j) := by
    rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    congr 1
    calc ∑ j ∈ Finset.range (M - (L + 1)), r₂ ^ (L + 1 + j)
        = ∑ j ∈ Finset.range (M - (L + 1)), r₂ ^ (L + 1) * r₂ ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ pow_add r₂ (L + 1) j
      _ = r₂ ^ (L + 1) * ∑ j ∈ Finset.range (M - (L + 1)), r₂ ^ j := (Finset.mul_sum _ _ _).symm
  have hn_rpow : (n : ℝ) * (n : ℝ) ^ (-(1 - x)) = (n : ℝ) ^ x := by
    calc (n : ℝ) * (n : ℝ) ^ (-(1 - x))
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - x)) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + -(1 - x)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ x := by ring_nf
  calc ∑ k ∈ Finset.Ico (L + 1) M, (countingFn (prescribedBlock x k) n : ℝ)
      ≤ ∑ k ∈ Finset.Ico (L + 1) M, 2 * (n : ℝ) * r₂ ^ k := Finset.sum_le_sum hterm
    _ = 2 * (n : ℝ) * (r₂ ^ (L + 1) * ∑ j ∈ Finset.range (M - (L + 1)), r₂ ^ j) := hsum_Ico
    _ ≤ 2 * (n : ℝ) * ((n : ℝ) ^ (-(1 - x)) * (1 / (1 - r₂))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hr₂_pow hgeom_le ?_ ?_) (by positivity)
        · exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr₂_pos.le _
        · exact Real.rpow_nonneg hn_pos.le _
    _ = (2 / (1 - r₂)) * ((n : ℝ) * (n : ℝ) ^ (-(1 - x))) := by ring
    _ = (2 / (1 - (2 : ℝ) ^ (-(1 - x)))) * (n : ℝ) ^ x := by rw [hn_rpow]

/-- Prefix counting bound: for $0 < x < 1$, $\mathcal{A}_x(n) = O(n^x)$ as $n \to \infty$. -/
theorem countingFn_prescribedDensitySet_isBigO {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (fun n : ℕ ↦ (countingFn (prescribedDensitySet x) n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ x := by
  let C : ℝ := (2 : ℝ) ^ x / ((2 : ℝ) ^ x - 1) + 2 / (1 - (2 : ℝ) ^ (-(1 - x)))
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hbase_gt : 1 < (2 : ℝ) ^ (1 - x) := Real.one_lt_rpow one_lt_two h1mx
  have hgrow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 - x) * (k : ℝ))) atTop atTop := by
    have hp : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (1 - x)) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hbase_gt
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 - x) * (k : ℝ))) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * ((2 : ℝ) ^ (1 - x)) ^ k := by
      ext k
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - x)) k, ← Real.rpow_mul zero_le_two]
    rw [heq]
    exact hp.const_mul_atTop (by norm_num)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le x)]
  let L : ℕ := Nat.log 2 n
  have hpow_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hgrow.eventually_ge_atTop (n : ℝ))
  let M : ℕ := max (L + 1) M₀
  have hLM : L + 1 ≤ M := le_max_left (L + 1) M₀
  have hsub : prescribedDensitySet x ∩ {v : ℕ+ | (v : ℕ) < n} ⊆
      ⋃ k ∈ (Finset.range M : Set ℕ), prescribedBlock x k := by
    rintro v ⟨hv, hvn⟩
    obtain ⟨k, hvk⟩ := mem_prescribedDensitySet.mp hv
    have hk_lt : k < M := by
      by_contra! hk_ge
      have hge_M₀ : M₀ ≤ k := (le_max_right (L + 1) M₀).trans hk_ge
      have hstep_real : (n : ℝ) ≤ (prescribedStep x k : ℝ) :=
        (hM₀ k hge_M₀).trans (half_rpow_le_prescribedStep hx0.le hx1.le k)
      have hstep_nat : n ≤ prescribedStep x k := by exact_mod_cast hstep_real
      obtain ⟨m, hm1, _, hvm⟩ := mem_prescribedBlock.mp hvk
      have hm_le : prescribedStep x k ≤ (v : ℕ) := by
        rw [hvm]
        exact Nat.le_mul_of_pos_left _ hm1
      have hvn' : (v : ℕ) < n := hvn
      omega
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt), hvk⟩
  have hcount_le : (countingFn (prescribedDensitySet x) n : ℝ) ≤
      ∑ k ∈ Finset.range M, (countingFn (prescribedBlock x k) n : ℝ) := by
    exact_mod_cast countingFn_le_sum_of_inter_subset_biUnion hsub
  have hsplit : ∑ k ∈ Finset.range M, (countingFn (prescribedBlock x k) n : ℝ) =
      (∑ k ∈ Finset.range (L + 1), (countingFn (prescribedBlock x k) n : ℝ)) +
        ∑ k ∈ Finset.Ico (L + 1) M, (countingFn (prescribedBlock x k) n : ℝ) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.sum_Ico_consecutive _ (Nat.zero_le (L + 1)) hLM]
  have hsum1 := sum_prescribedBlock_range_le hx0 n L hpow_le
  have hsum2 := sum_prescribedBlock_Ico_le hx0 hx1 hn1 (M := M) hn_lt
  calc (countingFn (prescribedDensitySet x) n : ℝ)
      ≤ (∑ k ∈ Finset.range (L + 1), (countingFn (prescribedBlock x k) n : ℝ)) +
          ∑ k ∈ Finset.Ico (L + 1) M, (countingFn (prescribedBlock x k) n : ℝ) :=
        hcount_le.trans_eq hsplit
    _ ≤ ((2 : ℝ) ^ x / ((2 : ℝ) ^ x - 1)) * (n : ℝ) ^ x +
          (2 / (1 - (2 : ℝ) ^ (-(1 - x)))) * (n : ℝ) ^ x := add_le_add hsum1 hsum2
    _ = C * (n : ℝ) ^ x := by dsimp only [C]; ring

/-- **Theorem 6**: for every $x \in (0, 1)$, the constructed set
$\mathcal{A}_x$ has Diophantine density $\delta(\mathcal{A}_x) = x$. -/
theorem diophantineDensity_prescribedDensitySet {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    diophantineDensity (prescribedDensitySet x) = x := by
  refine le_antisymm ?_ (le_diophantineDensity_prescribedDensitySet hx0 hx1)
  calc diophantineDensity (prescribedDensitySet x)
      ≤ lowerLogDensity (prescribedDensitySet x) :=
        diophantineDensity_le_lowerLogDensity (prescribedDensitySet_nonempty hx0.le hx1.le)
    _ ≤ upperLogDensity (prescribedDensitySet x) :=
        lowerLogDensity_le_upperLogDensity (prescribedDensitySet x)
    _ ≤ x :=
        upperLogDensity_le_of_isBigO_rpow hx0.le (countingFn_prescribedDensitySet_isBigO hx0 hx1)

/-- For every $x \in (0, 1)$, there exists a subset $\mathcal{A} \subseteq \mathbb{N}^+$ with
Diophantine density $\delta(\mathcal{A}) = x$. -/
theorem exists_diophantineDensity_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ A : Set ℕ+, diophantineDensity A = x :=
  ⟨prescribedDensitySet x, diophantineDensity_prescribedDensitySet hx0 hx1⟩

/-- Diophantine density is rich: every $x \in [0, 1]$ is attained as $\delta(\mathcal{A}) = x$
for some $\mathcal{A} \subseteq \mathbb{N}^+$. -/
theorem isRich_diophantineDensity : IsRich diophantineDensity where
  exists_eq {x} hx0 hx1 := by
    rcases eq_or_lt_of_le hx0 with rfl | hx0_pos
    · exact ⟨∅, diophantineDensity_empty⟩
    · rcases eq_or_lt_of_le hx1 with rfl | hx1_lt
      · exact ⟨Set.univ, diophantineDensity_univ⟩
      · exact exists_diophantineDensity_eq hx0_pos hx1_lt

end RichnessTheorem

/-! ### Concrete Example at $x = 1/2$ -/

section HalfExample

/-- At $x = 1/2$, the prescribed-density set $\mathcal{A}_{1/2}$ has Diophantine density
$\delta(\mathcal{A}_{1/2}) = 1/2$. -/
theorem diophantineDensity_prescribedDensitySet_half :
    diophantineDensity (prescribedDensitySet (1 / 2)) = 1 / 2 :=
  diophantineDensity_prescribedDensitySet (by norm_num) (by norm_num)

private lemma prescribedSeqN_half_of_sq_le {k a : ℕ} (h1 : a ^ 2 ≤ 2 ^ k)
    (h2 : 2 ^ k < (a + 1) ^ 2) : prescribedSeqN (1 / 2) k = a := by
  rw [prescribedSeqN_def]
  let y : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ))
  have hy_nonneg : 0 ≤ y := Real.rpow_nonneg zero_le_two _
  have hy_sq : y ^ 2 = ((2 ^ k : ℕ) : ℝ) := by
    dsimp only [y]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ))) 2, ← Real.rpow_mul zero_le_two,
      show (1 / 2 : ℝ) * (k : ℝ) * ((2 : ℕ) : ℝ) = (k : ℝ) by norm_num; ring,
      Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have h1_real : (a : ℝ) ^ 2 ≤ y ^ 2 := by
    rw [hy_sq]
    exact_mod_cast h1
  have h2_real : y ^ 2 < ((a : ℝ) + 1) ^ 2 := by
    rw [hy_sq]
    exact_mod_cast h2
  have ha_le : (a : ℝ) ≤ y := by nlinarith
  have hy_lt : y < (a : ℝ) + 1 := by nlinarith
  exact (Nat.floor_eq_iff hy_nonneg).mpr ⟨ha_le, hy_lt⟩

private lemma prescribedStep_half_of_seqN_eq {k a : ℕ} (hN : prescribedSeqN (1 / 2) k = a) :
    prescribedStep (1 / 2) k = 2 ^ k / a := by
  rw [prescribedStep_def, hN, show ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) by norm_cast]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have h1 : ((2 ^ k / a : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) / (a : ℝ) := by
      refine (le_div_iff₀ ha_pos).mpr ?_
      exact_mod_cast Nat.div_mul_le_self (2 ^ k) a
    have h2 : ((2 ^ k : ℕ) : ℝ) / (a : ℝ) < ((2 ^ k / a : ℕ) : ℝ) + 1 := by
      refine (div_lt_iff₀ ha_pos).mpr ?_
      have hlt : 2 ^ k < (2 ^ k / a + 1) * a := by
        rw [add_mul, one_mul, mul_comm]
        exact Nat.lt_mul_div_succ (2 ^ k) ha
      exact_mod_cast hlt
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨h1, h2⟩

/-- Witness $1 \in \mathcal{A}_{1/2}$ (from block $k = 0$, $N_0 = 1$, $d_0 = 1$). -/
theorem one_mem_prescribedDensitySet_half : (1 : ℕ+) ∈ prescribedDensitySet (1 / 2) := by
  have hN : prescribedSeqN (1 / 2) 0 = 1 :=
    prescribedSeqN_half_of_sq_le (by norm_num) (by norm_num)
  have hd : prescribedStep (1 / 2) 0 = 1 := by
    rw [prescribedStep_half_of_seqN_eq hN]; norm_num
  exact mem_prescribedDensitySet.mpr ⟨0, mem_prescribedBlock.mpr ⟨1, le_rfl, by omega, by
    rw [hd]; norm_num⟩⟩

/-- Witness $2 \in \mathcal{A}_{1/2}$ (from block $k = 1$, $N_1 = 1$, $d_1 = 2$). -/
theorem two_mem_prescribedDensitySet_half : (2 : ℕ+) ∈ prescribedDensitySet (1 / 2) := by
  have hN : prescribedSeqN (1 / 2) 1 = 1 :=
    prescribedSeqN_half_of_sq_le (by norm_num) (by norm_num)
  have hd : prescribedStep (1 / 2) 1 = 2 := by
    rw [prescribedStep_half_of_seqN_eq hN]; norm_num
  exact mem_prescribedDensitySet.mpr ⟨1, mem_prescribedBlock.mpr ⟨1, le_rfl, by omega, by
    rw [hd]; norm_num⟩⟩

/-- Witness $4 \in \mathcal{A}_{1/2}$ (from block $k = 2$, $N_2 = 2$, $d_2 = 2$). -/
theorem four_mem_prescribedDensitySet_half : (4 : ℕ+) ∈ prescribedDensitySet (1 / 2) := by
  have hN : prescribedSeqN (1 / 2) 2 = 2 :=
    prescribedSeqN_half_of_sq_le (by norm_num) (by norm_num)
  have hd : prescribedStep (1 / 2) 2 = 2 := by
    rw [prescribedStep_half_of_seqN_eq hN]; norm_num
  refine mem_prescribedDensitySet.mpr ⟨2, mem_prescribedBlock.mpr ⟨2, by omega, by omega, ?_⟩⟩
  rw [hd]; norm_num

/-- For every $k \ge 3$, every element of the block $\mathcal{A}_{1/2, k}$ is at least $4$. -/
theorem four_le_of_mem_prescribedBlock_half {k : ℕ} (hk : 3 ≤ k) {v : ℕ+}
    (hv : v ∈ prescribedBlock (1 / 2) k) : 4 ≤ (v : ℕ) := by
  have hd_ge : 4 ≤ prescribedStep (1 / 2) k := by
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with rfl | rfl | rfl | hk6
    · have hN : prescribedSeqN (1 / 2) 3 = 2 :=
        prescribedSeqN_half_of_sq_le (by norm_num) (by norm_num)
      rw [prescribedStep_half_of_seqN_eq hN]; norm_num
    · have hN : prescribedSeqN (1 / 2) 4 = 4 :=
        prescribedSeqN_half_of_sq_le (by norm_num) (by norm_num)
      rw [prescribedStep_half_of_seqN_eq hN]; norm_num
    · have hN : prescribedSeqN (1 / 2) 5 = 5 :=
        prescribedSeqN_half_of_sq_le (by norm_num) (by norm_num)
      rw [prescribedStep_half_of_seqN_eq hN]; norm_num
    · have hhalf := half_rpow_le_prescribedStep (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) k
      have hexp : (3 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * (k : ℝ) := by
        have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
        linarith
      have hrpow : (8 : ℝ) ≤ (2 : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (k : ℝ)) := by
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (k : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      have hreal : (4 : ℝ) ≤ (prescribedStep (1 / 2) k : ℝ) := by linarith
      exact_mod_cast hreal
  obtain ⟨n, hn1, _, hvn⟩ := mem_prescribedBlock.mp hv
  rw [hvn]
  exact hd_ge.trans (Nat.le_mul_of_pos_left _ hn1)

/-- Negative witness $3 \notin \mathcal{A}_{1/2}$: blocks $k = 0, 1, 2$ equal $\{1\}, \{2\},
\{2, 4\}$ while all blocks $k \ge 3$ contain only integers $\ge 4$. -/
theorem three_notMem_prescribedDensitySet_half : (3 : ℕ+) ∉ prescribedDensitySet (1 / 2) := by
  intro hmem
  obtain ⟨k, hvk⟩ := mem_prescribedDensitySet.mp hmem
  rcases lt_or_ge k 3 with hk3 | hk3
  · obtain ⟨n, hn1, hnN, hvn⟩ := mem_prescribedBlock.mp hvk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · have hN : prescribedSeqN (1 / 2) 0 = 1 :=
        prescribedSeqN_half_of_sq_le (by norm_num) (by norm_num)
      have hd : prescribedStep (1 / 2) 0 = 1 := by
        rw [prescribedStep_half_of_seqN_eq hN]; norm_num
      rw [hN] at hnN
      rw [hd] at hvn
      change 3 = n * 1 at hvn
      omega
    · have hN : prescribedSeqN (1 / 2) 1 = 1 :=
        prescribedSeqN_half_of_sq_le (by norm_num) (by norm_num)
      have hd : prescribedStep (1 / 2) 1 = 2 := by
        rw [prescribedStep_half_of_seqN_eq hN]; norm_num
      rw [hN] at hnN
      rw [hd] at hvn
      change 3 = n * 2 at hvn
      omega
    · have hN : prescribedSeqN (1 / 2) 2 = 2 :=
        prescribedSeqN_half_of_sq_le (by norm_num) (by norm_num)
      have hd : prescribedStep (1 / 2) 2 = 2 := by
        rw [prescribedStep_half_of_seqN_eq hN]; norm_num
      rw [hN] at hnN
      rw [hd] at hvn
      change 3 = n * 2 at hvn
      omega
  · have h4 := four_le_of_mem_prescribedBlock_half hk3 hvk
    change 4 ≤ 3 at h4
    omega

end HalfExample

end Papers.arxiv_2610_27497
