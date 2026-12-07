module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2609_25457.Constants

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Total Allocation Weight and Uniform Large-Prime Allocation Bounds

Formalizes the total allocation weight $Z_{s,K}(L)$, the ordered-prime-tuple correspondence,
the canonical first-$K$-primes-above-$L$ sequence, and the uniform-in-$s$ upper and lower bounds
for $-\log Z_{s,K}(L)$ around $\Phi_s(K)$ from Section 4.1 of Francesco Cellarosi,
*Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- **Canonical prime sequence above a cutoff**: `setOf_prime_gt_infinite`, `nthPrimeAbove`,
  `coe_nthPrimeAbove`, `lt_nthPrimeAbove`, `nthPrimeAbove_strictMono`,
  `nthPrimeAbove_eq_nth_prime`, `nthPrimeAbove_le_nth_prime`, `firstKPrimesAbove`,
  `firstKPrimesAbove_def`, `firstKPrimesAbove_strictMono`, `lt_firstKPrimesAbove`,
  `firstKPrimesAbove_le_nth_prime`.
- **Total allocation weight**: `totalAllocWeight`, `totalAllocWeight_def`,
  `totalAllocWeight_summable`, `totalAllocWeight_eq_tsum_strictMono`,
  `mul_prod_le_totalAllocWeight`, `firstKPrimesAbove_mul_prod_le_totalAllocWeight`,
  `totalAllocWeight_pos`.
- **Uniform allocation bounds**: `exists_neg_log_totalAllocWeight_ge`,
  `exists_neg_log_firstKPrimesAbove_le`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{eq:allocation-Z}` (lines 1518–1521): `totalAllocWeight`, `totalAllocWeight_summable`,
  `totalAllocWeight_eq_tsum_strictMono`, `mul_prod_le_totalAllocWeight`, `totalAllocWeight_pos`,
  `nthPrimeAbove`, `firstKPrimesAbove`.
- `\label{prop:allocation}` (`\label{eq:allocation-asymptotic}`,
  lines 1530–1653): `exists_neg_log_totalAllocWeight_ge`,
  `exists_neg_log_firstKPrimesAbove_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25457

open Filter Finset

/-! ### Canonical sequence of primes exceeding a cutoff -/

section PrimeSequence

/-- For every real cutoff `L`, the set of primes strictly exceeding `L` is infinite. -/
theorem setOf_prime_gt_infinite (L : ℝ) : {p : ℕ | p.Prime ∧ L < (p : ℝ)}.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr fun n ↦ ?_
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (n + 1) (Nat.ceil L + 1))
  refine ⟨p, ⟨hp, ?_⟩, by omega⟩
  have h1 : ((Nat.ceil L : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast (le_max_right _ _).trans hp_ge
  linarith [Nat.le_ceil L]

private lemma prime_and_gt_iff_prime_and_floor_lt (L : ℝ) {p : ℕ} :
    (p.Prime ∧ L < (p : ℝ)) ↔ (p.Prime ∧ ⌊L⌋₊ < p) := by
  refine and_congr_right fun hp ↦ ?_
  rcases le_or_gt 0 L with hL | hL
  · exact (Nat.floor_lt hL).symm
  · rw [Nat.floor_of_nonpos hL.le]
    exact ⟨fun _ ↦ hp.pos, fun _ ↦ lt_of_lt_of_le hL (Nat.cast_nonneg p)⟩

/-- The `i`-th prime (`0`-indexed) strictly exceeding `L`. -/
noncomputable def nthPrimeAbove (L : ℝ) (i : ℕ) : Nat.Primes :=
  ⟨Nat.nth (fun p : ℕ ↦ p.Prime ∧ L < (p : ℝ)) i,
    (Nat.nth_mem_of_infinite (setOf_prime_gt_infinite L) i).1⟩

theorem coe_nthPrimeAbove (L : ℝ) (i : ℕ) :
    (nthPrimeAbove L i : ℕ) = Nat.nth (fun p : ℕ ↦ p.Prime ∧ L < (p : ℝ)) i := rfl

theorem lt_nthPrimeAbove (L : ℝ) (i : ℕ) : L < ((nthPrimeAbove L i : ℕ) : ℝ) :=
  (Nat.nth_mem_of_infinite (setOf_prime_gt_infinite L) i).2

theorem nthPrimeAbove_strictMono (L : ℝ) : StrictMono (fun i ↦ (nthPrimeAbove L i : ℕ)) :=
  fun _ _ hab ↦ Nat.nth_strictMono (setOf_prime_gt_infinite L) hab

private lemma count_prime_le_iff_le_nth {n k : ℕ} :
    Nat.count Nat.Prime n ≤ k ↔ n ≤ Nat.nth Nat.Prime k := by
  refine ⟨fun h ↦ by_contra fun hlt ↦ ?_, Nat.le_nth_of_count_le⟩
  have h1 : k + 1 ≤ Nat.count Nat.Prime n := by
    rw [← Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime k]
    exact Nat.count_monotone Nat.Prime (not_le.mp hlt)
  omega

/-- The `0`-indexed `i`-th prime above `L` equals the `(⌊L⌋₊.primeCounting + i)`-th prime. -/
theorem nthPrimeAbove_eq_nth_prime (L : ℝ) (i : ℕ) :
    (nthPrimeAbove L i : ℕ) = Nat.nth Nat.Prime (⌊L⌋₊.primeCounting + i) := by
  let P : ℕ → Prop := fun p ↦ p.Prime ∧ L < (p : ℝ)
  let f : ℕ → ℕ := fun k ↦ Nat.nth Nat.Prime (⌊L⌋₊.primeCounting + k)
  have hInf : (Set.ofPred P).Infinite := setOf_prime_gt_infinite L
  have hmaps : Set.MapsTo f Set.univ (Set.ofPred P) := fun k _ ↦
    (prime_and_gt_iff_prime_and_floor_lt L).mpr ⟨Nat.prime_nth_prime _, Nat.add_one_le_iff.mp
      (count_prime_le_iff_le_nth.mp (Nat.le_add_right ⌊L⌋₊.primeCounting k))⟩
  have hsurj : Set.SurjOn f Set.univ (Set.ofPred P) := fun p hp ↦ by
    have hpf : p.Prime ∧ ⌊L⌋₊ < p := (prime_and_gt_iff_prime_and_floor_lt L).mp hp
    have hcnt : ⌊L⌋₊.primeCounting ≤ Nat.count Nat.Prime p := Nat.count_monotone Nat.Prime hpf.2
    refine ⟨Nat.count Nat.Prime p - ⌊L⌋₊.primeCounting, Set.mem_univ _, ?_⟩
    dsimp only [f]; rw [Nat.add_sub_cancel' hcnt, Nat.nth_count hpf.1]
  have hmono : StrictMono f := fun _ _ hab ↦
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_left hab _)
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f
    (fun p hp ↦ by obtain ⟨k, _, hk⟩ := hsurj hp; exact ⟨k, fun hf ↦ absurd hf hInf, hk⟩)
    (fun k _ ↦ hmaps (Set.mem_univ k)) (fun _ _ _ _ hab ↦ hmono hab)
    (fun hf ↦ absurd hf hInf)).symm

theorem nthPrimeAbove_le_nth_prime (L : ℝ) (i : ℕ) :
    (nthPrimeAbove L i : ℕ) ≤ Nat.nth Nat.Prime (⌊L⌋₊.primeCounting + i) :=
  (nthPrimeAbove_eq_nth_prime L i).le

/-- The first `K` primes strictly exceeding `L`, in increasing order. -/
noncomputable def firstKPrimesAbove (L : ℝ) (K : ℕ) (i : Fin K) : Nat.Primes :=
  nthPrimeAbove L i

theorem firstKPrimesAbove_def (L : ℝ) (K : ℕ) (i : Fin K) :
    firstKPrimesAbove L K i = nthPrimeAbove L i := rfl

theorem firstKPrimesAbove_strictMono (L : ℝ) (K : ℕ) :
    StrictMono (fun i ↦ (firstKPrimesAbove L K i : ℕ)) :=
  fun _ _ hab ↦ nthPrimeAbove_strictMono L hab

theorem lt_firstKPrimesAbove (L : ℝ) (K : ℕ) (i : Fin K) :
    L < ((firstKPrimesAbove L K i : ℕ) : ℝ) := lt_nthPrimeAbove L i

theorem firstKPrimesAbove_le_nth_prime (L : ℝ) (K : ℕ) (i : Fin K) :
    (firstKPrimesAbove L K i : ℕ) ≤ Nat.nth Nat.Prime (⌊L⌋₊.primeCounting + i) :=
  nthPrimeAbove_le_nth_prime L i

end PrimeSequence

/-! ### Total allocation weight $Z_{s,K}(L)$ -/

section TotalAllocWeight

/-- Total allocation weight
$Z_{s,K}(L) = K! \sum_{L < p_1 < \cdots < p_K} (p_1 \cdots p_K)^{-s}$ over `K`-element
sets of primes exceeding `L`. -/
noncomputable def totalAllocWeight (s : ℝ) (K : ℕ) (L : ℝ) : ℝ :=
  (Nat.factorial K : ℝ) *
    ∑' J : {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, L < (p : ℝ)},
      ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s)

theorem totalAllocWeight_def (s : ℝ) (K : ℕ) (L : ℝ) :
    totalAllocWeight s K L =
      (Nat.factorial K : ℝ) *
        ∑' J : {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, L < (p : ℝ)},
          ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s) := rfl

private lemma summable_prime_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-s)) := by
  refine (summable_prime_gt_rpow_inv 0 hs).congr fun p ↦ ?_
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
  split_ifs; exact (Real.rpow_neg hp_pos.le s).symm

private lemma finite_alloc_sum_le (s : ℝ) (K : ℕ) (L : ℝ) {z : ℝ} (hz : 0 < z)
    (F : Finset {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, L < (p : ℝ)}) :
    (z ^ K) * ∑ J ∈ F, ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s) ≤
      ∏ p ∈ F.biUnion (fun J ↦ J.1), (1 + z * ((p : ℕ) : ℝ) ^ (-s)) := by
  have h_mul : (z ^ K) * ∑ J ∈ F, ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s) =
      ∑ J ∈ F, ∏ p ∈ J.1, (z * ((p : ℕ) : ℝ) ^ (-s)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const, J.2.1]
  rw [h_mul, Finset.prod_one_add]
  have h_inj : Function.Injective (fun J : {J : Finset Nat.Primes // J.card = K ∧
      ∀ p ∈ J, L < (p : ℝ)} ↦ J.1) := fun _ _ hab ↦ Subtype.ext hab
  rw [← Finset.sum_image (f := fun T : Finset Nat.Primes ↦
      ∏ p ∈ T, (z * ((p : ℕ) : ℝ) ^ (-s))) (fun _ _ _ _ h ↦ h_inj h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT ↦ ?_) (fun _ _ _ ↦ Finset.prod_nonneg
    fun _ _ ↦ mul_nonneg hz.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rcases Finset.mem_image.mp hT with ⟨J, hJ, rfl⟩
  exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem (fun J ↦ J.1) hJ)

/-- The allocation weight series converges for every `s > 1`. -/
theorem totalAllocWeight_summable {s : ℝ} (hs : 1 < s) (K : ℕ) (L : ℝ) :
    Summable (fun J : {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, L < (p : ℝ)} ↦
      ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s)) := by
  have hsum_p := summable_prime_rpow_neg hs
  refine summable_of_sum_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (c := Real.exp (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s))) fun F ↦ ?_
  have h1 := finite_alloc_sum_le s K L one_pos F; rw [one_pow, one_mul] at h1
  set S : Finset Nat.Primes := F.biUnion (fun J ↦ J.1)
  have h2 : ∏ p ∈ S, (1 + 1 * ((p : ℕ) : ℝ) ^ (-s)) ≤
      ∏ p ∈ S, Real.exp (((p : ℕ) : ℝ) ^ (-s)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ by
      rw [one_mul, add_comm]; exact Real.add_one_le_exp _
  have h3 : ∏ p ∈ S, Real.exp (((p : ℕ) : ℝ) ^ (-s)) =
      Real.exp (∑ p ∈ S, ((p : ℕ) : ℝ) ^ (-s)) := (Real.exp_sum S _).symm
  have h4 := hsum_p.sum_le_tsum S (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact h1.trans (h2.trans (h3.trans_le (Real.exp_le_exp.mpr h4)))

/-- Ordered-prime-tuple correspondence (`eq:allocation-Z`): summing over `K`-element sets of primes
exceeding `L` equals summing over strictly increasing `K`-tuples of primes exceeding `L`. -/
theorem totalAllocWeight_eq_tsum_strictMono (s : ℝ) (K : ℕ) (L : ℝ) :
    totalAllocWeight s K L = (Nat.factorial K : ℝ) *
      ∑' ℓ : {ℓ : Fin K → Nat.Primes // StrictMono (fun i ↦ (ℓ i : ℕ)) ∧ ∀ i, L < (ℓ i : ℝ)},
        ∏ i : Fin K, ((ℓ.1 i : ℕ) : ℝ) ^ (-s) := by
  let coeSet : Finset Nat.Primes → Finset ℕ := fun J ↦ J.image (fun p : Nat.Primes ↦ (p : ℕ))
  have hcard_coe : ∀ J : Finset Nat.Primes, (coeSet J).card = J.card := fun J ↦
    Finset.card_image_of_injective J Nat.Primes.coe_nat_injective
  let embOf (ℓ : {ℓ : Fin K → Nat.Primes //
      StrictMono (fun i ↦ (ℓ i : ℕ)) ∧ ∀ i, L < (ℓ i : ℝ)}) : Fin K ↪ Nat.Primes :=
    ⟨ℓ.1, fun _ _ h ↦ ℓ.2.1.injective (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)⟩
  let e : {ℓ : Fin K → Nat.Primes // StrictMono (fun i ↦ (ℓ i : ℕ)) ∧ ∀ i, L < (ℓ i : ℝ)} ≃
      {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, L < (p : ℝ)} :=
    { toFun := fun ℓ ↦ ⟨Finset.univ.map (embOf ℓ), by rw [Finset.card_map, Finset.card_fin],
        fun p hp ↦ by rcases Finset.mem_map.mp hp with ⟨i, _, rfl⟩; exact ℓ.2.2 i⟩
      invFun := fun J ↦
        let hJ : (coeSet J.1).card = K := (hcard_coe J.1).trans J.2.1
        let emb := (coeSet J.1).orderEmbOfFin hJ
        have hmem_p : ∀ i : Fin K, ∃ p ∈ J.1, (p : ℕ) = emb i := fun i ↦
          Finset.mem_image.mp (Finset.orderEmbOfFin_mem (coeSet J.1) hJ i)
        ⟨(fun i ↦ (⟨emb i, (hmem_p i).choose_spec.2 ▸ (hmem_p i).choose.2⟩ : Nat.Primes)),
          ⟨emb.strictMono,
          fun i ↦ by
            obtain ⟨p, hpJ, hp⟩ := hmem_p i
            change L < ((emb i : ℕ) : ℝ); rw [← hp]; exact J.2.2 p hpJ⟩⟩
      left_inv := fun ℓ ↦ Subtype.ext (funext fun i ↦ by
        apply Nat.Primes.coe_nat_injective
        have hmem : ∀ j : Fin K, (ℓ.1 j : ℕ) ∈ coeSet (Finset.univ.map (embOf ℓ)) := fun j ↦
          Finset.mem_image_of_mem _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        have hcard : (coeSet (Finset.univ.map (embOf ℓ))).card = K :=
          (hcard_coe _).trans (by rw [Finset.card_map, Finset.card_fin])
        exact (congrFun (Finset.orderEmbOfFin_unique hcard hmem ℓ.2.1) i).symm)
      right_inv := fun J ↦ Subtype.ext (Finset.ext fun p ↦ by
        rw [Finset.mem_map]
        constructor
        · rintro ⟨i, _, hi⟩
          have hmem := Finset.orderEmbOfFin_mem (coeSet J.1) ((hcard_coe J.1).trans J.2.1) i
          rcases Finset.mem_image.mp hmem with ⟨q, hqJ, hqp⟩
          rwa [Nat.Primes.coe_nat_injective
            ((congrArg (fun r : Nat.Primes ↦ (r : ℕ)) hi).symm.trans hqp.symm)]
        · intro hp
          have hmem : (p : ℕ) ∈ coeSet J.1 := Finset.mem_image_of_mem _ hp
          rw [← Finset.image_orderEmbOfFin_univ (coeSet J.1) ((hcard_coe J.1).trans J.2.1)]
            at hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          exact ⟨i, Finset.mem_univ i, Nat.Primes.coe_nat_injective hi⟩) }
  rw [totalAllocWeight_def, ← e.tsum_eq]
  exact congrArg ((Nat.factorial K : ℝ) * ·)
    (tsum_congr fun ℓ ↦ Finset.prod_map Finset.univ (embOf ℓ) _)

/-- Lower bound for `totalAllocWeight` by any single strictly increasing tuple of `K` primes
exceeding `L`. -/
theorem mul_prod_le_totalAllocWeight {s : ℝ} (hs : 1 < s) {K : ℕ} {L : ℝ}
    {ℓ : Fin K → Nat.Primes} (hℓ_mono : StrictMono (fun i ↦ (ℓ i : ℕ)))
    (hℓ_gt : ∀ i, L < (ℓ i : ℝ)) :
    (Nat.factorial K : ℝ) * ∏ i : Fin K, ((ℓ i : ℕ) : ℝ) ^ (-s) ≤ totalAllocWeight s K L := by
  have hinj : Function.Injective ℓ := fun a b h ↦
    hℓ_mono.injective (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)
  let J : {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, L < (p : ℝ)} :=
    ⟨Finset.univ.image ℓ, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin],
      fun p hp ↦ by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hℓ_gt i⟩
  have hprod : ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-s) = ∏ i : Fin K, ((ℓ i : ℕ) : ℝ) ^ (-s) :=
    Finset.prod_image (fun a _ b _ h ↦ hinj h)
  have hle := (totalAllocWeight_summable hs K L).le_tsum J
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [totalAllocWeight_def, ← hprod]
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

/-- Lower bound for `totalAllocWeight` by the canonical tuple `firstKPrimesAbove L K`. -/
theorem firstKPrimesAbove_mul_prod_le_totalAllocWeight {s : ℝ} (hs : 1 < s) (K : ℕ) (L : ℝ) :
    (Nat.factorial K : ℝ) * ∏ i : Fin K, ((firstKPrimesAbove L K i : ℕ) : ℝ) ^ (-s) ≤
      totalAllocWeight s K L :=
  mul_prod_le_totalAllocWeight hs (firstKPrimesAbove_strictMono L K)
    (fun i ↦ lt_firstKPrimesAbove L K i)

/-- Positivity of `totalAllocWeight s K L` for `s > 1`. -/
theorem totalAllocWeight_pos {s : ℝ} (hs : 1 < s) (K : ℕ) (L : ℝ) :
    0 < totalAllocWeight s K L :=
  (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos K)) (Finset.prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (by exact_mod_cast (firstKPrimesAbove L K i).2.pos) _)).trans_le
    (firstKPrimesAbove_mul_prod_le_totalAllocWeight hs K L)

end TotalAllocWeight

/-! ### Uniform-in-`s` allocation bounds (`prop:allocation`) -/

section AllocationBounds

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {g : α → Finset β} {f : β → ℝ} (hf : ∀ x ∈ s.biUnion g, 0 ≤ f x) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsub : s.biUnion g ⊆ (insert a s).biUnion g := fun x hx ↦
      let ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_insert_of_mem hb, hxb⟩
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have huni := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have hinter : 0 ≤ ∑ x ∈ g a ∩ s.biUnion g, f x := Finset.sum_nonneg fun x hx ↦
      hf x (Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a s, (Finset.mem_inter.mp hx).1⟩)
    linarith [ih fun x hx ↦ hf x (hsub hx)]

private lemma exists_dyadic_idx {a : ℝ} {g : ℕ → ℝ} {M : ℕ}
    (h0 : g 0 < a) (hM : a ≤ g M) : ∃ j < M, g j < a ∧ a ≤ g (j + 1) := by
  induction M with
  | zero => linarith
  | succ m ih =>
    by_cases hm : a ≤ g m
    · obtain ⟨j, hj, hlo, hhi⟩ := ih hm; exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
    · exact ⟨m, Nat.lt_succ_self m, not_le.mp hm, hM⟩

private lemma exists_antitone_dyadic_idx {a : ℝ} {g : ℕ → ℝ} {M : ℕ}
    (h0 : a ≤ g 0) (hM : g M < a) : ∃ j < M, g (j + 1) < a ∧ a ≤ g j := by
  induction M with
  | zero => linarith
  | succ m ih =>
    by_cases hm : g m < a
    · obtain ⟨j, hj, hlo, hhi⟩ := ih hm; exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
    · exact ⟨m, Nat.lt_succ_self m, hM, not_lt.mp hm⟩

private lemma sqrt_mul_log_X_le {K : ℕ} (hK : 3 ≤ K) :
    √((K : ℝ) * Real.log (K : ℝ)) * Real.log ((K : ℝ) * Real.log (K : ℝ)) ≤ 16 * (K : ℝ) := by
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogK_gt1 : 1 < Real.log (K : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hK3)
  have hlogK_pos : 0 < Real.log (K : ℝ) := zero_lt_one.trans hlogK_gt1
  set u : ℝ := √(√(K : ℝ))
  have hu_ge1 : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
  have hu4 : u ^ 4 = (K : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (√(K : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (K : ℝ) := Real.sq_sqrt (by linarith)
  have hlogK_le : Real.log (K : ℝ) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hu_ge1)]
  have hlogX_le : Real.log ((K : ℝ) * Real.log (K : ℝ)) ≤ 8 * u := by
    rw [Real.log_mul (by linarith) hlogK_pos.ne']; linarith [Real.log_le_sub_one_of_pos hlogK_pos]
  have hlogX_nn : 0 ≤ Real.log ((K : ℝ) * Real.log (K : ℝ)) := by
    rw [Real.log_mul (by linarith) hlogK_pos.ne']; linarith [Real.log_nonneg hlogK_gt1.le]
  have hsq : (√((K : ℝ) * Real.log (K : ℝ)) * Real.log ((K : ℝ) * Real.log (K : ℝ))) ^ 2 ≤
      (16 * (K : ℝ)) ^ 2 := by
    calc (√((K : ℝ) * Real.log (K : ℝ)) * Real.log ((K : ℝ) * Real.log (K : ℝ))) ^ 2
        = (K : ℝ) * Real.log (K : ℝ) * (Real.log ((K : ℝ) * Real.log (K : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) hlogK_pos.le)]
      _ ≤ u ^ 4 * (4 * u) * (8 * u) ^ 2 := by gcongr; exact hu4.ge
      _ = 256 * u ^ 7 := by ring
      _ ≤ 256 * u ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu_ge1 (by norm_num))
          (by norm_num)
      _ = (16 * (K : ℝ)) ^ 2 := by rw [← hu4]; ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma sum_range_add_one_mul_half_pow_le (M : ℕ) :
    (∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) ≤ 4 := by
  let g : ℕ → ℝ := fun j ↦ 2 * ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j
  have hstep : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j = g j - g (j + 1) := fun j ↦ by
    dsimp only [g]; push_cast; rw [pow_succ]; ring
  simp_rw [hstep]; rw [Finset.sum_range_sub' g M]
  have hg0 : g 0 = 4 := by dsimp only [g]; norm_num
  have hgM : 0 ≤ g M := by dsimp only [g]; positivity
  linarith

private lemma sum_range_half_pow_le (M : ℕ) : (∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  let g : ℕ → ℝ := fun j ↦ 2 * (1 / 2 : ℝ) ^ j
  have hstep : ∀ j : ℕ, (1 / 2 : ℝ) ^ j = g j - g (j + 1) := fun j ↦ by
    dsimp only [g]; rw [pow_succ]; ring
  simp_rw [hstep]; rw [Finset.sum_range_sub' g M]
  have hg0 : g 0 = 2 := by dsimp only [g]; norm_num
  have hgM : 0 ≤ g M := by dsimp only [g]; positivity
  linarith

private lemma card_primes_le_primeCounting (S : Finset Nat.Primes) {x : ℝ} (hx : 0 ≤ x)
    (hS : ∀ p ∈ S, ((p : ℕ) : ℝ) ≤ x) : (S.card : ℝ) ≤ (⌊x⌋₊.primeCounting : ℝ) := by
  have himg : S.image (fun p : Nat.Primes ↦ (p : ℕ)) ⊆ Nat.primesLE ⌊x⌋₊ := fun n hn ↦ by
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    exact (Nat.mem_primesLE).mpr ⟨(Nat.le_floor_iff hx).mpr (hS p hp), p.2⟩
  have hcard : S.card ≤ (Nat.primesLE ⌊x⌋₊).card := by
    rw [← Finset.card_image_of_injective S Nat.Primes.coe_nat_injective]
    exact Finset.card_le_card himg
  rw [Nat.primesLE_card_eq_primeCounting] at hcard; exact_mod_cast hcard

private lemma card_primes_le_mul_div_log {c₁ : ℝ} (hc₁_pos : 0 < c₁)
    (hc₁ : ∀ x : ℝ, 2 ≤ x → (⌊x⌋₊.primeCounting : ℝ) ≤ c₁ * x / Real.log x)
    (S : Finset Nat.Primes) {y b : ℝ} (hy : 2 ≤ y) (hb : 0 < b) (hlog : b ≤ Real.log y)
    (hS : ∀ p ∈ S, ((p : ℕ) : ℝ) ≤ y) : (S.card : ℝ) ≤ c₁ * y / b :=
  (card_primes_le_primeCounting S (by linarith) hS).trans ((hc₁ y hy).trans
    (div_le_div_of_nonneg_left (by positivity) hb hlog))

private lemma X_div_log_X_le {K : ℕ} (hK : 3 ≤ K) :
    ((K : ℝ) * Real.log (K : ℝ)) / Real.log ((K : ℝ) * Real.log (K : ℝ)) ≤ (K : ℝ) := by
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogK_gt1 : 1 < Real.log (K : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hK3)
  have hlogX_pos : 0 < Real.log ((K : ℝ) * Real.log (K : ℝ)) :=
    Real.log_pos (by nlinarith)
  rw [div_le_iff₀ hlogX_pos]
  have hle : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) * Real.log (K : ℝ)) := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith [Real.log_nonneg hlogK_gt1.le]
  exact mul_le_mul_of_nonneg_left hle (by linarith)

private lemma sum_log_X_div_le (c₁ : ℝ) (hc₁_pos : 0 < c₁)
    (hc₁ : ∀ x : ℝ, 2 ≤ x → (⌊x⌋₊.primeCounting : ℝ) ≤ c₁ * x / Real.log x)
    {K : ℕ} (hK : 3 ≤ K) (S : Finset Nat.Primes)
    (hS : ∀ p ∈ S, ((p : ℕ) : ℝ) ≤ (K : ℝ) * Real.log (K : ℝ)) :
    (∑ p ∈ S, Real.log (((K : ℝ) * Real.log (K : ℝ)) / ((p : ℕ) : ℝ))) ≤
      (16 + 8 * c₁ * Real.log 2) * (K : ℝ) := by
  set X : ℝ := (K : ℝ) * Real.log (K : ℝ)
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogK_gt1 : 1 < Real.log (K : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hK3)
  have hX_ge3 : 3 ≤ X := by nlinarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hX_div_le : X / Real.log X ≤ (K : ℝ) := X_div_log_X_le hK
  set Slo : Finset Nat.Primes := S.filter (fun p ↦ ((p : ℕ) : ℝ) ≤ √X)
  set Shi : Finset Nat.Primes := S.filter (fun p ↦ √X < ((p : ℕ) : ℝ))
  have hsplit : ∑ p ∈ S, Real.log (X / ((p : ℕ) : ℝ)) =
      (∑ p ∈ Slo, Real.log (X / ((p : ℕ) : ℝ))) + ∑ p ∈ Shi, Real.log (X / ((p : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ ((p : ℕ) : ℝ) ≤ √X)]
    congr 2; ext p; simp [Shi]
  have hlo : ∑ p ∈ Slo, Real.log (X / ((p : ℕ) : ℝ)) ≤ 16 * (K : ℝ) := by
    have hcard_le : (Slo.card : ℝ) ≤ √X := by
      have himg : Slo.image (fun p : Nat.Primes ↦ (p : ℕ)) ⊆ Finset.Icc 1 ⌊√X⌋₊ := fun n hn ↦ by
        rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
        exact Finset.mem_Icc.mpr ⟨p.2.pos,
          (Nat.le_floor_iff (Real.sqrt_nonneg X)).mpr (Finset.mem_filter.mp hp).2⟩
      have hcard : Slo.card ≤ (Finset.Icc 1 ⌊√X⌋₊).card := by
        rw [← Finset.card_image_of_injective Slo Nat.Primes.coe_nat_injective]
        exact Finset.card_le_card himg
      rw [Nat.card_Icc] at hcard
      exact (by exact_mod_cast (by omega : Slo.card ≤ ⌊√X⌋₊) : (Slo.card : ℝ) ≤ ⌊√X⌋₊).trans
        (Nat.floor_le (Real.sqrt_nonneg X))
    calc ∑ p ∈ Slo, Real.log (X / ((p : ℕ) : ℝ))
        ≤ (Slo.card : ℝ) * Real.log X := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun p _ ↦
            Real.log_le_log (div_pos hX_pos (by exact_mod_cast p.2.pos))
              (div_le_self hX_pos.le (by exact_mod_cast p.2.pos))
      _ ≤ √X * Real.log X := mul_le_mul_of_nonneg_right hcard_le hlogX_pos.le
      _ ≤ 16 * (K : ℝ) := sqrt_mul_log_X_le hK
  have hhi : ∑ p ∈ Shi, Real.log (X / ((p : ℕ) : ℝ)) ≤ (8 * c₁ * Real.log 2) * (K : ℝ) := by
    set M : ℕ := ⌊X⌋₊ + 1
    let g : ℕ → ℝ := fun j ↦ X / (2 : ℝ) ^ j
    let B : ℕ → Finset Nat.Primes :=
      fun j ↦ Shi.filter (fun p ↦ g (j + 1) < ((p : ℕ) : ℝ) ∧ ((p : ℕ) : ℝ) ≤ g j)
    have hcov : Shi ⊆ (Finset.range M).biUnion B := fun p hp ↦ by
      have hp_gt : √X < ((p : ℕ) : ℝ) := (Finset.mem_filter.mp hp).2
      have hp_le : ((p : ℕ) : ℝ) ≤ g 0 := by simpa [g] using hS p (Finset.mem_filter.mp hp).1
      have h1_lt_sqrt : (1 : ℝ) < √X := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
      have hfl : X < (M : ℝ) := by push_cast [M]; exact Nat.lt_floor_add_one X
      have h2M : (M : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      have hlt1 : g M < 1 := (div_lt_one (by positivity)).mpr (hfl.trans_le h2M)
      obtain ⟨j, hjM, hlo_j, hhi_j⟩ :=
        exists_antitone_dyadic_idx hp_le (hlt1.trans h1_lt_sqrt |>.trans hp_gt)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjM,
        Finset.mem_filter.mpr ⟨hp, hlo_j, hhi_j⟩⟩
    have hpiece : ∀ j : ℕ, ∑ p ∈ B j, Real.log (X / ((p : ℕ) : ℝ)) ≤
        (2 * c₁ * Real.log 2 * (K : ℝ)) * (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
      intro j
      rcases (B j).eq_empty_or_nonempty with hB_empty | ⟨p₀, hp₀⟩
      · rw [hB_empty, Finset.sum_empty]
        have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two; positivity
      · have hp₀_hi : ((p₀ : ℕ) : ℝ) ≤ X / (2 : ℝ) ^ j := (Finset.mem_filter.mp hp₀).2.2
        have hp₀_gt : √X < ((p₀ : ℕ) : ℝ) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).2
        have hB_card : ((B j).card : ℝ) ≤ (2 * c₁ * (K : ℝ)) * (1 / 2 : ℝ) ^ j := by
          have h1 := card_primes_le_mul_div_log hc₁_pos hc₁ (B j)
            (le_trans (by exact_mod_cast p₀.2.two_le) hp₀_hi) (by positivity : 0 < Real.log X / 2)
            (by rw [← Real.log_sqrt hX_pos.le]
                exact Real.log_le_log (Real.sqrt_pos.mpr hX_pos) (hp₀_gt.trans_le hp₀_hi).le)
            (fun p hp ↦ (Finset.mem_filter.mp hp).2.2)
          calc ((B j).card : ℝ) ≤ c₁ * (X / (2 : ℝ) ^ j) / (Real.log X / 2) := h1
            _ = 2 * c₁ * (X / Real.log X) * (1 / 2 : ℝ) ^ j := by rw [one_div, inv_pow]; ring
            _ ≤ (2 * c₁ * (K : ℝ)) * (1 / 2 : ℝ) ^ j := by gcongr
        have hterm_le : ∀ p ∈ B j, Real.log (X / ((p : ℕ) : ℝ)) ≤
            ((j + 1 : ℕ) : ℝ) * Real.log 2 := fun p hp ↦ by
          have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
          have hp_lo : X / (2 : ℝ) ^ (j + 1) < ((p : ℕ) : ℝ) := (Finset.mem_filter.mp hp).2.1
          have hdiv_lt : X / ((p : ℕ) : ℝ) < (2 : ℝ) ^ (j + 1) := by
            rw [div_lt_iff₀ hp_pos]
            linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))).mp hp_lo]
          calc Real.log (X / ((p : ℕ) : ℝ)) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
                Real.log_le_log (div_pos hX_pos hp_pos) hdiv_lt.le
            _ = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
        calc ∑ p ∈ B j, Real.log (X / ((p : ℕ) : ℝ))
            ≤ ((B j).card : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_le
          _ ≤ ((2 * c₁ * (K : ℝ)) * (1 / 2 : ℝ) ^ j) * (((j + 1 : ℕ) : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_right hB_card (mul_nonneg (Nat.cast_nonneg _)
                (Real.log_nonneg one_le_two))
          _ = (2 * c₁ * Real.log 2 * (K : ℝ)) * (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by ring
    have hnn : ∀ p ∈ (Finset.range M).biUnion B, 0 ≤ Real.log (X / ((p : ℕ) : ℝ)) := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨_, _, hBp⟩
      exact Real.log_nonneg ((one_le_div (by exact_mod_cast p.2.pos)).mpr
        (hS p (Finset.mem_filter.mp (Finset.mem_filter.mp hBp).1).1))
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    calc ∑ p ∈ Shi, Real.log (X / ((p : ℕ) : ℝ))
        ≤ ∑ p ∈ (Finset.range M).biUnion B, Real.log (X / ((p : ℕ) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p hp _ ↦ hnn p hp)
      _ ≤ ∑ j ∈ Finset.range M, ∑ p ∈ B j, Real.log (X / ((p : ℕ) : ℝ)) :=
          sum_biUnion_le_of_nonneg hnn
      _ ≤ (2 * c₁ * Real.log 2 * (K : ℝ)) *
            ∑ j ∈ Finset.range M, ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hpiece j
      _ ≤ (2 * c₁ * Real.log 2 * (K : ℝ)) * 4 := by
          gcongr; exact sum_range_add_one_mul_half_pow_le M
      _ = (8 * c₁ * Real.log 2) * (K : ℝ) := by ring
  rw [hsplit]; linarith

private lemma sum_log_one_add_rpow_le (c₁ : ℝ) (hc₁_pos : 0 < c₁)
    (hc₁ : ∀ x : ℝ, 2 ≤ x → (⌊x⌋₊.primeCounting : ℝ) ≤ c₁ * x / Real.log x)
    {s K : ℕ} (hs : 2 ≤ s) (hK : 3 ≤ K) (S : Finset Nat.Primes) :
    ∑ p ∈ S, Real.log (1 + (((K : ℝ) * Real.log (K : ℝ)) / ((p : ℕ) : ℝ)) ^ (s : ℝ)) ≤
      (c₁ * Real.log 2 / 2 + 16 + 8 * c₁ * Real.log 2 + 2 * c₁) * (s : ℝ) * (K : ℝ) := by
  set X : ℝ := (K : ℝ) * Real.log (K : ℝ)
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogK_gt1 : 1 < Real.log (K : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hK3)
  have hX_ge3 : 3 ≤ X := by nlinarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hX_div_le : X / Real.log X ≤ (K : ℝ) := X_div_log_X_le hK
  set Sle : Finset Nat.Primes := S.filter (fun p ↦ ((p : ℕ) : ℝ) ≤ X)
  set Sgt : Finset Nat.Primes := S.filter (fun p ↦ X < ((p : ℕ) : ℝ))
  have hsplit : ∑ p ∈ S, Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ)) =
      (∑ p ∈ Sle, Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ))) +
        ∑ p ∈ Sgt, Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ ((p : ℕ) : ℝ) ≤ X)]
    congr 2; ext p; simp [Sgt]
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hle_sum : ∑ p ∈ Sle, Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ)) ≤
      (c₁ * Real.log 2 / 2 + 16 + 8 * c₁ * Real.log 2) * (s : ℝ) * (K : ℝ) := by
    have hterm : ∀ p ∈ Sle, Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ)) ≤
        Real.log 2 + (s : ℝ) * Real.log (X / ((p : ℕ) : ℝ)) := fun p hp ↦ by
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      have hrpow_ge1 : 1 ≤ (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) :=
        Real.one_le_rpow ((one_le_div hp_pos).mpr (Finset.mem_filter.mp hp).2) (by positivity)
      calc Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ))
          ≤ Real.log (2 * (X / ((p : ℕ) : ℝ)) ^ (s : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + (s : ℝ) * Real.log (X / ((p : ℕ) : ℝ)) := by
            rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos (div_pos hX_pos hp_pos) _).ne',
              Real.log_rpow (div_pos hX_pos hp_pos)]
    have hcard : (Sle.card : ℝ) ≤ c₁ * (K : ℝ) := by
      have h1 := card_primes_le_mul_div_log hc₁_pos hc₁ Sle (by linarith) hlogX_pos le_rfl
        (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      calc (Sle.card : ℝ) ≤ c₁ * (X / Real.log X) := by simpa [mul_div_assoc] using h1
        _ ≤ c₁ * (K : ℝ) := mul_le_mul_of_nonneg_left hX_div_le hc₁_pos.le
    have hlog_sum :=
      sum_log_X_div_le c₁ hc₁_pos hc₁ hK Sle (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    have h1 : (Sle.card : ℝ) * Real.log 2 ≤ (c₁ * Real.log 2 / 2) * (s : ℝ) * (K : ℝ) := by
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      calc (Sle.card : ℝ) * Real.log 2 ≤ (c₁ * (K : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hcard hlog2
        _ = (c₁ * Real.log 2 / 2) * 2 * (K : ℝ) := by ring
        _ ≤ (c₁ * Real.log 2 / 2) * (s : ℝ) * (K : ℝ) := by gcongr
    calc ∑ p ∈ Sle, Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ))
        ≤ (Sle.card : ℝ) * Real.log 2 + (s : ℝ) * ∑ p ∈ Sle, Real.log (X / ((p : ℕ) : ℝ)) := by
          simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum] using
            Finset.sum_le_sum hterm
      _ ≤ (c₁ * Real.log 2 / 2) * (s : ℝ) * (K : ℝ) +
            (s : ℝ) * ((16 + 8 * c₁ * Real.log 2) * (K : ℝ)) := by gcongr
      _ = (c₁ * Real.log 2 / 2 + 16 + 8 * c₁ * Real.log 2) * (s : ℝ) * (K : ℝ) := by ring
  have hgt_sum : ∑ p ∈ Sgt, Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ)) ≤
      (2 * c₁) * (s : ℝ) * (K : ℝ) := by
    set M : ℕ := Sgt.sup (fun p ↦ (p : ℕ)) + 1
    let g : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * X
    let B : ℕ → Finset Nat.Primes :=
      fun j ↦ Sgt.filter (fun p ↦ g j < ((p : ℕ) : ℝ) ∧ ((p : ℕ) : ℝ) ≤ g (j + 1))
    have hcov : Sgt ⊆ (Finset.range M).biUnion B := fun p hp ↦ by
      have hp_gt : g 0 < ((p : ℕ) : ℝ) := by simpa [g] using (Finset.mem_filter.mp hp).2
      have h1 : (p : ℕ) < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) hp)
      have h2 : (M : ℝ) ≤ (2 : ℝ) ^ M := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      have hp_le_gM : ((p : ℕ) : ℝ) ≤ g M := by
        have h3 : ((p : ℕ) : ℝ) ≤ (2 : ℝ) ^ M := (Nat.cast_lt.mpr h1).le.trans h2
        dsimp only [g]; nlinarith
      obtain ⟨j, hjM, hlo_j, hhi_j⟩ := exists_dyadic_idx hp_gt hp_le_gM
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjM,
        Finset.mem_filter.mpr ⟨hp, hlo_j, hhi_j⟩⟩
    have hpiece : ∀ j : ℕ, ∑ p ∈ B j, (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) ≤
        (2 * c₁ * (K : ℝ)) * (1 / 2 : ℝ) ^ j := fun j ↦ by
      have hcard : ((B j).card : ℝ) ≤ (2 * c₁ * (K : ℝ)) * (2 : ℝ) ^ j := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        have h1 := card_primes_le_mul_div_log hc₁_pos hc₁ (B j)
          (y := (2 : ℝ) ^ (j + 1) * X) (b := Real.log X)
          (by nlinarith) hlogX_pos (Real.log_le_log hX_pos (by nlinarith))
          (fun p hp ↦ by simpa [g] using (Finset.mem_filter.mp hp).2.2)
        calc ((B j).card : ℝ) ≤ c₁ * ((2 : ℝ) ^ (j + 1) * X) / Real.log X := h1
          _ = 2 * c₁ * (X / Real.log X) * (2 : ℝ) ^ j := by rw [pow_succ]; ring
          _ ≤ (2 * c₁ * (K : ℝ)) * (2 : ℝ) ^ j := by gcongr
      have hterm_le : ∀ p ∈ B j, (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) ≤ (1 / 2 : ℝ) ^ (j * s) :=
        fun p hp ↦ by
          have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
          have hp_lo : (2 : ℝ) ^ j * X < ((p : ℕ) : ℝ) := (Finset.mem_filter.mp hp).2.1
          have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hdiv_le : X / ((p : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ j := by
            rw [div_le_iff₀ hp_pos, one_div, inv_pow, mul_comm]
            calc X = (2 ^ j * X) * ((2 : ℝ) ^ j)⁻¹ := by
                  rw [mul_comm ((2 : ℝ) ^ j) X, mul_assoc, mul_inv_cancel₀ h2j.ne', mul_one]
              _ ≤ ((p : ℕ) : ℝ) * ((2 : ℝ) ^ j)⁻¹ :=
                  mul_le_mul_of_nonneg_right hp_lo.le (inv_nonneg.mpr h2j.le)
          calc (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) ≤ ((1 / 2 : ℝ) ^ j) ^ (s : ℝ) :=
                Real.rpow_le_rpow (div_nonneg hX_pos.le hp_pos.le) hdiv_le (by positivity)
            _ = (1 / 2 : ℝ) ^ (j * s) := by rw [Real.rpow_natCast, ← pow_mul]
      have hpow_le : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * s) ≤ (1 / 2 : ℝ) ^ j := by
        rw [mul_comm j s, pow_mul, ← mul_pow]
        have hbase : (2 : ℝ) * (1 / 2 : ℝ) ^ s ≤ 1 / 2 := by
          have : 1 ≤ s := by omega
          rw [← Nat.sub_add_cancel this, pow_succ']
          have h1 : (1 / 2 : ℝ) ^ (s - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
        exact pow_le_pow_left₀ (by positivity) hbase j
      calc ∑ p ∈ B j, (X / ((p : ℕ) : ℝ)) ^ (s : ℝ)
          ≤ ((B j).card : ℝ) * (1 / 2 : ℝ) ^ (j * s) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_le
        _ ≤ ((2 * c₁ * (K : ℝ)) * (2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ (j * s) := by gcongr
        _ = (2 * c₁ * (K : ℝ)) * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * s)) := by ring
        _ ≤ (2 * c₁ * (K : ℝ)) * (1 / 2 : ℝ) ^ j := by gcongr
    have hnn : ∀ p ∈ (Finset.range M).biUnion B, 0 ≤ (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) :=
      fun _ _ ↦ Real.rpow_nonneg (div_nonneg hX_pos.le (Nat.cast_nonneg _)) _
    have h4cK : ∑ p ∈ Sgt, (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) ≤ 4 * c₁ * (K : ℝ) :=
      calc ∑ p ∈ Sgt, (X / ((p : ℕ) : ℝ)) ^ (s : ℝ)
          ≤ ∑ p ∈ (Finset.range M).biUnion B, (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p hp _ ↦ hnn p hp)
        _ ≤ ∑ j ∈ Finset.range M, ∑ p ∈ B j, (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) :=
            sum_biUnion_le_of_nonneg hnn
        _ ≤ (2 * c₁ * (K : ℝ)) * ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hpiece j
        _ ≤ (2 * c₁ * (K : ℝ)) * 2 := by gcongr; exact sum_range_half_pow_le M
        _ = 4 * c₁ * (K : ℝ) := by ring
    calc ∑ p ∈ Sgt, Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ))
        ≤ ∑ p ∈ Sgt, (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) := Finset.sum_le_sum fun p _ ↦ by
          linarith [Real.log_le_sub_one_of_pos (by positivity :
            0 < 1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ))]
      _ ≤ 4 * c₁ * (K : ℝ) := h4cK
      _ = (2 * c₁) * 2 * (K : ℝ) := by ring
      _ ≤ (2 * c₁) * (s : ℝ) * (K : ℝ) := by gcongr
  rw [hsplit]; linarith

private lemma pow_div_factorial_le_exp (K : ℕ) :
    ((K : ℝ) ^ K) / (Nat.factorial K : ℝ) ≤ Real.exp (K : ℝ) :=
  (Finset.single_le_sum (f := fun i : ℕ ↦ ((K : ℝ) ^ i) / (Nat.factorial i : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self K))).trans
    (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg K) (K + 1))

/-- Lower bound for $-\log Z_{s,K}(L)$ (`eq:allocation-asymptotic`), uniform in $s \ge 2$ and
$L \ge 2$. -/
theorem exists_neg_log_totalAllocWeight_ge :
    ∃ A₀ > 0, ∀ (s : ℕ), 2 ≤ s → ∀ (K : ℕ), 3 ≤ K → ∀ (L : ℝ), 2 ≤ L →
      Phi (s : ℝ) (K : ℝ) - A₀ * (s : ℝ) * (K : ℝ) ≤ -Real.log (totalAllocWeight (s : ℝ) K L) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_primeCounting_le_const_mul_div_log
  set A₀ : ℝ := c₁ * Real.log 2 / 2 + 16 + 8 * c₁ * Real.log 2 + 2 * c₁
  have hA₀_pos : 0 < A₀ := by have : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity
  refine ⟨A₀, hA₀_pos, fun s hs K hK L _ ↦ ?_⟩
  set X : ℝ := (K : ℝ) * Real.log (K : ℝ)
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogK_gt1 : 1 < Real.log (K : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hK3)
  have hX_pos : 0 < X := mul_pos (by linarith) (zero_lt_one.trans hlogK_gt1)
  have hz_pos : 0 < X ^ (s : ℝ) := Real.rpow_pos_of_pos hX_pos _
  have hfinite : ∀ F : Finset {J : Finset Nat.Primes // J.card = K ∧ ∀ p ∈ J, L < (p : ℝ)},
      ∑ J ∈ F, ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-(s : ℝ)) ≤
        X ^ (-((s : ℝ) * (K : ℝ))) * Real.exp (A₀ * (s : ℝ) * (K : ℝ)) := fun F ↦ by
    set S : Finset Nat.Primes := F.biUnion (fun J ↦ J.1)
    have hprod_eq : ∏ p ∈ S, (1 + X ^ (s : ℝ) * ((p : ℕ) : ℝ) ^ (-(s : ℝ))) =
        Real.exp (∑ p ∈ S, Real.log (1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      rw [show 1 + X ^ (s : ℝ) * ((p : ℕ) : ℝ) ^ (-(s : ℝ)) =
          1 + (X / ((p : ℕ) : ℝ)) ^ (s : ℝ) by
        rw [Real.rpow_neg hp_pos.le, Real.div_rpow hX_pos.le hp_pos.le, div_eq_mul_inv],
        Real.exp_log (by positivity)]
    have hmul_bd : (X ^ (s : ℝ)) ^ K * ∑ J ∈ F, ∏ p ∈ J.1, ((p : ℕ) : ℝ) ^ (-(s : ℝ)) ≤
        Real.exp (A₀ * (s : ℝ) * (K : ℝ)) :=
      (finite_alloc_sum_le (s : ℝ) K L hz_pos F).trans
        (hprod_eq.trans_le (Real.exp_le_exp.mpr (sum_log_one_add_rpow_le c₁ hc₁_pos hc₁ hs hK S)))
    have hpow_eq : X ^ (-((s : ℝ) * (K : ℝ))) = ((X ^ (s : ℝ)) ^ K)⁻¹ := by
      rw [Real.rpow_neg hX_pos.le, ← Real.rpow_natCast (X ^ (s : ℝ)) K, ← Real.rpow_mul hX_pos.le]
    rw [hpow_eq, inv_mul_eq_div, le_div_iff₀' (pow_pos hz_pos K)]
    exact hmul_bd
  have htsum_bd := Real.tsum_le_of_sum_le
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hfinite
  have hZ_bd : totalAllocWeight (s : ℝ) K L ≤
      (K : ℝ) ^ K * (X ^ (-((s : ℝ) * (K : ℝ))) * Real.exp (A₀ * (s : ℝ) * (K : ℝ))) := by
    rw [totalAllocWeight_def]
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le_pow K) htsum_bd (tsum_nonneg fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have hZ_pos := totalAllocWeight_pos
    (by exact_mod_cast (by omega : 1 < s) : (1 : ℝ) < (s : ℝ)) K L
  have hlog_Z := Real.log_le_log hZ_pos hZ_bd
  have hlog_rhs :
      Real.log ((K : ℝ) ^ K * (X ^ (-((s : ℝ) * (K : ℝ))) * Real.exp (A₀ * (s : ℝ) * (K : ℝ)))) =
        -Phi (s : ℝ) (K : ℝ) + A₀ * (s : ℝ) * (K : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.rpow_pos_of_pos hX_pos _).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_rpow hX_pos, Real.log_exp, Phi_def,
      show Real.log X = Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) from
        Real.log_mul (by linarith) (by linarith)]
    ring
  linarith

/-- Upper bound for $-\log Z_{s,K}(L)$ via the first `K` primes exceeding `L`
(`eq:canonical-allocation`), with constants $A_C, K_C$ independent of $s \ge 2$. -/
theorem exists_neg_log_firstKPrimesAbove_le :
    ∀ {C : ℝ}, 0 < C → ∃ A_C > 0, ∃ K_C : ℕ, 3 ≤ K_C ∧
      ∀ (s : ℕ), 2 ≤ s → ∀ (K : ℕ), K_C ≤ K → ∀ (L : ℝ), 2 ≤ L →
        L ≤ C * (K : ℝ) * Real.log (K : ℝ) →
        -Real.log (totalAllocWeight (s : ℝ) K L) ≤
          -Real.log ((Nat.factorial K : ℝ) *
            ∏ i : Fin K, ((firstKPrimesAbove L K i : ℕ) : ℝ) ^ (-(s : ℝ))) ∧
        -Real.log ((Nat.factorial K : ℝ) *
          ∏ i : Fin K, ((firstKPrimesAbove L K i : ℕ) : ℝ) ^ (-(s : ℝ))) ≤
          Phi (s : ℝ) (K : ℝ) + A_C * (s : ℝ) * (K : ℝ) := by
  intro C hC
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_primeCounting_le_const_mul_div_log
  obtain ⟨c_nth, _, hcnth⟩ := exists_nth_prime_add_one_le_const_mul_log
  set M_C : ℝ := max c₁ (c₁ * C)
  set B_C : ℝ := max 2 (M_C + 2)
  set E_C : ℝ := max 1 (c_nth * B_C * (Real.log B_C + 1))
  set A_C : ℝ := 1 + Real.log E_C
  have hBC_ge2 : 2 ≤ B_C := le_max_left _ _
  have hEC_ge1 : 1 ≤ E_C := le_max_left _ _
  have hAC_pos : 0 < A_C := by have := Real.log_nonneg hEC_ge1; linarith
  refine ⟨A_C, hAC_pos, 3, le_rfl, fun s hs K hK L hL2 hLC ↦ ?_⟩
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hterm_pos : 0 < (Nat.factorial K : ℝ) *
      ∏ i : Fin K, ((firstKPrimesAbove L K i : ℕ) : ℝ) ^ (-(s : ℝ)) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos K)) (Finset.prod_pos fun i _ ↦
      Real.rpow_pos_of_pos (by exact_mod_cast (firstKPrimesAbove L K i).2.pos) _)
  refine ⟨neg_le_neg (Real.log_le_log hterm_pos
    (firstKPrimesAbove_mul_prod_le_totalAllocWeight hs_gt1 K L)), ?_⟩
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlogK_gt1 : 1 < Real.log (K : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hK3)
  have hlogK_pos : 0 < Real.log (K : ℝ) := zero_lt_one.trans hlogK_gt1
  set a : ℕ := ⌊L⌋₊.primeCounting
  have ha_le : (a : ℝ) ≤ M_C * (K : ℝ) := by
    rcases le_or_gt L (K : ℝ) with hLK | hKL
    · have hfl : ⌊L⌋₊ ≤ K := Nat.floor_le_of_le (by exact_mod_cast hLK)
      have hc := hc₁ (K : ℝ) (by linarith); rw [Nat.floor_natCast K] at hc
      calc (a : ℝ) ≤ (K.primeCounting : ℝ) := by exact_mod_cast Nat.monotone_primeCounting hfl
        _ ≤ c₁ * (K : ℝ) / Real.log (K : ℝ) := hc
        _ ≤ c₁ * (K : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hlogK_gt1.le
        _ ≤ M_C * (K : ℝ) := by
            rw [div_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    · have hlog_le : Real.log (K : ℝ) ≤ Real.log L := Real.log_le_log (by linarith) hKL.le
      calc (a : ℝ) ≤ c₁ * L / Real.log L := hc₁ L hL2
        _ ≤ c₁ * (C * (K : ℝ) * Real.log (K : ℝ)) / Real.log (K : ℝ) := by gcongr
        _ = (c₁ * C) * (K : ℝ) := by field_simp [hlogK_pos.ne']
        _ ≤ M_C * (K : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  have haK1_le : ((a + K + 1 : ℕ) : ℝ) ≤ B_C * (K : ℝ) := by
    have hMC_le : M_C + 2 ≤ B_C := le_max_right _ _; have h1 : (1 : ℝ) ≤ (K : ℝ) := by linarith
    push_cast; nlinarith
  have hj_bound : (Nat.nth Nat.Prime (a + K) : ℝ) ≤ E_C * (K : ℝ) * Real.log (K : ℝ) := by
    have hlog_B : 0 < Real.log B_C := Real.log_pos (by linarith)
    have hlog_prod : Real.log ((a + K + 1 : ℕ) : ℝ) ≤ (Real.log B_C + 1) * Real.log (K : ℝ) := by
      have h1 := Real.log_le_log (by positivity) haK1_le
      rw [Real.log_mul (by linarith) (by linarith)] at h1; nlinarith
    calc (Nat.nth Nat.Prime (a + K) : ℝ)
        ≤ c_nth * ((a + K + 1 : ℕ) : ℝ) * Real.log ((a + K + 1 : ℕ) : ℝ) :=
          hcnth (a + K) (by omega)
      _ ≤ c_nth * (B_C * (K : ℝ)) * ((Real.log B_C + 1) * Real.log (K : ℝ)) := by gcongr
      _ = (c_nth * B_C * (Real.log B_C + 1)) * (K : ℝ) * Real.log (K : ℝ) := by ring
      _ ≤ E_C * (K : ℝ) * Real.log (K : ℝ) := by gcongr; exact le_max_right _ _
  have hsum_ell : ∑ i : Fin K, Real.log ((firstKPrimesAbove L K i : ℕ) : ℝ) ≤
      (K : ℝ) * Real.log (K : ℝ) + (K : ℝ) * Real.log (Real.log (K : ℝ)) +
        Real.log E_C * (K : ℝ) := by
    have hlog_ell : ∀ i : Fin K, Real.log ((firstKPrimesAbove L K i : ℕ) : ℝ) ≤
        Real.log E_C + Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) := fun i ↦ by
      have hle_nth : (firstKPrimesAbove L K i : ℕ) ≤ Nat.nth Nat.Prime (a + K) :=
        (firstKPrimesAbove_le_nth_prime L K i).trans
          (Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega))
      calc Real.log ((firstKPrimesAbove L K i : ℕ) : ℝ)
          ≤ Real.log (E_C * (K : ℝ) * Real.log (K : ℝ)) := Real.log_le_log
              (by exact_mod_cast (firstKPrimesAbove L K i).2.pos)
              ((Nat.cast_le.mpr hle_nth).trans hj_bound)
        _ = Real.log E_C + Real.log (K : ℝ) + Real.log (Real.log (K : ℝ)) := by
            rw [Real.log_mul (by positivity) hlogK_pos.ne',
              Real.log_mul (by positivity) (by linarith)]
    calc ∑ i : Fin K, Real.log ((firstKPrimesAbove L K i : ℕ) : ℝ)
        ≤ ∑ _i : Fin K, (Real.log E_C + Real.log (K : ℝ) + Real.log (Real.log (K : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ hlog_ell i
      _ = (K : ℝ) * Real.log (K : ℝ) + (K : ℝ) * Real.log (Real.log (K : ℝ)) +
            Real.log E_C * (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hlog_fac : -Real.log (Nat.factorial K : ℝ) ≤ -(K : ℝ) * Real.log (K : ℝ) + (K : ℝ) := by
    have hlog := Real.log_le_log (by positivity) (pow_div_factorial_le_exp K)
    rw [Real.log_div (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)),
      Real.log_pow, Real.log_exp] at hlog; linarith
  have hlog_eq :
      -Real.log ((Nat.factorial K : ℝ) *
          ∏ i : Fin K, ((firstKPrimesAbove L K i : ℕ) : ℝ) ^ (-(s : ℝ))) =
        -Real.log (Nat.factorial K : ℝ) +
          (s : ℝ) * ∑ i : Fin K, Real.log ((firstKPrimesAbove L K i : ℕ) : ℝ) := by
    have hprod_pos : 0 < ∏ i : Fin K, ((firstKPrimesAbove L K i : ℕ) : ℝ) ^ (-(s : ℝ)) :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
        (by exact_mod_cast (firstKPrimesAbove L K i).2.pos) _
    rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)) hprod_pos.ne',
      Real.log_prod fun i _ ↦ (Real.rpow_pos_of_pos
        (by exact_mod_cast (firstKPrimesAbove L K i).2.pos) _).ne']
    have hterm : ∑ i : Fin K, Real.log (((firstKPrimesAbove L K i : ℕ) : ℝ) ^ (-(s : ℝ))) =
        -(s : ℝ) * ∑ i : Fin K, Real.log ((firstKPrimesAbove L K i : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.log_rpow (by exact_mod_cast (firstKPrimesAbove L K i).2.pos)]
    rw [hterm]; ring
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hK_le_sK : (K : ℝ) ≤ (s : ℝ) * (K : ℝ) := by nlinarith
  rw [hlog_eq, Phi_def]
  calc -Real.log (Nat.factorial K : ℝ) +
        (s : ℝ) * ∑ i : Fin K, Real.log ((firstKPrimesAbove L K i : ℕ) : ℝ)
      ≤ (-(K : ℝ) * Real.log (K : ℝ) + (K : ℝ)) +
          (s : ℝ) * ((K : ℝ) * Real.log (K : ℝ) + (K : ℝ) * Real.log (Real.log (K : ℝ)) +
            Real.log E_C * (K : ℝ)) := by gcongr
    _ ≤ ((s : ℝ) - 1) * (K : ℝ) * Real.log (K : ℝ) +
          (s : ℝ) * (K : ℝ) * Real.log (Real.log (K : ℝ)) + A_C * (s : ℝ) * (K : ℝ) := by
        dsimp only [A_C]; linarith

end AllocationBounds

end Papers.arxiv_2609_25457
