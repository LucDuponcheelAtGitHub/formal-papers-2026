module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, Robin Simoens, "Large sets of
   mutually orthogonal quantum Latin squares", arXiv:2607.12933,
   https://arxiv.org/abs/2607.12933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12933.DeficiencyTwoClassical
public import Papers.arxiv_2607_12933.PrimePowerDirections

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Threshold Characterizations and Small-Order Bounds on Non-Classical MOQLS

This module formalizes the threshold characterizations in Section 1 (Theorem 4, lines 78–84) and
the small-order exact values and interval bounds on `QuantumLatinSquareOn.maxNonclassicalMOQLS n`
(`M(n)`) in Table 1 (`tab:oldbounds`, lines 86–95) and Table 2 (`tab:newbounds`, lines 133–142) of
`arXiv:2607.12933v2` for `2 ≤ n ≤ 17`.

## Source correspondence (`arXiv:2607.12933v2`)

- Section 1, Theorem 4 item 1 (`large_sets_of_MOQLS.tex`, line 80, unconditional):
  `existsNonclassicalMOQLS_one_of_four_le`, `exists_nonclassical_qls_of_four_le`,
  `exists_nonclassical_qls_iff`, `existsNonclassicalMOQLS_one_iff`,
  `one_le_maxNonclassicalMOQLS_iff`.
- Section 1, Theorem 4 items 2–3 (`large_sets_of_MOQLS.tex`, lines 81–82):
  `not_existsNonclassicalMOQLS_two_of_le_four`, `existsMOQLS_two_of_odd`,
  `existsNonclassicalMOQLS_two_of_odd` (unconditional odd-order case from `arXiv:2606.27758`,
  discharged directly from Theorem 6, Corollary 7, and the twisted product),
  `existsNonclassicalMOQLS_two_iff`, `two_le_maxNonclassicalMOQLS_iff`,
  `three_le_maxNonclassicalMOQLS_of_sixteen_le`.
- Section 1, Table 1 (`tab:oldbounds`, lines 86–95) and Table 2 (`tab:newbounds`, lines 133–142)
  for `2 ≤ n ≤ 17`: `existsMOQLS_of_existsCompleteMOLS`, `existsMOQLS_prime`,
  `existsMOQLS_prime_pow`, `maxNonclassicalMOQLS_two`, `unconditional_bounds_five`,
  `maxNonclassicalMOQLS_five`, `unconditional_bounds_six`, `maxNonclassicalMOQLS_six`,
  `bounds_seven`, `bounds_eight`, `bounds_nine`, `bounds_ten`, `bounds_eleven`, `bounds_twelve`,
  `bounds_thirteen`, `bounds_fourteen`, `bounds_fifteen`, `bounds_sixteen`, `bounds_seventeen`,
  `old_bounds_seven_le_of_odd`, `old_bounds_seven_le`, `old_bounds_sixteen_le`.
-/

public section

namespace Papers.arxiv_2607_12933

/-! ### Non-classical single QLS existence (`n ≥ 4`, unconditional) -/

/-- For `n ≥ 4`, swapping `0` and `1` in `ZMod n` is not affine-additive. -/
private lemma not_isAffineAdditive_swap_zero_one_zmod {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsAffineAdditive (Equiv.swap (0 : ZMod n) 1 : ZMod n → ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hval : ∀ {k : ℕ}, k < n → ((k : ZMod n)).val = k := fun hk ↦ ZMod.val_natCast_of_lt hk
  have h20 : (2 : ZMod n) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h
    rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num, hval (by omega), ZMod.val_zero] at this
    omega
  have h21 : (2 : ZMod n) ≠ 1 := fun h ↦ by
    have := congrArg ZMod.val h
    rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num, hval (by omega), ZMod.val_one] at this
    omega
  have h30 : ((3 : ℕ) : ZMod n) ≠ 0 := fun h ↦ by
    have := congrArg ZMod.val h
    rw [hval (by omega), ZMod.val_zero] at this
    omega
  rw [isAffineAdditive_iff]
  rintro ⟨g, c, hgc⟩
  have hc : c = 1 := by
    have h0 := hgc 0
    rw [Equiv.swap_apply_left, map_zero, zero_add] at h0
    exact h0.symm
  have hg1 : g 1 = -1 := by
    have h1 := hgc 1
    rw [Equiv.swap_apply_right, hc] at h1
    linear_combination -h1
  have hg2 : g 2 = -2 := by
    calc g 2 = g (1 + 1) := by norm_num
      _ = g 1 + g 1 := map_add g 1 1
      _ = -2 := by rw [hg1]; ring
  have hf2 : (Equiv.swap (0 : ZMod n) 1 : ZMod n → ZMod n) 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne h20 h21
  have h2eq := hgc 2
  rw [hf2, hg2, hc] at h2eq
  exact h30 (by push_cast; linear_combination h2eq)

/-- Unconditional construction of a non-classical `1`-MOQLS of order `n` for every `n ≥ 4`, using
the Frobenius ring `ZMod n` and `Equiv.swap 0 1`. -/
theorem existsNonclassicalMOQLS_one_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    QuantumLatinSquareOn.ExistsNonclassicalMOQLS 1 n := by
  have : NeZero n := ⟨by omega⟩
  have hperm : ∀ m ∈ ({0} : Finset (ZMod n)),
      Function.Bijective (fun x : ZMod n ↦ Equiv.swap (0 : ZMod n) 1 x - m * x) := by
    intro m hm
    rw [Finset.mem_singleton.mp hm]
    simpa only [zero_mul, sub_zero] using (Equiv.swap (0 : ZMod n) 1).bijective
  have hunit : ∀ m ∈ ({0} : Finset (ZMod n)), ∀ m' ∈ ({0} : Finset (ZMod n)),
      m ≠ m' → IsUnit (m - m') := by
    intro m hm m' hm' hne
    exact absurd ((Finset.mem_singleton.mp hm).trans (Finset.mem_singleton.mp hm').symm) hne
  simpa using existsNonclassicalMOQLS_of_frobenius_slopes (ZMod.card n) (ZMod.isFrobeniusRing n)
    (not_isAffineAdditive_swap_zero_one_zmod hn) (Finset.singleton_nonempty (0 : ZMod n))
    hperm hunit

/-- For every `n ≥ 4`, there exists a non-classical quantum Latin square of order `n`. -/
theorem exists_nonclassical_qls_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ Ψ : QuantumLatinSquareOn (Fin n), ¬ Ψ.IsClassical := by
  obtain ⟨F, -, hnc⟩ :=
    (QuantumLatinSquareOn.existsNonclassicalMOQLS_def 1 n).mp
      (existsNonclassicalMOQLS_one_of_four_le hn)
  exact ⟨F 0, fun hC ↦ hnc (QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mpr
    fun r ↦ Subsingleton.elim 0 r ▸ hC)⟩

/-- A non-classical quantum Latin square of order `n` exists if and only if `4 ≤ n`. -/
theorem exists_nonclassical_qls_iff (n : ℕ) :
    (∃ Ψ : QuantumLatinSquareOn (Fin n), ¬ Ψ.IsClassical) ↔ 4 ≤ n := by
  refine ⟨fun ⟨Ψ, hΨ⟩ ↦ ?_, exists_nonclassical_qls_of_four_le⟩
  by_contra hlt
  exact hΨ (isClassical_of_card_le_three (by simp; omega) Ψ)

/-- Equivalence characterization of `ExistsNonclassicalMOQLS 1 n`: a non-classical `1`-MOQLS of
order `n` exists if and only if `4 ≤ n`. -/
theorem existsNonclassicalMOQLS_one_iff (n : ℕ) :
    QuantumLatinSquareOn.ExistsNonclassicalMOQLS 1 n ↔ 4 ≤ n := by
  refine ⟨fun h ↦ ?_, existsNonclassicalMOQLS_one_of_four_le⟩
  by_contra hlt
  exact not_existsNonclassicalMOQLS_of_le_three (by omega) 1 h

/-- Equivalence characterization of `1 ≤ maxNonclassicalMOQLS n`: at least one non-classical MOQLS
of order `n` exists if and only if `4 ≤ n`. -/
theorem one_le_maxNonclassicalMOQLS_iff (n : ℕ) :
    1 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS n ↔ 4 ≤ n := by
  refine ⟨fun h1 ↦ ?_, fun hn ↦
    QuantumLatinSquareOn.le_maxNonclassicalMOQLS (existsNonclassicalMOQLS_one_of_four_le hn)⟩
  obtain ⟨t, ht_mem⟩ : ∃ t, QuantumLatinSquareOn.ExistsNonclassicalMOQLS t n :=
    ⟨_, QuantumLatinSquareOn.existsNonclassicalMOQLS_maxNonclassicalMOQLS h1⟩
  by_contra hlt
  exact not_existsNonclassicalMOQLS_of_le_three (by omega) t ht_mem

/-! ### Classical prime-power MOQLS helpers -/

/-- Any complete set of `n - 1` mutually orthogonal Latin squares of order `n` induces `n - 1`
mutually orthogonal quantum Latin squares of order `n`. -/
theorem existsMOQLS_of_existsCompleteMOLS {n : ℕ} (h : LatinSquare.ExistsCompleteMOLS n) :
    QuantumLatinSquareOn.ExistsMOQLS (n - 1) n := by
  obtain ⟨L, hL⟩ := LatinSquare.existsCompleteMOLS_iff.mp h
  exact (QuantumLatinSquareOn.existsMOQLS_def (n - 1) n).mpr
    ⟨fun r ↦ QuantumLatinSquareOn.ofLatinSquare (L r),
      QuantumLatinSquareOn.areMutuallyOrthogonal_ofLatinSquare_iff.mpr hL⟩

/-- For every prime `p`, there exist `p - 1` mutually orthogonal quantum Latin squares of order
`p`. -/
theorem existsMOQLS_prime {p : ℕ} (hp : p.Prime) :
    QuantumLatinSquareOn.ExistsMOQLS (p - 1) p :=
  existsMOQLS_of_existsCompleteMOLS (LatinSquare.existsCompleteMOLS_of_prime hp)

/-- For every prime power `p ^ k` (`k ≠ 0`), there exist `p ^ k - 1` mutually orthogonal quantum
Latin squares of order `p ^ k`. -/
theorem existsMOQLS_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    QuantumLatinSquareOn.ExistsMOQLS (p ^ k - 1) (p ^ k) :=
  existsMOQLS_of_existsCompleteMOLS (LatinSquare.existsCompleteMOLS_of_prime_pow hp hk)

/-! ### Unconditional odd-order `2`-MOQLS existence (`n ≥ 7`) and pair/triple thresholds -/

/-- Any odd integer `n ≥ 3` that is not a prime power splits as a product `a * b = n` of two
odd integers `3 ≤ a < n` and `3 ≤ b < n`. -/
private lemma exists_odd_mul_factor {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) (hnpp : ¬ IsPrimePow n) :
    ∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ a < n ∧ b < n ∧ Odd a ∧ Odd b ∧ a * b = n := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp2 : p ≠ 2 := fun h2 ↦ hodd.not_two_dvd_nat (h2 ▸ hp_dvd)
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by obtain ⟨r, hr⟩ := hp_odd; have := hp.two_le; omega
  set k := n.factorization p
  have hk_pos : 0 < k := hp.factorization_pos_of_dvd (by omega) hp_dvd
  set q := ordProj[p] n
  set m := ordCompl[p] n
  have hqm : q * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hq_eq : q = p ^ k := rfl
  have hq_odd : Odd q := hq_eq ▸ hp_odd.pow
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
      _ = q := hq_eq.symm
  have hm_dvd : m ∣ n := ⟨q, by rw [mul_comm, hqm]⟩
  have hm_odd : Odd m := hodd.of_dvd_nat hm_dvd
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    apply hnpp
    rw [isPrimePow_nat_iff]
    refine ⟨p, k, hp, hk_pos, ?_⟩
    rw [← hq_eq, ← hqm, hm1, mul_one]
  have hm3 : 3 ≤ m := by obtain ⟨r, hr⟩ := hm_odd; omega
  have hq_lt : q < n := by
    calc q = q * 1 := (mul_one q).symm
      _ < q * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = n := hqm
  have hm_lt : m < n := by
    calc m = 1 * m := (one_mul m).symm
      _ < q * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = n := hqm
  exact ⟨q, m, hq3, hm3, hq_lt, hm_lt, hq_odd, hm_odd, hqm⟩

/-- Every odd integer `n ≥ 3` admits a pair of mutually orthogonal quantum Latin squares. -/
theorem existsMOQLS_two_of_odd {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n) :
    QuantumLatinSquareOn.ExistsMOQLS 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      exact (existsMOQLS_prime_pow hp hk_pos.ne').mono (by omega)
    · obtain ⟨a, b, ha3, hb3, han, hbn, ha_odd, hb_odd, hab⟩ :=
        exists_odd_mul_factor hn3 hodd hpp
      have hprod := (existsNonclassicalMOQLS_mul_of_min_ge_two (by omega : 2 ≤ a)
        (by omega : 2 ≤ b) (ih a han ha3 ha_odd) (ih b hbn hb3 hb_odd) (by omega)).existsMOQLS
      simpa only [min_self, hab] using hprod

/-- Unconditional existence of a non-classical pair of mutually orthogonal quantum Latin squares
of order `n` for every odd integer `n ≥ 7`, proved by combining the odd prime-power construction
(`exists_moqls_odd_prime_pow`) with the twisted Kronecker product
(`existsNonclassicalMOQLS_mul_of_min_ge_two`). -/
theorem existsNonclassicalMOQLS_two_of_odd {n : ℕ} (hn7 : 7 ≤ n) (hodd : Odd n) :
    QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 n := by
  by_cases hpp : IsPrimePow n
  · obtain ⟨F, hF_orth, r₀, hr₀_nc, -⟩ := exists_moqls_odd_prime_pow hpp hodd hn7
    let z₀ : Fin ((n - 3) / 2) := ⟨0, by omega⟩
    let z₁ : Fin ((n - 3) / 2) := ⟨1, by omega⟩
    let r₁ : Fin ((n - 3) / 2) := if r₀ = z₀ then z₁ else z₀
    have hr₀₁ : r₀ ≠ r₁ := by
      dsimp only [r₁, z₀, z₁]
      split_ifs with h0
      · subst h0; intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
      · exact h0
    let G : Fin 2 → QuantumLatinSquareOn (Fin n) := fun i ↦ if i.val = 0 then F r₀ else F r₁
    refine (QuantumLatinSquareOn.existsNonclassicalMOQLS_def 2 n).mpr ⟨G, ?_, ?_⟩
    · rw [QuantumLatinSquareOn.areMutuallyOrthogonal_iff]
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa only [G, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] using
          QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF_orth hr₀₁
      · simpa only [G, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] using
          QuantumLatinSquareOn.areMutuallyOrthogonal_iff.mp hF_orth hr₀₁.symm
      · exact absurd rfl hij
    · intro hC
      exact hr₀_nc (by
        simpa only [G, Fin.val_zero, ↓reduceIte] using
          (QuantumLatinSquareOn.isClassicalFamily_iff_forall_isClassical.mp hC) 0)
  · obtain ⟨a, b, ha3, hb3, _, _, ha_odd, hb_odd, hab⟩ :=
      exists_odd_mul_factor (by omega) hodd hpp
    have hprod := existsNonclassicalMOQLS_mul_of_min_ge_two (by omega : 2 ≤ a) (by omega : 2 ≤ b)
      (existsMOQLS_two_of_odd ha3 ha_odd) (existsMOQLS_two_of_odd hb3 hb_odd) (by omega)
    simpa only [min_self, hab] using hprod

/-- Unconditional non-existence of non-classical `2`-MOQLS for `n ≤ 4`, combining small-order
classicality for `n ≤ 3` with `maxNonclassicalMOQLS 4 = 1`. -/
theorem not_existsNonclassicalMOQLS_two_of_le_four {n : ℕ} (hn : n ≤ 4) :
    ¬ QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 n := by
  rcases Nat.lt_or_eq_of_le hn with hlt | rfl
  · exact not_existsNonclassicalMOQLS_of_le_three (by omega) 2
  · intro h2
    have hle : 2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 4 :=
      QuantumLatinSquareOn.le_maxNonclassicalMOQLS h2
    rw [maxNonclassicalMOQLS_four] at hle
    omega

/-- Assuming the unrefereed-preprint results for order `5` (`arXiv:2507.20154`), order `6`
(`arXiv:2603.02334`), and even orders `n ≥ 8` (`arXiv:2507.20154`) — with all odd orders `n ≥ 7`
proved unconditionally via `existsNonclassicalMOQLS_two_of_odd` — a non-classical pair of
mutually orthogonal quantum Latin squares of order `n` exists if and only if `7 ≤ n`. -/
theorem existsNonclassicalMOQLS_two_iff
    (h5 : ¬ QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 5)
    (h6 : ¬ QuantumLatinSquareOn.ExistsMOQLS 2 6)
    (heven : ∀ n : ℕ, 8 ≤ n → Even n → QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 n)
    (n : ℕ) :
    QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 n ↔ 7 ≤ n := by
  constructor
  · intro h2
    by_contra hlt
    have hle6 : n ≤ 6 := by omega
    rcases le_or_gt n 4 with hle4 | hgt4
    · exact not_existsNonclassicalMOQLS_two_of_le_four hle4 h2
    · have h56 : n = 5 ∨ n = 6 := by omega
      rcases h56 with rfl | rfl
      · exact h5 h2
      · exact h6 h2.existsMOQLS
  · intro hn7
    rcases Nat.even_or_odd n with he | ho
    · have hn8 : 8 ≤ n := by obtain ⟨k, rfl⟩ := he; omega
      exact heven n hn8 he
    · exact existsNonclassicalMOQLS_two_of_odd hn7 ho

/-- Assuming the unrefereed-preprint results for order `5` (`arXiv:2507.20154`), order `6`
(`arXiv:2603.02334`), and even orders `n ≥ 8` (`arXiv:2507.20154`), `2 ≤ maxNonclassicalMOQLS n`
holds if and only if `7 ≤ n`. -/
theorem two_le_maxNonclassicalMOQLS_iff
    (h5 : ¬ QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 5)
    (h6 : ¬ QuantumLatinSquareOn.ExistsMOQLS 2 6)
    (heven : ∀ n : ℕ, 8 ≤ n → Even n → QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 n)
    (n : ℕ) :
    2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS n ↔ 7 ≤ n := by
  refine ⟨fun h2 ↦ ?_, fun hn7 ↦ QuantumLatinSquareOn.le_maxNonclassicalMOQLS
    ((existsNonclassicalMOQLS_two_iff h5 h6 heven n).mpr hn7)⟩
  have hm := QuantumLatinSquareOn.existsNonclassicalMOQLS_maxNonclassicalMOQLS
    (by omega : 1 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS n)
  by_contra hlt
  have hn2 : ¬ QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 n :=
    fun hc ↦ hlt ((existsNonclassicalMOQLS_two_iff h5 h6 heven n).mp hc)
  exact QuantumLatinSquareOn.not_existsNonclassicalMOQLS_of_le (by omega) h2 hn2 hm

/-- Lower bound `3 ≤ maxNonclassicalMOQLS n` for `n ≥ 16` from the unrefereed-preprint
non-classical triple construction (`arXiv:2507.20154`). -/
theorem three_le_maxNonclassicalMOQLS_of_sixteen_le
    (h16 : ∀ n : ℕ, 16 ≤ n → QuantumLatinSquareOn.ExistsNonclassicalMOQLS 3 n)
    {n : ℕ} (hn : 16 ≤ n) :
    3 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS n :=
  QuantumLatinSquareOn.le_maxNonclassicalMOQLS (h16 n hn)

/-! ### Exact and interval bounds on `maxNonclassicalMOQLS n` (`2 ≤ n ≤ 17`) -/

/-- Exact value `maxNonclassicalMOQLS 2 = 0`. -/
theorem maxNonclassicalMOQLS_two : QuantumLatinSquareOn.maxNonclassicalMOQLS 2 = 0 :=
  QuantumLatinSquareOn.maxNonclassicalMOQLS_two

/-- Unconditional interval bounds `1 ≤ maxNonclassicalMOQLS 5 ≤ 2`. -/
theorem unconditional_bounds_five :
    1 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 5 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 5 ≤ 2 :=
  ⟨(one_le_maxNonclassicalMOQLS_iff 5).mpr (by decide), maxNonclassicalMOQLS_le_sub_three 5⟩

/-- Exact value `maxNonclassicalMOQLS 5 = 1` assuming no non-classical `2`-MOQLS of order `5`
exists (`arXiv:2507.20154`). -/
theorem maxNonclassicalMOQLS_five
    (h5 : ¬ QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 5) :
    QuantumLatinSquareOn.maxNonclassicalMOQLS 5 = 1 := by
  refine le_antisymm ?_ unconditional_bounds_five.1
  refine QuantumLatinSquareOn.maxNonclassicalMOQLS_le_of_forall_classical fun t ht F hF ↦ ?_
  by_contra hnc
  exact QuantumLatinSquareOn.not_existsNonclassicalMOQLS_of_le (by decide) (by omega) h5
    ((QuantumLatinSquareOn.existsNonclassicalMOQLS_def t 5).mpr ⟨F, hF, hnc⟩)

/-- Unconditional interval bounds `1 ≤ maxNonclassicalMOQLS 6 ≤ 3`. -/
theorem unconditional_bounds_six :
    1 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 6 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 6 ≤ 3 :=
  ⟨(one_le_maxNonclassicalMOQLS_iff 6).mpr (by decide), maxNonclassicalMOQLS_le_sub_three 6⟩

/-- Exact value `maxNonclassicalMOQLS 6 = 1` assuming no `2`-MOQLS of order `6` exists
(`arXiv:2603.02334`). -/
theorem maxNonclassicalMOQLS_six
    (h6 : ¬ QuantumLatinSquareOn.ExistsMOQLS 2 6) :
    QuantumLatinSquareOn.maxNonclassicalMOQLS 6 = 1 := by
  refine le_antisymm ?_ unconditional_bounds_six.1
  refine QuantumLatinSquareOn.maxNonclassicalMOQLS_le_of_forall_classical fun t ht F hF ↦ ?_
  exfalso
  exact h6 (((QuantumLatinSquareOn.existsMOQLS_def t 6).mpr ⟨F, hF⟩).mono (by omega))

/-- Unconditional interval bounds `2 ≤ maxNonclassicalMOQLS 7 ≤ 4`, obtained from prime order
`q = 7` with proper divisor `d = 3` of `q - 1` and `maxNonclassicalMOQLS 7 ≤ 7 - 3`. -/
theorem bounds_seven :
    2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 7 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 7 ≤ 4 :=
  ⟨sub_one_le_maxNonclassicalMOQLS_of_prime_pow (d := 3)
      ((isPrimePow_nat_iff 7).mpr ⟨7, 1, by decide, by decide, by norm_num⟩)
      (by decide) (by decide) (by decide),
    maxNonclassicalMOQLS_le_sub_three 7⟩

/-- Interval bounds `2 ≤ maxNonclassicalMOQLS 8 ≤ 5`, combining the order-`8` non-classical
pair existence (`arXiv:2507.20154`) with `maxNonclassicalMOQLS 8 ≤ 8 - 3`. -/
theorem bounds_eight (h8 : QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 8) :
    2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 8 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 8 ≤ 5 :=
  ⟨QuantumLatinSquareOn.le_maxNonclassicalMOQLS h8, maxNonclassicalMOQLS_le_sub_three 8⟩

/-- Unconditional interval bounds `3 ≤ maxNonclassicalMOQLS 9 ≤ 6`, obtained from prime power
`q = 9 = 3 ^ 2` with proper divisor `d = 4` of `q - 1` and `maxNonclassicalMOQLS 9 ≤ 9 - 3`. -/
theorem bounds_nine :
    3 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 9 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 9 ≤ 6 :=
  ⟨sub_one_le_maxNonclassicalMOQLS_of_prime_pow (d := 4)
      ((isPrimePow_nat_iff 9).mpr ⟨3, 2, by decide, by decide, by norm_num⟩)
      (by decide) (by decide) (by decide),
    maxNonclassicalMOQLS_le_sub_three 9⟩

/-- Interval bounds `2 ≤ maxNonclassicalMOQLS 10 ≤ 7`, combining the order-`10` non-classical
pair existence (`arXiv:2507.20154`) with `maxNonclassicalMOQLS 10 ≤ 10 - 3`. -/
theorem bounds_ten (h10 : QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 10) :
    2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 10 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 10 ≤ 7 :=
  ⟨QuantumLatinSquareOn.le_maxNonclassicalMOQLS h10, maxNonclassicalMOQLS_le_sub_three 10⟩

/-- Unconditional interval bounds `4 ≤ maxNonclassicalMOQLS 11 ≤ 8`, obtained from prime order
`q = 11` with proper divisor `d = 5` of `q - 1` and `maxNonclassicalMOQLS 11 ≤ 11 - 3`. -/
theorem bounds_eleven :
    4 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 11 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 11 ≤ 8 :=
  ⟨sub_one_le_maxNonclassicalMOQLS_of_prime_pow (d := 5)
      ((isPrimePow_nat_iff 11).mpr ⟨11, 1, by decide, by decide, by norm_num⟩)
      (by decide) (by decide) (by decide),
    maxNonclassicalMOQLS_le_sub_three 11⟩

/-- Unconditional interval bounds `2 ≤ maxNonclassicalMOQLS 12 ≤ 9`, combining the twisted product
`12 = 3 * 4` (`2` MOQLS of order `3` and `3` MOQLS of order `4`) with
`maxNonclassicalMOQLS 12 ≤ 12 - 3`. -/
theorem bounds_twelve :
    2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 12 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 12 ≤ 9 :=
  ⟨by
      have h3 : QuantumLatinSquareOn.ExistsMOQLS 2 3 := existsMOQLS_prime (p := 3) (by decide)
      have h4 : QuantumLatinSquareOn.ExistsMOQLS 3 4 :=
        existsMOQLS_prime_pow (p := 2) (k := 2) (by decide) (by decide)
      simpa using le_maxNonclassicalMOQLS_mul (n₁ := 3) (n₂ := 4)
        (by decide) (by decide) h3 h4 (by decide),
    maxNonclassicalMOQLS_le_sub_three 12⟩

/-- Unconditional interval bounds `5 ≤ maxNonclassicalMOQLS 13 ≤ 10`, obtained from prime order
`q = 13` with proper divisor `d = 6` of `q - 1` and `maxNonclassicalMOQLS 13 ≤ 13 - 3`. -/
theorem bounds_thirteen :
    5 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 13 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 13 ≤ 10 :=
  ⟨sub_one_le_maxNonclassicalMOQLS_of_prime_pow (d := 6)
      ((isPrimePow_nat_iff 13).mpr ⟨13, 1, by decide, by decide, by norm_num⟩)
      (by decide) (by decide) (by decide),
    maxNonclassicalMOQLS_le_sub_three 13⟩

/-- Interval bounds `2 ≤ maxNonclassicalMOQLS 14 ≤ 11`, combining the order-`14` non-classical
pair existence (`arXiv:2507.20154`) with `maxNonclassicalMOQLS 14 ≤ 14 - 3`. -/
theorem bounds_fourteen (h14 : QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 14) :
    2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 14 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 14 ≤ 11 :=
  ⟨QuantumLatinSquareOn.le_maxNonclassicalMOQLS h14, maxNonclassicalMOQLS_le_sub_three 14⟩

/-- Unconditional interval bounds `2 ≤ maxNonclassicalMOQLS 15 ≤ 12`, combining the twisted product
`15 = 3 * 5` (`2` MOQLS of order `3` and `4` MOQLS of order `5`) with
`maxNonclassicalMOQLS 15 ≤ 15 - 3`. -/
theorem bounds_fifteen :
    2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 15 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 15 ≤ 12 :=
  ⟨by
      have h3 : QuantumLatinSquareOn.ExistsMOQLS 2 3 := existsMOQLS_prime (p := 3) (by decide)
      have h5 : QuantumLatinSquareOn.ExistsMOQLS 4 5 := existsMOQLS_prime (p := 5) (by decide)
      simpa using le_maxNonclassicalMOQLS_mul (n₁ := 3) (n₂ := 5)
        (by decide) (by decide) h3 h5 (by decide),
    maxNonclassicalMOQLS_le_sub_three 15⟩

/-- Unconditional interval bounds `4 ≤ maxNonclassicalMOQLS 16 ≤ 13`, obtained from prime power
`q = 16 = 2 ^ 4` with proper divisor `d = 5` of `q - 1` and `maxNonclassicalMOQLS 16 ≤ 16 - 3`. -/
theorem bounds_sixteen :
    4 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 16 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 16 ≤ 13 :=
  ⟨sub_one_le_maxNonclassicalMOQLS_of_prime_pow (d := 5)
      ((isPrimePow_nat_iff 16).mpr ⟨2, 4, by decide, by decide, by norm_num⟩)
      (by decide) (by decide) (by decide),
    maxNonclassicalMOQLS_le_sub_three 16⟩

/-- Unconditional interval bounds `7 ≤ maxNonclassicalMOQLS 17 ≤ 14`, obtained from prime order
`q = 17` with proper divisor `d = 8` of `q - 1` and `maxNonclassicalMOQLS 17 ≤ 17 - 3`. -/
theorem bounds_seventeen :
    7 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS 17 ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS 17 ≤ 14 :=
  ⟨sub_one_le_maxNonclassicalMOQLS_of_prime_pow (d := 8)
      ((isPrimePow_nat_iff 17).mpr ⟨17, 1, by decide, by decide, by norm_num⟩)
      (by decide) (by decide) (by decide),
    maxNonclassicalMOQLS_le_sub_three 17⟩

/-- Unconditional interval bounds `2 ≤ maxNonclassicalMOQLS n ≤ n - 2` for every odd integer
`n ≥ 7`. -/
theorem old_bounds_seven_le_of_odd {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS n ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS n ≤ n - 2 :=
  ⟨QuantumLatinSquareOn.le_maxNonclassicalMOQLS (existsNonclassicalMOQLS_two_of_odd hn hodd),
    maxNonclassicalMOQLS_le_sub_two n⟩

/-- Previously known interval bounds `2 ≤ maxNonclassicalMOQLS n ≤ n - 2` for all `n ≥ 7`,
combining `existsNonclassicalMOQLS_two_of_odd` (for odd `n`) with the even-order non-classical
pair construction (`arXiv:2507.20154`). -/
theorem old_bounds_seven_le
    (heven : ∀ n : ℕ, 8 ≤ n → Even n → QuantumLatinSquareOn.ExistsNonclassicalMOQLS 2 n)
    {n : ℕ} (hn : 7 ≤ n) :
    2 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS n ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS n ≤ n - 2 := by
  refine ⟨QuantumLatinSquareOn.le_maxNonclassicalMOQLS ?_, maxNonclassicalMOQLS_le_sub_two n⟩
  rcases Nat.even_or_odd n with he | ho
  · have hn8 : 8 ≤ n := by obtain ⟨k, rfl⟩ := he; omega
    exact heven n hn8 he
  · exact existsNonclassicalMOQLS_two_of_odd hn ho

/-- Previously known interval bounds `3 ≤ maxNonclassicalMOQLS n ≤ n - 2` for all `n ≥ 16`,
combining the non-classical triple construction (`arXiv:2507.20154`) with
`maxNonclassicalMOQLS n ≤ n - 2`. -/
theorem old_bounds_sixteen_le
    (h16 : ∀ n : ℕ, 16 ≤ n → QuantumLatinSquareOn.ExistsNonclassicalMOQLS 3 n)
    {n : ℕ} (hn : 16 ≤ n) :
    3 ≤ QuantumLatinSquareOn.maxNonclassicalMOQLS n ∧
      QuantumLatinSquareOn.maxNonclassicalMOQLS n ≤ n - 2 :=
  ⟨three_le_maxNonclassicalMOQLS_of_sixteen_le h16 hn, maxNonclassicalMOQLS_le_sub_two n⟩

end Papers.arxiv_2607_12933

end
