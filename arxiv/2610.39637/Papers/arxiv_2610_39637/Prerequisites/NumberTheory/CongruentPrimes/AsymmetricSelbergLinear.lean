module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.CongruentPrimes.SelbergTupleInversion

/-!
# Asymmetric Fixed-Coordinate Möbius Inversion for the $S_2$ Selberg Linear Form

This module removes the coordinate-insertion symmetry hypothesis from the multidimensional $S_2$
Selberg linear-form Möbius inversion of
`PaperLib.NumberTheory.CongruentPrimes.SelbergTupleInversion` under standard Lean axioms.

Removing symmetry is essential for two-point Paley–Zygmund upper-sieve completions and
heterogeneous block-structured Selberg sieve weights $y : (\mathrm{Fin}\,(d + 1) \to \mathbb{N})
\to \mathbb{R}$ where coordinates from distinct blocks carry distinct cutoff radii and cannot be
permuted symmetrically:

1. **Asymmetric fixed-coordinate $S_2$ Möbius inversion**
   (`Nat.selbergS2LinearForm_insertNth_eq`): expresses `Nat.selbergS2LinearForm W R y j a'` in
   terms of $y(j.\mathrm{insertNth}\,r_0\,(a' \cdot m'))$ for any function
   $y : (\mathrm{Fin}\,(d + 1) \to \mathbb{N}) \to \mathbb{R}$ supported on
   `Nat.selbergSupportFinset (d + 1) W R`, without assuming `Fin.snoc` symmetry.
2. **Asymmetric evaluation witness** (`Nat.selbergS2LinearForm_insertNth_witness`): concrete
   non-symmetric weight on `Fin 2 → ℕ` verifying non-vacuity outside the symmetric regime.

## Main declarations

- `Nat.selbergS2LinearForm_insertNth_eq`: exact Möbius inversion of `Nat.selbergS2LinearForm` at
  coordinate $j$ without symmetry assumptions.
- `Nat.selbergS2LinearForm_insertNth_witness`: explicit asymmetric $2$-dimensional evaluation and
  non-symmetry witness.
-/

public section

namespace Nat

open scoped ArithmeticFunction.Moebius

private lemma mem_sqfreeCoprimeFinset_of_prod {ι : Type*} [Fintype ι] {W R : ℕ} {v : ι → ℕ}
    (hlt : (∏ i, v i) < R) (hsq : Squarefree (∏ i, v i)) (hcop : (∏ i, v i).Coprime W)
    (i : ι) : v i ∈ sqfreeCoprimeFinset W R := by
  have hdvd : v i ∣ ∏ j, v j := Finset.dvd_prod_of_mem v (Finset.mem_univ i)
  have hpos : 1 ≤ ∏ j, v j := Nat.pos_of_ne_zero hsq.ne_zero
  have hvi_sq : Squarefree (v i) := hsq.squarefree_of_dvd hdvd
  exact mem_sqfreeCoprimeFinset_iff.mpr
    ⟨Nat.pos_of_ne_zero hvi_sq.ne_zero, (Nat.le_of_dvd hpos hdvd).trans hlt.le,
      hvi_sq, hcop.coprime_dvd_left hdvd⟩

private lemma mem_selbergSupportFinset_of_dvd {k W R : ℕ} {a v : Fin k → ℕ}
    (hv : v ∈ selbergSupportFinset k W R) (hdvd : ∀ i, a i ∣ v i) :
    a ∈ selbergSupportFinset k W R := by
  rw [mem_selbergSupportFinset_iff] at hv ⊢
  have hprod_dvd : (∏ i, a i) ∣ (∏ i, v i) := Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hdvd i
  have hv_pos : 1 ≤ ∏ i, v i := Nat.pos_of_ne_zero hv.2.1.ne_zero
  exact ⟨(Nat.le_of_dvd hv_pos hprod_dvd).trans_lt hv.1,
    hv.2.1.squarefree_of_dvd hprod_dvd, hv.2.2.coprime_dvd_left hprod_dvd⟩

private lemma insertNth_one_mem_selbergSupportFinset_iff {d W R : ℕ} (j : Fin (d + 1))
    (v' : Fin d → ℕ) :
    j.insertNth 1 v' ∈ selbergSupportFinset (d + 1) W R ↔
      v' ∈ selbergSupportFinset d W R := by
  have hprod : (∏ l : Fin (d + 1), j.insertNth 1 v' l) = ∏ i : Fin d, v' i := by
    rw [Fin.prod_univ_succAbove (j.insertNth 1 v') j, j.insertNth_apply_same, one_mul]
    exact Finset.prod_congr rfl fun i _ ↦ by simp only [Fin.insertNth_apply_succAbove]
  simp only [mem_selbergSupportFinset_iff, hprod]

private lemma sum_divisors_moebius_mul_div_totient_of_squarefree {q : ℕ} (hq : Squarefree q) :
    ∑ t ∈ q.divisors, (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ) =
      (μ q : ℝ) / (q.totient : ℝ) := by
  let g : ArithmeticFunction ℝ :=
    ⟨fun t ↦ if t = 0 then 0 else (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ), rfl⟩
  have hg_mult : g.IsMultiplicative := by
    refine ⟨by simp [g], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0; · simp [g]
    rcases eq_or_ne b 0 with rfl | hb0; · simp [g]
    have hmu : (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
    simp only [g, ArithmeticFunction.coe_mk, ha0, hb0, mul_ne_zero ha0 hb0, ↓reduceIte,
      hmu, Nat.totient_mul hab, Nat.cast_mul]
    ring
  have hsum : ∑ t ∈ q.divisors, (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ) =
      ∑ t ∈ q.divisors, g t :=
    Finset.sum_congr rfl fun t ht ↦ by simp [g, (Nat.pos_of_mem_divisors ht).ne']
  rw [hsum, ← hg_mult.prodPrimeFactors_one_add_of_squarefree hq]
  let h : ArithmeticFunction ℝ :=
    ⟨fun t ↦ if t = 0 then 0 else (μ t : ℝ) / (t.totient : ℝ), rfl⟩
  have hh_mult : h.IsMultiplicative := by
    refine ⟨by simp [h], fun {a b} hab ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha0; · simp [h]
    rcases eq_or_ne b 0 with rfl | hb0; · simp [h]
    have hmu : (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
    simp only [h, ArithmeticFunction.coe_mk, ha0, hb0, mul_ne_zero ha0 hb0, ↓reduceIte,
      hmu, Nat.totient_mul hab, Nat.cast_mul]
    ring
  have hprod_q : ∏ p ∈ q.primeFactors, h p = h q := by
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hq]
    exact (hh_mult.map_prod id q.primeFactors fun p hp p' hp' hne ↦
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hp')).mpr hne).symm
  have hhq : h q = (μ q : ℝ) / (q.totient : ℝ) := by simp [h, hq.ne_zero]
  rw [← hhq, ← hprod_q]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpp.two_le; omega)
  simp only [g, h, ArithmeticFunction.coe_mk, hpp.ne_zero, ↓reduceIte,
    ArithmeticFunction.moebius_apply_prime hpp, Int.cast_neg, Int.cast_one, totient_prime hpp]
  rw [show (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]; ring]
  field_simp [hp1_ne]
  ring

private lemma divisors_filter_dvd_eq_image {r a : ℕ} (hr0 : r ≠ 0) (har : a ∣ r) :
    r.divisors.filter (a ∣ ·) = (r / a).divisors.image (a * ·) := by
  have ha0 : a ≠ 0 := fun h ↦ hr0 (by simpa [h] using har)
  have hq0 : r / a ≠ 0 := fun h ↦ hr0 (by rw [← Nat.mul_div_cancel' har, h, mul_zero])
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, hr0, hq0, ne_eq,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩⟩
    refine ⟨t, ?_, rfl⟩
    have hmul : a * t ∣ a * (r / a) := by rwa [Nat.mul_div_cancel' har]
    exact (mul_dvd_mul_iff_left ha0).mp hmul
  · rintro ⟨t, htd, rfl⟩
    refine ⟨?_, dvd_mul_right a t⟩
    calc a * t ∣ a * (r / a) := mul_dvd_mul_left a htd
      _ = r := Nat.mul_div_cancel' har

private lemma sum_divisors_filter_dvd_moebius_mul_div_totient_of_squarefree {r a : ℕ}
    (hr : Squarefree r) (har : a ∣ r) :
    ∑ d ∈ r.divisors.filter (a ∣ ·), (μ d : ℝ) * (d : ℝ) / (d.totient : ℝ) =
      (μ r : ℝ) * (a : ℝ) / (r.totient : ℝ) := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have ha0 : a ≠ 0 := fun h ↦ hr0 (by simpa [h] using har)
  set q := r / a
  have hmul : a * q = r := Nat.mul_div_cancel' har
  have hsq_aq := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hr)
  rw [divisors_filter_dvd_eq_image hr0 har,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ ha0 h)]
  have hterm : ∀ t ∈ q.divisors,
      (μ (a * t) : ℝ) * ((a * t : ℕ) : ℝ) / ((a * t).totient : ℝ) =
        ((μ a : ℝ) * (a : ℝ) / (a.totient : ℝ)) *
          ((μ t : ℝ) * (t : ℝ) / (t.totient : ℝ)) := fun t ht ↦ by
    have hcop_at : a.Coprime t := hsq_aq.1.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
    have hmu : (μ (a * t) : ℝ) = (μ a : ℝ) * (μ t : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_at
    rw [hmu, Nat.totient_mul hcop_at, Nat.cast_mul, Nat.cast_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_divisors_moebius_mul_div_totient_of_squarefree hsq_aq.2.2]
  have hmu_r : (μ r : ℝ) = (μ a : ℝ) * (μ q : ℝ) := by
    rw [← hmul]
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hsq_aq.1
  have htot_r : (r.totient : ℝ) = (a.totient : ℝ) * (q.totient : ℝ) := by
    rw [← hmul, Nat.totient_mul hsq_aq.1, Nat.cast_mul]
  rw [hmu_r, htot_r]
  ring

/-- Exact Möbius inversion of `Nat.selbergS2LinearForm` at coordinate $j$ for an arbitrary
(not necessarily symmetric) weight $y : (\mathrm{Fin}\,(d + 1) \to \mathbb{N}) \to \mathbb{R}$
supported on `Nat.selbergSupportFinset (d + 1) W R`, whenever $1 \le a'_i$ for all $i$. -/
theorem selbergS2LinearForm_insertNth_eq {d W R : ℕ} {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 → (∏ i, r i) < R ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime W)
    (j : Fin (d + 1)) {a' : Fin d → ℕ} (ha'_pos : ∀ i, 1 ≤ a' i) :
    selbergS2LinearForm W R y j a' =
      (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
        ∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
          (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
            ∑ r₀ ∈ sqfreeCoprimeFinset W R,
              y (j.insertNth r₀ (fun i ↦ a' i * m' i)) / (r₀.totient : ℝ) := by
  by_cases ha' : a' ∈ selbergSupportFinset d W R
  · rw [selbergS2LinearForm_def]
    have hterm : ∀ v' ∈ selbergSupportFinset d W R,
        (if ∀ i, a' i ∣ v' i then
          selbergTupleLambda W R y (j.insertNth 1 v') / ∏ i, ((v' i).totient : ℝ) else 0) =
          ∑ r ∈ selbergSupportFinset (d + 1) W R,
            if (∀ i, a' i ∣ v' i) ∧ (∀ i, v' i ∣ r (j.succAbove i)) then
              (∏ i : Fin d, (μ (v' i) : ℝ) * (v' i : ℝ) / ((v' i).totient : ℝ)) *
                (y r / ∏ l : Fin (d + 1), ((r l).totient : ℝ))
            else 0 := by
      intro v' hv'
      have hv_ins : j.insertNth 1 v' ∈ selbergSupportFinset (d + 1) W R :=
        (insertNth_one_mem_selbergSupportFinset_iff j v').mpr hv'
      have hprod_mu :
          (∏ l : Fin (d + 1),
            (μ (j.insertNth (α := fun _ ↦ ℕ) 1 v' l) : ℝ) *
              ((j.insertNth (α := fun _ ↦ ℕ) 1 v' l : ℕ) : ℝ)) =
          ∏ i : Fin d, (μ (v' i) : ℝ) * (v' i : ℝ) := by
        rw [Fin.prod_univ_succAbove _ j, j.insertNth_apply_same]
        simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one,
          one_mul, Fin.insertNth_apply_succAbove]
      have hdvd_ins : ∀ r : Fin (d + 1) → ℕ,
          (∀ l, j.insertNth (α := fun _ ↦ ℕ) 1 v' l ∣ r l) ↔
            ∀ i, v' i ∣ r (j.succAbove i) := fun r ↦ by
        refine ⟨fun h i ↦ by simpa only [Fin.insertNth_apply_succAbove] using h (j.succAbove i),
          fun h ↦ j.succAboveCases (by rw [j.insertNth_apply_same]; exact one_dvd _) fun i ↦ by
            simpa only [Fin.insertNth_apply_succAbove] using h i⟩
      by_cases hav : ∀ i, a' i ∣ v' i
      · rw [ite_eq_left hav, selbergTupleLambda_def, ite_eq_left hv_ins, hprod_mu,
          mul_div_right_comm, ← Finset.prod_div_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hvr : ∀ i, v' i ∣ r (j.succAbove i) <;> simp [hdvd_ins r, hav, hvr]
      · simp [hav]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hr_eval : ∀ r ∈ selbergSupportFinset (d + 1) W R,
        (∑ v' ∈ selbergSupportFinset d W R,
          if (∀ i, a' i ∣ v' i) ∧ (∀ i, v' i ∣ r (j.succAbove i)) then
            (∏ i : Fin d, (μ (v' i) : ℝ) * (v' i : ℝ) / ((v' i).totient : ℝ)) *
              (y r / ∏ l : Fin (d + 1), ((r l).totient : ℝ))
          else 0) =
          if ∀ i, a' i ∣ r (j.succAbove i) then
            (∏ i : Fin d, (μ (r (j.succAbove i)) : ℝ) * (a' i : ℝ) /
              ((r (j.succAbove i)).totient : ℝ) ^ 2) * (y r / ((r j).totient : ℝ))
          else 0 := by
      intro r hr
      have hr_iff := mem_selbergSupportFinset_iff.mp hr
      have hr_pi : ∀ l, r l ∈ sqfreeCoprimeFinset W R :=
        fun l ↦ mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 l
      let r' : Fin d → ℕ := fun i ↦ r (j.succAbove i)
      have hr'_mem : r' ∈ selbergSupportFinset d W R := by
        rw [mem_selbergSupportFinset_iff]
        have hprod_dvd : (∏ i : Fin d, r' i) ∣ ∏ l : Fin (d + 1), r l := by
          rw [Fin.prod_univ_succAbove r j]; exact dvd_mul_left _ _
        exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hr_iff.2.1.ne_zero) hprod_dvd).trans_lt hr_iff.1,
          hr_iff.2.1.squarefree_of_dvd hprod_dvd, hr_iff.2.2.coprime_dvd_left hprod_dvd⟩
      by_cases har' : ∀ i, a' i ∣ r' i
      · have hfilter_eq : (selbergSupportFinset d W R).filter
            (fun v' ↦ (∀ i, a' i ∣ v' i) ∧ (∀ i, v' i ∣ r' i)) =
            Fintype.piFinset (fun i : Fin d ↦ (r' i).divisors.filter (a' i ∣ ·)) := by
          ext v'
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors]
          refine ⟨fun ⟨_, hav, hvr⟩ i ↦ ⟨⟨hvr i,
            (mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1.ne_zero⟩, hav i⟩,
            fun h ↦ ⟨mem_selbergSupportFinset_of_dvd hr'_mem (fun i ↦ (h i).1.1),
              fun i ↦ (h i).2, fun i ↦ (h i).1.1⟩⟩
        rw [ite_eq_left har', ← Finset.sum_filter, hfilter_eq, ← Finset.sum_mul,
          ← Finset.prod_univ_sum (t := fun i : Fin d ↦ (r' i).divisors.filter (a' i ∣ ·))
              (f := fun (_ : Fin d) (t : ℕ) ↦ (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ))]
        have h1d : ∀ i : Fin d,
            ∑ t ∈ (r' i).divisors.filter (a' i ∣ ·), (μ t : ℝ) * (t : ℝ) / (t.totient : ℝ) =
              (μ (r' i) : ℝ) * (a' i : ℝ) / ((r' i).totient : ℝ) := fun i ↦
          sum_divisors_filter_dvd_moebius_mul_div_totient_of_squarefree
            (mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1 (har' i)
        simp_rw [h1d]
        rw [Fin.prod_univ_succAbove (fun l ↦ ((r l).totient : ℝ)) j]
        have hprod_sq : (∏ i : Fin d, (μ (r' i) : ℝ) * (a' i : ℝ) / ((r' i).totient : ℝ)) *
            (y r / (((r j).totient : ℝ) * ∏ i : Fin d, ((r' i).totient : ℝ))) =
            (∏ i : Fin d, (μ (r' i) : ℝ) * (a' i : ℝ) / ((r' i).totient : ℝ) ^ 2) *
              (y r / ((r j).totient : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_pow]
          ring
        exact hprod_sq
      · rw [ite_eq_right har']
        exact Finset.sum_eq_zero fun v' _ ↦ ite_eq_right fun ⟨hav, hvr⟩ ↦
          har' fun i ↦ (hav i).trans (hvr i)
    rw [Finset.sum_congr rfl hr_eval, ← Finset.sum_filter]
    set Box := Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R) ×ˢ
      sqfreeCoprimeFinset W R
    have hbox_rhs : (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
        (∑ m' ∈ Fintype.piFinset (fun _ : Fin d ↦ sqfreeCoprimeFinset W R),
          (∏ i : Fin d, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
            ∑ r₀ ∈ sqfreeCoprimeFinset W R,
              y (j.insertNth r₀ (fun i ↦ a' i * m' i)) / (r₀.totient : ℝ)) =
        ∑ p ∈ Box,
          (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
            ((∏ i : Fin d, (μ (p.1 i) : ℝ) / ((p.1 i).totient : ℝ) ^ 2) *
              (y (j.insertNth p.2 (fun i ↦ a' i * p.1 i)) / (p.2.totient : ℝ))) := by
      rw [Finset.sum_product]
      simp_rw [Finset.mul_sum]
    rw [hbox_rhs]
    let fwd : (Fin (d + 1) → ℕ) → (Fin d → ℕ) × ℕ :=
      fun r ↦ (fun i ↦ r (j.succAbove i) / a' i, r j)
    let bwd : ((Fin d → ℕ) × ℕ) → (Fin (d + 1) → ℕ) :=
      fun p ↦ j.insertNth p.2 (fun i ↦ a' i * p.1 i)
    have hsub_img : ((selbergSupportFinset (d + 1) W R).filter
        (fun r ↦ ∀ i, a' i ∣ r (j.succAbove i))).image fwd ⊆ Box := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      rcases Finset.mem_filter.mp hr with ⟨hr_mem, har⟩
      have hr_iff := mem_selbergSupportFinset_iff.mp hr_mem
      have hr_pi : ∀ l, r l ∈ sqfreeCoprimeFinset W R :=
        fun l ↦ mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 l
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hr_pi j⟩
      have hri := mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))
      have hdiv_dvd : r (j.succAbove i) / a' i ∣ r (j.succAbove i) :=
        Nat.div_dvd_of_dvd (har i)
      exact mem_sqfreeCoprimeFinset_iff.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hri.1 (har i)) (ha'_pos i),
          (Nat.div_le_self _ _).trans hri.2.1,
          hri.2.2.1.squarefree_of_dvd hdiv_dvd,
          hri.2.2.2.coprime_dvd_left hdiv_dvd⟩
    have hfwd_inj : Set.InjOn fwd
        (((selbergSupportFinset (d + 1) W R).filter
          (fun r ↦ ∀ i, a' i ∣ r (j.succAbove i)) : Finset _) : Set _) := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      have h1 := congr_arg Prod.fst hfeq
      have h2 : r₁ j = r₂ j := congr_arg Prod.snd hfeq
      refine funext (j.succAboveCases h2 fun i ↦ ?_)
      have hd₁ := (Finset.mem_filter.mp hr₁).2 i
      have hd₂ := (Finset.mem_filter.mp hr₂).2 i
      have hqi : r₁ (j.succAbove i) / a' i = r₂ (j.succAbove i) / a' i := congr_fun h1 i
      rw [← Nat.mul_div_cancel' hd₁, hqi, Nat.mul_div_cancel' hd₂]
    have hterm_eq : ∀ r ∈ (selbergSupportFinset (d + 1) W R).filter
        (fun r ↦ ∀ i, a' i ∣ r (j.succAbove i)),
        (∏ i : Fin d, (μ (r (j.succAbove i)) : ℝ) * (a' i : ℝ) /
          ((r (j.succAbove i)).totient : ℝ) ^ 2) * (y r / ((r j).totient : ℝ)) =
        (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
          ((∏ i : Fin d, (μ ((fwd r).1 i) : ℝ) / (((fwd r).1 i).totient : ℝ) ^ 2) *
            (y (j.insertNth (fwd r).2 (fun i ↦ a' i * (fwd r).1 i)) /
              ((fwd r).2.totient : ℝ))) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_mem, har⟩
      have hr_iff := mem_selbergSupportFinset_iff.mp hr_mem
      have hr_pi : ∀ l, r l ∈ sqfreeCoprimeFinset W R :=
        fun l ↦ mem_sqfreeCoprimeFinset_of_prod hr_iff.1 hr_iff.2.1 hr_iff.2.2 l
      have hr_recons : j.insertNth (r j) (fun i ↦ a' i * (r (j.succAbove i) / a' i)) = r := by
        refine funext (j.succAboveCases (j.insertNth_apply_same _ _) fun i ↦ ?_)
        simp only [Fin.insertNth_apply_succAbove, Nat.mul_div_cancel' (har i)]
      have hy_eq : y r = y (j.insertNth (fwd r).2 (fun i ↦ a' i * (fwd r).1 i)) :=
        congr_arg y hr_recons.symm
      have hprod_split : (∏ i : Fin d, (μ (r (j.succAbove i)) : ℝ) * (a' i : ℝ) /
          ((r (j.succAbove i)).totient : ℝ) ^ 2) =
          (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
            ∏ i : Fin d, (μ ((fwd r).1 i) : ℝ) / (((fwd r).1 i).totient : ℝ) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hri_sq : Squarefree (r (j.succAbove i)) :=
          (mem_sqfreeCoprimeFinset_iff.mp (hr_pi (j.succAbove i))).2.2.1
        have hmul_i : a' i * (r (j.succAbove i) / a' i) = r (j.succAbove i) :=
          Nat.mul_div_cancel' (har i)
        have hcop_i : (a' i).Coprime (r (j.succAbove i) / a' i) :=
          (Nat.squarefree_mul_iff.mp (hmul_i.symm ▸ hri_sq)).1
        have hmu_i : (μ (r (j.succAbove i)) : ℝ) =
            (μ (a' i) : ℝ) * (μ (r (j.succAbove i) / a' i) : ℝ) := by
          conv_lhs => rw [← hmul_i]
          exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_i
        have htot_i : ((r (j.succAbove i)).totient : ℝ) =
            ((a' i).totient : ℝ) * ((r (j.succAbove i) / a' i).totient : ℝ) := by
          conv_lhs => rw [← hmul_i]
          rw [Nat.totient_mul hcop_i, Nat.cast_mul]
        dsimp [fwd]
        rw [hmu_i, htot_i]
        ring
      rw [hprod_split, hy_eq, mul_assoc]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_image
      (f := fun p : (Fin d → ℕ) × ℕ ↦
        (∏ i : Fin d, (μ (a' i) : ℝ) * (a' i : ℝ) / ((a' i).totient : ℝ) ^ 2) *
          ((∏ i : Fin d, (μ (p.1 i) : ℝ) / ((p.1 i).totient : ℝ) ^ 2) *
            (y (j.insertNth p.2 (fun i ↦ a' i * p.1 i)) / (p.2.totient : ℝ)))) hfwd_inj]
    refine Finset.sum_subset hsub_img fun p _ hp_not ↦ ?_
    have hy0 : y (j.insertNth p.2 (fun i ↦ a' i * p.1 i)) = 0 := by
      by_contra hne
      have hins := hy_supp _ hne
      let r := bwd p
      have hr_mem : r ∈ selbergSupportFinset (d + 1) W R :=
        mem_selbergSupportFinset_iff.mpr hins
      have har : ∀ i, a' i ∣ r (j.succAbove i) := fun i ↦ by
        dsimp [r, bwd]; simp only [Fin.insertNth_apply_succAbove]; exact dvd_mul_right _ _
      have hfp : fwd r = p := by
        rcases p with ⟨m', r₀⟩
        dsimp [fwd, r, bwd]
        refine Prod.ext (funext fun i ↦ ?_) (by simp only [Fin.insertNth_apply_same])
        simp only [Fin.insertNth_apply_succAbove]
        exact Nat.mul_div_right (m' i) (ha'_pos i)
      exact hp_not (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr_mem, har⟩, hfp⟩)
    simp [hy0]
  · have hlhs : selbergS2LinearForm W R y j a' = 0 := by
      rw [selbergS2LinearForm_def]
      exact Finset.sum_eq_zero fun v' hv' ↦
        ite_eq_right fun hdvd ↦ ha' (mem_selbergSupportFinset_of_dvd hv' hdvd)
    rw [hlhs]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m' _ ↦ mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun r₀ _ ↦ ?_))
    have hy0 : y (j.insertNth r₀ (fun i ↦ a' i * m' i)) = 0 := by
      by_contra hne
      have hins := hy_supp _ hne
      have hdvd_prod : (∏ i : Fin d, a' i) ∣
          ∏ l : Fin (d + 1), j.insertNth (α := fun _ ↦ ℕ) r₀ (fun i ↦ a' i * m' i) l := by
        rw [Fin.prod_univ_succAbove _ j, j.insertNth_apply_same]
        refine dvd_mul_of_dvd_right ?_ r₀
        refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
        simp only [Fin.insertNth_apply_succAbove]
        exact dvd_mul_right _ _
      have hpos : 1 ≤ ∏ l : Fin (d + 1),
          j.insertNth (α := fun _ ↦ ℕ) r₀ (fun i ↦ a' i * m' i) l :=
        Nat.pos_of_ne_zero hins.2.1.ne_zero
      exact ha' (mem_selbergSupportFinset_iff.mpr
        ⟨(Nat.le_of_dvd hpos hdvd_prod).trans_lt hins.1,
          hins.2.1.squarefree_of_dvd hdvd_prod,
          hins.2.2.coprime_dvd_left hdvd_prod⟩)
    simp [hy0]

private lemma sqfreeCoprimeFinset_two_four_eq : sqfreeCoprimeFinset 2 4 = {1, 3} := by
  ext u
  rw [mem_sqfreeCoprimeFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hu1, hu4, _, hcop⟩
    match u with
    | 0 => omega
    | 1 => exact Or.inl rfl
    | 2 => exact absurd hcop (by decide)
    | 3 => exact Or.inr rfl
    | 4 => exact absurd hcop (by decide)
    | _ + 5 => omega
  · rintro (rfl | rfl) <;> refine ⟨by decide, by decide, ?_, by decide⟩
    · exact squarefree_one
    · exact (Nat.prime_iff.mp Nat.prime_three).squarefree

/-- Explicit asymmetric evaluation witness: for the non-symmetric weight
$y(r) = \mathbf{1}_{r = (1, 1)} + \frac{1}{2} \mathbf{1}_{r = (1, 3)}$ on $\mathrm{Fin}\,2 \to
\mathbb{N}$, we have $y(3, 1) \ne y(1, 3)$ and `Nat.selbergS2LinearForm 2 4 y 0 ![1] = 7 / 8`. -/
theorem selbergS2LinearForm_insertNth_witness :
    let y : (Fin 2 → ℕ) → ℝ :=
      fun r ↦ if r = ![1, 1] then 1 else if r = ![1, 3] then (1 / 2 : ℝ) else 0
    y ((0 : Fin 2).insertNth 3 ![1]) ≠ y (Fin.snoc ![1] 3) ∧
      selbergS2LinearForm 2 4 y 0 ![1] = 7 / 8 := by
  classical
  let y : (Fin 2 → ℕ) → ℝ :=
    fun r ↦ if r = ![1, 1] then 1 else if r = ![1, 3] then (1 / 2 : ℝ) else 0
  have hy_ins : (0 : Fin 2).insertNth (α := fun _ ↦ ℕ) 3 ![1] = ![3, 1] := by
    ext i; fin_cases i <;> rfl
  have hy_snoc : Fin.snoc (α := fun _ ↦ ℕ) ![1] 3 = ![1, 3] := by
    ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · change y ((0 : Fin 2).insertNth 3 ![1]) ≠ y (Fin.snoc ![1] 3)
    rw [hy_ins, hy_snoc]
    have h1 : y ![3, 1] = 0 := by simp [y]
    have h2 : y ![1, 3] = 1 / 2 := by simp [y]
    rw [h1, h2]
    norm_num
  · have hy_supp : ∀ r, y r ≠ 0 →
        (∏ i, r i) < 4 ∧ Squarefree (∏ i, r i) ∧ (∏ i, r i).Coprime 2 := by
      intro r hr
      dsimp [y] at hr
      split_ifs at hr with h1 h2
      · subst h1
        rw [show (∏ i, (![1, 1] : Fin 2 → ℕ) i) = 1 by rw [Fin.prod_univ_two]; rfl]
        exact ⟨by decide, squarefree_one, by decide⟩
      · subst h2
        rw [show (∏ i, (![1, 3] : Fin 2 → ℕ) i) = 3 by rw [Fin.prod_univ_two]; rfl]
        exact ⟨by decide, (Nat.prime_iff.mp Nat.prime_three).squarefree, by decide⟩
      · exact False.elim (hr rfl)
    have heq := selbergS2LinearForm_insertNth_eq (W := 2) (R := 4) hy_supp 0
      (a' := ![1]) (fun i ↦ by fin_cases i; exact le_rfl)
    have hpi : Fintype.piFinset (fun _ : Fin 1 ↦ sqfreeCoprimeFinset 2 4) = {![1], ![3]} := by
      ext m
      simp only [Fintype.mem_piFinset, sqfreeCoprimeFinset_two_four_eq, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hm
        rcases hm 0 with h | h
        · left; ext i; rw [Fin.eq_zero i]; exact h
        · right; ext i; rw [Fin.eq_zero i]; exact h
      · rintro (rfl | rfl) i <;> [left; right] <;> simp
    have hne_pair : (![1] : Fin 1 → ℕ) ≠ ![3] := fun h ↦ by
      have := congr_fun h 0; revert this; decide
    have heval_sum :
        (∑ m' ∈ Fintype.piFinset (fun _ : Fin 1 ↦ sqfreeCoprimeFinset 2 4),
          (∏ i : Fin 1, (μ (m' i) : ℝ) / ((m' i).totient : ℝ) ^ 2) *
            ∑ r₀ ∈ sqfreeCoprimeFinset 2 4,
              y ((0 : Fin 2).insertNth r₀ (fun i ↦ (![1] : Fin 1 → ℕ) i * m' i)) /
                (r₀.totient : ℝ)) = 7 / 8 := by
      rw [hpi, Finset.sum_pair hne_pair, sqfreeCoprimeFinset_two_four_eq,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
      have h11 :
          (0 : Fin 2).insertNth (α := fun _ ↦ ℕ) 1 (fun i ↦ (![1] : Fin 1 → ℕ) i * ![1] i) =
            ![1, 1] := by ext i; fin_cases i <;> rfl
      have h31 :
          (0 : Fin 2).insertNth (α := fun _ ↦ ℕ) 3 (fun i ↦ (![1] : Fin 1 → ℕ) i * ![1] i) =
            ![3, 1] := by ext i; fin_cases i <;> rfl
      have h13 :
          (0 : Fin 2).insertNth (α := fun _ ↦ ℕ) 1 (fun i ↦ (![1] : Fin 1 → ℕ) i * ![3] i) =
            ![1, 3] := by ext i; fin_cases i <;> rfl
      have h33 :
          (0 : Fin 2).insertNth (α := fun _ ↦ ℕ) 3 (fun i ↦ (![1] : Fin 1 → ℕ) i * ![3] i) =
            ![3, 3] := by ext i; fin_cases i <;> rfl
      have hmu3 : (μ 3 : ℝ) = -1 := by
        rw [ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3)]
        norm_num
      have htot3 : (3 : ℕ).totient = 2 := by decide
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, ArithmeticFunction.moebius_apply_one,
        Int.cast_one, Nat.totient_one, Nat.cast_one, one_pow, div_one, one_mul, hmu3, htot3,
        Nat.cast_ofNat, h11, h31, h13, h33]
      have hy11 : y ![1, 1] = 1 := by simp [y]
      have hy31 : y ![3, 1] = 0 := by simp [y]
      have hy13 : y ![1, 3] = 1 / 2 := by simp [y]
      have hy33 : y ![3, 3] = 0 := by simp [y]
      rw [hy11, hy31, hy13, hy33]
      norm_num
    change selbergS2LinearForm 2 4 y 0 ![1] = 7 / 8
    rw [heq, heval_sum]
    simp

end Nat
