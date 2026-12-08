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

public import Papers.arxiv_2610_39637.Prerequisites.NumberTheory.CongruentPrimes.ProgressionSieve

/-!
# Two-Point Paley–Zygmund Upper-Sieve Completion

This module establishes the two-point Paley–Zygmund upper-sieve reduction for multidimensional
Selberg sieves under standard Lean axioms.

Given a bounded weight $y : (\mathrm{Fin}\,(d + 1) \to \mathbb{N}) \to [0, 1]$ supported on
`Nat.selbergSupportFinset (d + 1) W R` with small prime-divisor reciprocal mass
`Nat.primeInvTotientSum`, and two distinct coordinates $\iota_1 \ne \iota_2$, we construct a
completed upper-sieve weight `Nat.pairUpperSieveWeight W R R_p ι₁ ι₂ y` supported at cutoff
$R \cdot R_p^2$ taking values in $[0, 1]$ whose Selberg sieve linear sum matches
$\frac{1}{4} \Sigma_{d, W, R, y, h}(n)$ whenever $n + h_{\iota_1}$ and $n + h_{\iota_2}$ are
primes $\ge R \cdot R_p^2$.

## Main declarations

- `Nat.primeInvTotientSum`: sum of $\varphi(p)^{-1}$ over prime factors $p \mid u$.
- `Nat.pairTuple`: updates two coordinates $\iota_1, \iota_2$ of a tuple.
- `Nat.pairProjectionWeight`: two-coordinate marginalized weight sum $F_0(r'')$.
- `Nat.pairCompletionMass`, `Nat.pairCompletionMass_ge`: two-coordinate coprime completion mass
  and uniform lower bound $\ge \frac{1}{4} S_W(R_p)^2$.
- `Nat.pairUpperSieveWeight`: completed two-point upper-sieve weight taking values in $[0, 1]$.
- `Nat.progressionSieveSum_pairUpperSieveWeight_eq`,
  `Nat.sum_pairUpperSieveWeight_sq_div_totient_le`, `Nat.sum_pairUpperSieveWeight_le`: exact sieve
  identity on prime pairs and second-moment upper bounds.
-/

public section

namespace Nat

/-! ### 1. Prime-factor reciprocal totient sum and tail bounds -/

/-- Sum of $\varphi(p)^{-1}$ over distinct prime factors $p \mid u$. -/
noncomputable def primeInvTotientSum (u : ℕ) : ℝ :=
  ∑ p ∈ u.primeFactors, (p.totient : ℝ)⁻¹

/-- Definitional unfolding of `Nat.primeInvTotientSum`. -/
theorem primeInvTotientSum_def (u : ℕ) :
    primeInvTotientSum u = ∑ p ∈ u.primeFactors, (p.totient : ℝ)⁻¹ := by
  rfl

/-- Nonnegativity of `Nat.primeInvTotientSum`. -/
theorem primeInvTotientSum_nonneg (u : ℕ) : 0 ≤ primeInvTotientSum u :=
  Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- At $u = 1$, `Nat.primeInvTotientSum 1 = 0`. -/
@[simp, grind =]
theorem primeInvTotientSum_one : primeInvTotientSum 1 = 0 := by
  simp [primeInvTotientSum_def]

/-- For a prime $p$, `Nat.primeInvTotientSum p = (p.totient : ℝ)⁻¹`. -/
theorem primeInvTotientSum_prime {p : ℕ} (hp : p.Prime) :
    primeInvTotientSum p = (p.totient : ℝ)⁻¹ := by
  simp [primeInvTotientSum_def, hp.primeFactors]

/-- Additivity of `Nat.primeInvTotientSum` on coprime factors. -/
theorem primeInvTotientSum_mul_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    primeInvTotientSum (a * b) = primeInvTotientSum a + primeInvTotientSum b := by
  classical
  rw [primeInvTotientSum_def, hab.primeFactors_mul,
    Finset.sum_union hab.disjoint_primeFactors, primeInvTotientSum_def, primeInvTotientSum_def]

/-- Subadditivity of `Nat.primeInvTotientSum` under multiplication. -/
theorem primeInvTotientSum_mul_le (a b : ℕ) :
    primeInvTotientSum (a * b) ≤ primeInvTotientSum a + primeInvTotientSum b := by
  classical
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul, primeInvTotientSum_def, Nat.primeFactors_zero, Finset.sum_empty, zero_add]
    exact primeInvTotientSum_nonneg b
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [mul_zero, primeInvTotientSum_def, Nat.primeFactors_zero, Finset.sum_empty, add_zero]
    exact primeInvTotientSum_nonneg a
  rw [primeInvTotientSum_def, Nat.primeFactors_mul ha0 hb0]
  have hunion := Finset.sum_union_inter
    (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := fun p : ℕ ↦ (p.totient : ℝ)⁻¹)
  have hinter : 0 ≤ ∑ p ∈ a.primeFactors ∩ b.primeFactors, (p.totient : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  linarith [show primeInvTotientSum a = ∑ p ∈ a.primeFactors, (p.totient : ℝ)⁻¹ from rfl,
    show primeInvTotientSum b = ∑ p ∈ b.primeFactors, (p.totient : ℝ)⁻¹ from rfl]

/-- Divisibility monotonicity of `Nat.primeInvTotientSum` for nonzero multiples. -/
theorem primeInvTotientSum_dvd_le {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    primeInvTotientSum a ≤ primeInvTotientSum b := by
  rw [primeInvTotientSum_def, primeInvTotientSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hab hb)
    fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

/-- Product subadditivity of `Nat.primeInvTotientSum` over a finite product. -/
theorem primeInvTotientSum_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    primeInvTotientSum (∏ i ∈ s, f i) ≤ ∑ i ∈ s, primeInvTotientSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    calc primeInvTotientSum (f a * ∏ x ∈ t, f x)
        ≤ primeInvTotientSum (f a) + primeInvTotientSum (∏ x ∈ t, f x) :=
          primeInvTotientSum_mul_le _ _
      _ ≤ primeInvTotientSum (f a) + ∑ x ∈ t, primeInvTotientSum (f x) := by linarith

private lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
        Finset.sum_nonneg fun x hx ↦
          hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
      linarith
    linarith [ih fun i hi x hx ↦ hf i (Finset.mem_insert_of_mem hi) x hx]

private lemma sum_sqfreeCoprimeFinset_filter_dvd_inv_totient_le (W R p : ℕ) :
    ∑ s ∈ (sqfreeCoprimeFinset W R).filter (p ∣ ·), (s.totient : ℝ)⁻¹ ≤
      (p.totient : ℝ)⁻¹ * sqfreeTotientSum W (R : ℝ) := by
  set S := sqfreeCoprimeFinset W R
  rcases eq_or_ne p 0 with rfl | hp0
  · have hemp : S.filter (0 ∣ ·) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hsS, h0s⟩
      have := (mem_sqfreeCoprimeFinset_iff.mp hsS).1
      have hs0 := zero_dvd_iff.mp h0s
      omega
    rw [hemp, Finset.sum_empty]
    positivity [sqfreeTotientSum_nonneg W (R : ℝ)]
  have hinj : Set.InjOn (fun s ↦ s / p) ((S.filter (p ∣ ·) : Finset ℕ) : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ hdiv
    have h₁ : p ∣ s₁ := (Finset.mem_filter.mp hs₁).2
    have h₂ : p ∣ s₂ := (Finset.mem_filter.mp hs₂).2
    calc s₁ = p * (s₁ / p) := (Nat.mul_div_cancel' h₁).symm
      _ = p * (s₂ / p) := by dsimp at hdiv; rw [hdiv]
      _ = s₂ := Nat.mul_div_cancel' h₂
  have himg_sub : (S.filter (p ∣ ·)).image (fun s ↦ s / p) ⊆ S := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rcases Finset.mem_filter.mp hs with ⟨hsS, hps⟩
    rcases mem_sqfreeCoprimeFinset_iff.mp hsS with ⟨hs1, hsR, hsq, hcop⟩
    have hdiv_dvd : s / p ∣ s := Nat.div_dvd_of_dvd hps
    exact mem_sqfreeCoprimeFinset_iff.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hs1 hps) (Nat.pos_of_ne_zero hp0),
        (Nat.div_le_self s p).trans hsR, hsq.squarefree_of_dvd hdiv_dvd,
        hcop.coprime_dvd_left hdiv_dvd⟩
  have hterm : ∀ s ∈ S.filter (p ∣ ·),
      (s.totient : ℝ)⁻¹ = (p.totient : ℝ)⁻¹ * (((s / p).totient : ℝ)⁻¹) := fun s hs ↦ by
    rcases Finset.mem_filter.mp hs with ⟨hsS, hps⟩
    have hsq := (mem_sqfreeCoprimeFinset_iff.mp hsS).2.2.1
    have hmul : p * (s / p) = s := Nat.mul_div_cancel' hps
    have hcop_pt : p.Coprime (s / p) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
    have htot : s.totient = p.totient * (s / p).totient := by
      conv_lhs => rw [← hmul]
      exact Nat.totient_mul hcop_pt
    rw [htot, Nat.cast_mul, mul_inv]
  calc ∑ s ∈ S.filter (p ∣ ·), (s.totient : ℝ)⁻¹
      = ∑ s ∈ S.filter (p ∣ ·), (p.totient : ℝ)⁻¹ * (((s / p).totient : ℝ)⁻¹) :=
        Finset.sum_congr rfl hterm
    _ = (p.totient : ℝ)⁻¹ * ∑ s ∈ S.filter (p ∣ ·), ((s / p).totient : ℝ)⁻¹ :=
        (Finset.mul_sum _ _ _).symm
    _ = (p.totient : ℝ)⁻¹ * ∑ t ∈ (S.filter (p ∣ ·)).image (fun s ↦ s / p), (t.totient : ℝ)⁻¹ := by
        rw [Finset.sum_image hinj]
    _ ≤ (p.totient : ℝ)⁻¹ * ∑ t ∈ S, (t.totient : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity)
          (by positivity)
    _ = (p.totient : ℝ)⁻¹ * sqfreeTotientSum W (R : ℝ) := by
        rw [sqfreeTotientSum_def, Nat.floor_natCast]

private lemma sum_sqfreeCoprimeFinset_filter_not_coprime_inv_totient_le
    (W R : ℕ) {U : ℕ} (hU : 1 ≤ U) :
    ∑ s ∈ (sqfreeCoprimeFinset W R).filter (fun s ↦ ¬ s.Coprime U), (s.totient : ℝ)⁻¹ ≤
      primeInvTotientSum U * sqfreeTotientSum W (R : ℝ) := by
  set S := sqfreeCoprimeFinset W R
  have hsub : S.filter (fun s ↦ ¬ s.Coprime U) ⊆
      U.primeFactors.biUnion (fun p ↦ S.filter (p ∣ ·)) := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsS, hncop⟩
    have hs1 := (mem_sqfreeCoprimeFinset_iff.mp hsS).1
    have hg_ne1 : Nat.gcd s U ≠ 1 := hncop
    let p := (Nat.gcd s U).minFac
    have hpp : p.Prime := Nat.minFac_prime hg_ne1
    have hpg : p ∣ Nat.gcd s U := Nat.minFac_dvd _
    refine Finset.mem_biUnion.mpr
      ⟨p, ?_, Finset.mem_filter.mpr ⟨hsS, hpg.trans (Nat.gcd_dvd_left _ _)⟩⟩
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpg.trans (Nat.gcd_dvd_right _ _), by omega⟩
  calc ∑ s ∈ S.filter (fun s ↦ ¬ s.Coprime U), (s.totient : ℝ)⁻¹
      ≤ ∑ s ∈ U.primeFactors.biUnion (fun p ↦ S.filter (p ∣ ·)), (s.totient : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ p ∈ U.primeFactors, ∑ s ∈ S.filter (p ∣ ·), (s.totient : ℝ)⁻¹ :=
        sum_biUnion_le_sum_of_nonneg U.primeFactors (fun p ↦ S.filter (p ∣ ·))
          fun _ _ _ _ ↦ by positivity
    _ ≤ ∑ p ∈ U.primeFactors, (p.totient : ℝ)⁻¹ * sqfreeTotientSum W (R : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ sum_sqfreeCoprimeFinset_filter_dvd_inv_totient_le W R p
    _ = primeInvTotientSum U * sqfreeTotientSum W (R : ℝ) := by
        rw [← Finset.sum_mul, primeInvTotientSum_def]

private lemma sum_sqfreeCoprimeFinset_primeInvTotientSum_div_totient_le
    {B₀ W R : ℕ} (hB₀ : 3 ≤ B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    ∑ s ∈ sqfreeCoprimeFinset W R, primeInvTotientSum s / (s.totient : ℝ) ≤
      (2 / ((B₀ : ℝ) - 1)) * sqfreeTotientSum W (R : ℝ) := by
  set S := sqfreeCoprimeFinset W R
  set P := S.filter Nat.Prime
  have hP_sub : P ⊆ S.erase 1 := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpp⟩
    exact Finset.mem_erase.mpr ⟨hpp.ne_one, hpS⟩
  have hpt : ∀ s ∈ S,
      primeInvTotientSum s / (s.totient : ℝ) =
        ∑ p ∈ P, if p ∣ s then (p.totient : ℝ)⁻¹ * (s.totient : ℝ)⁻¹ else 0 := fun s hs ↦ by
    rcases mem_sqfreeCoprimeFinset_iff.mp hs with ⟨hs1, hsR, hsq, hcop⟩
    rw [primeInvTotientSum_def, Finset.sum_div, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun p _ ↦ p) (fun p _ ↦ p) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun p _ ↦ by rw [div_eq_mul_inv])
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hps : p ∣ s := Nat.dvd_of_mem_primeFactors hp
      have hpS : p ∈ S := mem_sqfreeCoprimeFinset_iff.mpr
        ⟨hpp.one_lt.le, (Nat.le_of_dvd hs1 hps).trans hsR,
          (Nat.prime_iff.mp hpp).squarefree, hcop.coprime_dvd_left hps⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpS, hpp⟩, hps⟩
    · rcases Finset.mem_filter.mp hp with ⟨hpP, hps⟩
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpP).2, hps, by omega⟩
  calc ∑ s ∈ S, primeInvTotientSum s / (s.totient : ℝ)
      = ∑ s ∈ S, ∑ p ∈ P, if p ∣ s then (p.totient : ℝ)⁻¹ * (s.totient : ℝ)⁻¹ else 0 :=
        Finset.sum_congr rfl hpt
    _ = ∑ p ∈ P, (p.totient : ℝ)⁻¹ * ∑ s ∈ S.filter (p ∣ ·), (s.totient : ℝ)⁻¹ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
    _ ≤ ∑ p ∈ P, (p.totient : ℝ)⁻¹ * ((p.totient : ℝ)⁻¹ * sqfreeTotientSum W (R : ℝ)) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (sum_sqfreeCoprimeFinset_filter_dvd_inv_totient_le W R p) (by positivity)
    _ = (∑ p ∈ P, ((p.totient : ℝ)⁻¹) ^ 2) * sqfreeTotientSum W (R : ℝ) := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        refine congrArg (· * sqfreeTotientSum W (R : ℝ)) (Finset.sum_congr rfl fun p _ ↦ ?_)
        ring
    _ ≤ (∑ s ∈ S.erase 1, ((s.totient : ℝ)⁻¹) ^ 2) * sqfreeTotientSum W (R : ℝ) :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity)
          (sqfreeTotientSum_nonneg W (R : ℝ))
    _ ≤ (2 / ((B₀ : ℝ) - 1)) * sqfreeTotientSum W (R : ℝ) :=
        mul_le_mul_of_nonneg_right
          (sum_sqfreeCoprimeFinset_erase_one_inv_totient_sq_le hB₀ hW_primes)
          (sqfreeTotientSum_nonneg W (R : ℝ))

private lemma sum_sqfreeCoprimeFinset_filter_large_primeInvTotientSum_le
    {B₀ W R : ℕ} (hB₀ : 3 ≤ B₀) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W) :
    ∑ s ∈ (sqfreeCoprimeFinset W R).filter (fun s ↦ 1 / 4 < primeInvTotientSum s),
        (s.totient : ℝ)⁻¹ ≤
      (8 / ((B₀ : ℝ) - 1)) * sqfreeTotientSum W (R : ℝ) := by
  set S := sqfreeCoprimeFinset W R
  calc ∑ s ∈ S.filter (fun s ↦ 1 / 4 < primeInvTotientSum s), (s.totient : ℝ)⁻¹
      ≤ ∑ s ∈ S.filter (fun s ↦ 1 / 4 < primeInvTotientSum s),
          4 * (primeInvTotientSum s / (s.totient : ℝ)) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hgt : (1 / 4 : ℝ) < primeInvTotientSum s := (Finset.mem_filter.mp hs).2
        have h1 : (1 : ℝ) ≤ 4 * primeInvTotientSum s := by linarith
        calc (s.totient : ℝ)⁻¹
            = 1 * (s.totient : ℝ)⁻¹ := (one_mul _).symm
          _ ≤ (4 * primeInvTotientSum s) * (s.totient : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 4 * (primeInvTotientSum s / (s.totient : ℝ)) := by rw [div_eq_mul_inv]; ring
    _ ≤ ∑ s ∈ S, 4 * (primeInvTotientSum s / (s.totient : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun s _ _ ↦
          mul_nonneg (by norm_num) (div_nonneg (primeInvTotientSum_nonneg s) (Nat.cast_nonneg _))
    _ = 4 * ∑ s ∈ S, primeInvTotientSum s / (s.totient : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * ((2 / ((B₀ : ℝ) - 1)) * sqfreeTotientSum W (R : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (sum_sqfreeCoprimeFinset_primeInvTotientSum_div_totient_le hB₀ hW_primes)
          (by norm_num)
    _ = (8 / ((B₀ : ℝ) - 1)) * sqfreeTotientSum W (R : ℝ) := by ring

/-! ### 2. Two-point projection weight, completion mass, and upper-sieve weight -/

/-- Updates coordinates $\iota_1$ and $\iota_2$ of a tuple $r : \mathrm{Fin}\,k \to \mathbb{N}$
with $a$ and $b$. -/
def pairTuple {k : ℕ} (ι₁ ι₂ : Fin k) (r : Fin k → ℕ) (a b : ℕ) : Fin k → ℕ :=
  Function.update (Function.update r ι₁ a) ι₂ b

/-- Definitional unfolding of `Nat.pairTuple`. -/
theorem pairTuple_def {k : ℕ} (ι₁ ι₂ : Fin k) (r : Fin k → ℕ) (a b : ℕ) :
    pairTuple ι₁ ι₂ r a b = Function.update (Function.update r ι₁ a) ι₂ b := by
  rfl

private lemma pairTuple_apply_left {k : ℕ} {ι₁ ι₂ : Fin k} (hι : ι₁ ≠ ι₂) (r : Fin k → ℕ)
    (a b : ℕ) : pairTuple ι₁ ι₂ r a b ι₁ = a := by
  simp [pairTuple, hι]

private lemma pairTuple_apply_right {k : ℕ} (ι₁ ι₂ : Fin k) (r : Fin k → ℕ) (a b : ℕ) :
    pairTuple ι₁ ι₂ r a b ι₂ = b := by
  simp [pairTuple]

private lemma pairTuple_apply_of_ne {k : ℕ} {ι₁ ι₂ l : Fin k} (hl₁ : l ≠ ι₁) (hl₂ : l ≠ ι₂)
    (r : Fin k → ℕ) (a b : ℕ) : pairTuple ι₁ ι₂ r a b l = r l := by
  simp [pairTuple, hl₁, hl₂]

private def restPairProd {d : ℕ} (ι₁ ι₂ : Fin (d + 1)) (r : Fin (d + 1) → ℕ) : ℕ :=
  ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l

private lemma prod_eq_mul_restPairProd {d : ℕ} {ι₁ ι₂ : Fin (d + 1)} (hι : ι₁ ≠ ι₂)
    (f : Fin (d + 1) → ℕ) :
    (∏ l : Fin (d + 1), f l) = f ι₁ * f ι₂ * restPairProd ι₁ ι₂ f := by
  have h1 : ι₂ ∈ Finset.univ.erase ι₁ := Finset.mem_erase.mpr ⟨hι.symm, Finset.mem_univ ι₂⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ ι₁),
    ← Finset.mul_prod_erase (Finset.univ.erase ι₁) f h1]
  dsimp [restPairProd]; ring

private lemma restPairProd_pairTuple {d : ℕ} (ι₁ ι₂ : Fin (d + 1)) (r : Fin (d + 1) → ℕ)
    (a b : ℕ) :
    restPairProd ι₁ ι₂ (pairTuple ι₁ ι₂ r a b) = restPairProd ι₁ ι₂ r := by
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hl₂ := (Finset.mem_erase.mp hl).1
  have hl₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
  exact pairTuple_apply_of_ne hl₁ hl₂ r a b

/-- Two-coordinate marginalized projection weight
$F_0(r) = \sum_{r_1, r_2 \in \mathcal{U}_W(R)} y(\mathrm{pairTuple}\,\iota_1\,\iota_2\,r\,r_1\,r_2)
/ (\varphi(r_1) \varphi(r_2))$. -/
noncomputable def pairProjectionWeight {d : ℕ} (W R : ℕ) (ι₁ ι₂ : Fin (d + 1))
    (y : (Fin (d + 1) → ℕ) → ℝ) (r : Fin (d + 1) → ℕ) : ℝ :=
  ∑ r₁ ∈ sqfreeCoprimeFinset W R, ∑ r₂ ∈ sqfreeCoprimeFinset W R,
    y (pairTuple ι₁ ι₂ r r₁ r₂) / ((r₁.totient : ℝ) * (r₂.totient : ℝ))

/-- Definitional unfolding of `Nat.pairProjectionWeight`. -/
theorem pairProjectionWeight_def {d : ℕ} (W R : ℕ) (ι₁ ι₂ : Fin (d + 1))
    (y : (Fin (d + 1) → ℕ) → ℝ) (r : Fin (d + 1) → ℕ) :
    pairProjectionWeight W R ι₁ ι₂ y r =
      ∑ r₁ ∈ sqfreeCoprimeFinset W R, ∑ r₂ ∈ sqfreeCoprimeFinset W R,
        y (pairTuple ι₁ ι₂ r r₁ r₂) / ((r₁.totient : ℝ) * (r₂.totient : ℝ)) := by
  rfl

private lemma pairProjectionWeight_pairTuple {d : ℕ} (W R : ℕ) (ι₁ ι₂ : Fin (d + 1))
    (y : (Fin (d + 1) → ℕ) → ℝ) (r : Fin (d + 1) → ℕ) (a b : ℕ) :
    pairProjectionWeight W R ι₁ ι₂ y (pairTuple ι₁ ι₂ r a b) =
      pairProjectionWeight W R ι₁ ι₂ y r := by
  simp only [pairProjectionWeight_def]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have heq : pairTuple ι₁ ι₂ (pairTuple ι₁ ι₂ r a b) r₁ r₂ = pairTuple ι₁ ι₂ r r₁ r₂ := by
    ext l
    by_cases hl₂ : l = ι₂
    · subst hl₂; simp [pairTuple]
    · by_cases hl₁ : l = ι₁
      · subst hl₁; simp [pairTuple, hl₂]
      · simp [pairTuple, hl₁, hl₂]
  rw [heq]

/-- Two-coordinate coprime completion mass over $s_1, s_2 \in \mathcal{U}_W(R_p)$ with
$\mathrm{Squarefree}(s_1 s_2 \prod_{l \notin \{\iota_1, \iota_2\}} r_l)$ and small
prime-divisor reciprocal totient sums `primeInvTotientSum s₁ ≤ 1/4` and `≤ 1/4`. -/
noncomputable def pairCompletionMass {d : ℕ} (W R_p : ℕ) (ι₁ ι₂ : Fin (d + 1))
    (r : Fin (d + 1) → ℕ) : ℝ :=
  let U'' := ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l
  ∑ s₁ ∈ sqfreeCoprimeFinset W R_p, ∑ s₂ ∈ sqfreeCoprimeFinset W R_p,
    if Squarefree (s₁ * s₂ * U'') ∧ primeInvTotientSum s₁ ≤ 1 / 4 ∧
        primeInvTotientSum s₂ ≤ 1 / 4 then
      ((s₁.totient : ℝ) * (s₂.totient : ℝ))⁻¹
    else 0

/-- Definitional unfolding of `Nat.pairCompletionMass`. -/
theorem pairCompletionMass_def {d : ℕ} (W R_p : ℕ) (ι₁ ι₂ : Fin (d + 1))
    (r : Fin (d + 1) → ℕ) :
    pairCompletionMass W R_p ι₁ ι₂ r =
      let U'' := ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l
      ∑ s₁ ∈ sqfreeCoprimeFinset W R_p, ∑ s₂ ∈ sqfreeCoprimeFinset W R_p,
        if Squarefree (s₁ * s₂ * U'') ∧ primeInvTotientSum s₁ ≤ 1 / 4 ∧
            primeInvTotientSum s₂ ≤ 1 / 4 then
          ((s₁.totient : ℝ) * (s₂.totient : ℝ))⁻¹
        else 0 := by
  rfl

private lemma pairCompletionMass_pairTuple {d : ℕ} (W R_p : ℕ) (ι₁ ι₂ : Fin (d + 1))
    (r : Fin (d + 1) → ℕ) (a b : ℕ) :
    pairCompletionMass W R_p ι₁ ι₂ (pairTuple ι₁ ι₂ r a b) =
      pairCompletionMass W R_p ι₁ ι₂ r := by
  simp only [pairCompletionMass_def]
  have hU : (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, pairTuple ι₁ ι₂ r a b l) =
      ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l :=
    restPairProd_pairTuple ι₁ ι₂ r a b
  rw [hU]

/-- Uniform lower bound `pairCompletionMass W R_p ι₁ ι₂ r ≥ (1 / 4) * (sqfreeTotientSum W R_p) ^ 2`
whenever $B_0 \ge 129$, $p \mid W$ for all primes $p \le B_0$, and the remaining product
$U'' = \prod_{l \notin \{\iota_1, \iota_2\}} r_l$ is squarefree with
`primeInvTotientSum U'' ≤ 1 / 4`. -/
theorem pairCompletionMass_ge {d B₀ W R_p : ℕ} (hB₀ : 129 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    (ι₁ ι₂ : Fin (d + 1)) {r : Fin (d + 1) → ℕ}
    (hU_sq : Squarefree (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l))
    (hU_pit : primeInvTotientSum (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ≤ 1 / 4) :
    (1 / 4 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2 ≤
      pairCompletionMass W R_p ι₁ ι₂ r := by
  set S_p := sqfreeCoprimeFinset W R_p
  set U'' := ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l
  have hU_pos : 1 ≤ U'' := Nat.pos_of_ne_zero hU_sq.ne_zero
  have hS_eq : ∑ s ∈ S_p, (s.totient : ℝ)⁻¹ = sqfreeTotientSum W (R_p : ℝ) := by
    rw [sqfreeTotientSum_def, Nat.floor_natCast]
  have hS_nn : 0 ≤ sqfreeTotientSum W (R_p : ℝ) := sqfreeTotientSum_nonneg W (R_p : ℝ)
  have hB₀R : (129 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
  have h8_le : (8 : ℝ) / ((B₀ : ℝ) - 1) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlarge_le : ∑ s ∈ S_p.filter (fun s ↦ 1 / 4 < primeInvTotientSum s), (s.totient : ℝ)⁻¹ ≤
      (1 / 16 : ℝ) * sqfreeTotientSum W (R_p : ℝ) :=
    (sum_sqfreeCoprimeFinset_filter_large_primeInvTotientSum_le (by omega) hW_primes).trans
      (mul_le_mul_of_nonneg_right h8_le hS_nn)
  set Good₁ := S_p.filter (fun s₁ ↦ s₁.Coprime U'' ∧ primeInvTotientSum s₁ ≤ 1 / 4)
  have sum_union_le_add : ∀ s t : Finset ℕ, ∀ f : ℕ → ℝ, (∀ x ∈ s, 0 ≤ f x) →
      (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
    intro s t f hf
    rw [← Finset.sum_union_inter]
    have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x :=
      Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_inter.mp hx).1
    linarith
  have hGood₁_ge : (11 / 16 : ℝ) * sqfreeTotientSum W (R_p : ℝ) ≤
      ∑ s₁ ∈ Good₁, (s₁.totient : ℝ)⁻¹ := by
    have hsplit : S_p ⊆ Good₁ ∪
        (S_p.filter (fun s₁ ↦ ¬ s₁.Coprime U'') ∪
          S_p.filter (fun s₁ ↦ 1 / 4 < primeInvTotientSum s₁)) := by
      intro s₁ hs₁
      by_cases hcop : s₁.Coprime U'' <;> by_cases hpit : primeInvTotientSum s₁ ≤ 1 / 4
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs₁, hcop, hpit⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hs₁, lt_of_not_ge hpit⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hs₁, hcop⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hs₁, hcop⟩))
    have hsum_le : sqfreeTotientSum W (R_p : ℝ) ≤
        (∑ s₁ ∈ Good₁, (s₁.totient : ℝ)⁻¹) +
          ((∑ s₁ ∈ S_p.filter (fun s₁ ↦ ¬ s₁.Coprime U''), (s₁.totient : ℝ)⁻¹) +
            ∑ s₁ ∈ S_p.filter (fun s₁ ↦ 1 / 4 < primeInvTotientSum s₁), (s₁.totient : ℝ)⁻¹) := by
      rw [← hS_eq]
      have h0 :
          (∑ s₁ ∈ S_p, (s₁.totient : ℝ)⁻¹) ≤
            ∑ s₁ ∈ Good₁ ∪
              (S_p.filter (fun s₁ ↦ ¬ s₁.Coprime U'') ∪
                S_p.filter (fun s₁ ↦ 1 / 4 < primeInvTotientSum s₁)), (s₁.totient : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ ↦ by positivity
      have h1 := sum_union_le_add Good₁
        (S_p.filter (fun s₁ ↦ ¬ s₁.Coprime U'') ∪
          S_p.filter (fun s₁ ↦ 1 / 4 < primeInvTotientSum s₁))
        (fun s : ℕ ↦ (s.totient : ℝ)⁻¹) (fun _ _ ↦ by positivity)
      have h2 := sum_union_le_add (S_p.filter (fun s₁ ↦ ¬ s₁.Coprime U''))
        (S_p.filter (fun s₁ ↦ 1 / 4 < primeInvTotientSum s₁))
        (fun s : ℕ ↦ (s.totient : ℝ)⁻¹) (fun _ _ ↦ by positivity)
      linarith
    have hncop_le : ∑ s₁ ∈ S_p.filter (fun s₁ ↦ ¬ s₁.Coprime U''), (s₁.totient : ℝ)⁻¹ ≤
        (1 / 4 : ℝ) * sqfreeTotientSum W (R_p : ℝ) :=
      (sum_sqfreeCoprimeFinset_filter_not_coprime_inv_totient_le W R_p hU_pos).trans
        (mul_le_mul_of_nonneg_right hU_pit hS_nn)
    linarith
  have hinner_ge : ∀ s₁ ∈ Good₁,
      (7 / 16 : ℝ) * sqfreeTotientSum W (R_p : ℝ) ≤
        ∑ s₂ ∈ S_p,
          if Squarefree (s₁ * s₂ * U'') ∧ primeInvTotientSum s₁ ≤ 1 / 4 ∧
              primeInvTotientSum s₂ ≤ 1 / 4 then
            ((s₂.totient : ℝ))⁻¹
          else 0 := by
    intro s₁ hs₁
    rcases Finset.mem_filter.mp hs₁ with ⟨hs₁S, hs₁_cop, hs₁_pit⟩
    have hs₁_sq : Squarefree s₁ := (mem_sqfreeCoprimeFinset_iff.mp hs₁S).2.2.1
    have hs₁_pos : 1 ≤ s₁ := (mem_sqfreeCoprimeFinset_iff.mp hs₁S).1
    have hs₁U_sq : Squarefree (s₁ * U'') := Nat.squarefree_mul_iff.mpr ⟨hs₁_cop, hs₁_sq, hU_sq⟩
    have hs₁U_pit : primeInvTotientSum (s₁ * U'') ≤ 1 / 2 := by
      rw [primeInvTotientSum_mul_of_coprime hs₁_cop]; linarith
    set Good₂ := S_p.filter (fun s₂ ↦ s₂.Coprime (s₁ * U'') ∧ primeInvTotientSum s₂ ≤ 1 / 4)
    have hGood₂_ge : (7 / 16 : ℝ) * sqfreeTotientSum W (R_p : ℝ) ≤
        ∑ s₂ ∈ Good₂, (s₂.totient : ℝ)⁻¹ := by
      have hsplit : S_p ⊆ Good₂ ∪
          (S_p.filter (fun s₂ ↦ ¬ s₂.Coprime (s₁ * U'')) ∪
            S_p.filter (fun s₂ ↦ 1 / 4 < primeInvTotientSum s₂)) := by
        intro s₂ hs₂
        by_cases hcop : s₂.Coprime (s₁ * U'') <;> by_cases hpit : primeInvTotientSum s₂ ≤ 1 / 4
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs₂, hcop, hpit⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hs₂, lt_of_not_ge hpit⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hs₂, hcop⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hs₂, hcop⟩))
      have hsum_le : sqfreeTotientSum W (R_p : ℝ) ≤
          (∑ s₂ ∈ Good₂, (s₂.totient : ℝ)⁻¹) +
            ((∑ s₂ ∈ S_p.filter (fun s₂ ↦ ¬ s₂.Coprime (s₁ * U'')), (s₂.totient : ℝ)⁻¹) +
              ∑ s₂ ∈ S_p.filter (fun s₂ ↦ 1 / 4 < primeInvTotientSum s₂), (s₂.totient : ℝ)⁻¹) := by
        rw [← hS_eq]
        have h0 :
            (∑ s₂ ∈ S_p, (s₂.totient : ℝ)⁻¹) ≤
              ∑ s₂ ∈ Good₂ ∪
                (S_p.filter (fun s₂ ↦ ¬ s₂.Coprime (s₁ * U'')) ∪
                  S_p.filter (fun s₂ ↦ 1 / 4 < primeInvTotientSum s₂)), (s₂.totient : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ ↦ by positivity
        have h1 := sum_union_le_add Good₂
          (S_p.filter (fun s₂ ↦ ¬ s₂.Coprime (s₁ * U'')) ∪
            S_p.filter (fun s₂ ↦ 1 / 4 < primeInvTotientSum s₂))
          (fun s : ℕ ↦ (s.totient : ℝ)⁻¹) (fun _ _ ↦ by positivity)
        have h2 := sum_union_le_add (S_p.filter (fun s₂ ↦ ¬ s₂.Coprime (s₁ * U'')))
          (S_p.filter (fun s₂ ↦ 1 / 4 < primeInvTotientSum s₂))
          (fun s : ℕ ↦ (s.totient : ℝ)⁻¹) (fun _ _ ↦ by positivity)
        linarith
      have hncop_le : ∑ s₂ ∈ S_p.filter (fun s₂ ↦ ¬ s₂.Coprime (s₁ * U'')), (s₂.totient : ℝ)⁻¹ ≤
          (1 / 2 : ℝ) * sqfreeTotientSum W (R_p : ℝ) :=
        (sum_sqfreeCoprimeFinset_filter_not_coprime_inv_totient_le W R_p
          (Nat.mul_pos hs₁_pos hU_pos)).trans (mul_le_mul_of_nonneg_right hs₁U_pit hS_nn)
      linarith
    refine hGood₂_ge.trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun s₂ hs₂ ↦ ?_
    by_cases hcond₂ : s₂.Coprime (s₁ * U'') ∧ primeInvTotientSum s₂ ≤ 1 / 4
    · have hs₂_sq : Squarefree s₂ := (mem_sqfreeCoprimeFinset_iff.mp hs₂).2.2.1
      have hsq_all : Squarefree (s₁ * s₂ * U'') := by
        have hmul : s₁ * s₂ * U'' = s₂ * (s₁ * U'') := by ring
        rw [hmul]
        exact Nat.squarefree_mul_iff.mpr ⟨hcond₂.1, hs₂_sq, hs₁U_sq⟩
      rw [ite_eq_left hcond₂, ite_eq_left ⟨hsq_all, hs₁_pit, hcond₂.2⟩]
    · rw [ite_eq_right hcond₂]
      split_ifs <;> positivity
  calc (1 / 4 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2
      ≤ ((11 / 16 : ℝ) * sqfreeTotientSum W (R_p : ℝ)) *
          ((7 / 16 : ℝ) * sqfreeTotientSum W (R_p : ℝ)) := by
        have hdiff : (77 / 256 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2 -
            (1 / 4 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2 =
            (13 / 256 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2 := by ring
        nlinarith [sq_nonneg (sqfreeTotientSum W (R_p : ℝ))]
    _ ≤ (∑ s₁ ∈ Good₁, (s₁.totient : ℝ)⁻¹) *
          ((7 / 16 : ℝ) * sqfreeTotientSum W (R_p : ℝ)) :=
        mul_le_mul_of_nonneg_right hGood₁_ge (by positivity)
    _ = ∑ s₁ ∈ Good₁, (s₁.totient : ℝ)⁻¹ * ((7 / 16 : ℝ) * sqfreeTotientSum W (R_p : ℝ)) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ s₁ ∈ Good₁, (s₁.totient : ℝ)⁻¹ *
          ∑ s₂ ∈ S_p,
            if Squarefree (s₁ * s₂ * U'') ∧ primeInvTotientSum s₁ ≤ 1 / 4 ∧
                primeInvTotientSum s₂ ≤ 1 / 4 then
              ((s₂.totient : ℝ))⁻¹
            else 0 :=
        Finset.sum_le_sum fun s₁ hs₁ ↦ mul_le_mul_of_nonneg_left (hinner_ge s₁ hs₁) (by positivity)
    _ = ∑ s₁ ∈ Good₁, ∑ s₂ ∈ S_p,
          if Squarefree (s₁ * s₂ * U'') ∧ primeInvTotientSum s₁ ≤ 1 / 4 ∧
              primeInvTotientSum s₂ ≤ 1 / 4 then
            ((s₁.totient : ℝ) * (s₂.totient : ℝ))⁻¹
          else 0 := by
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
        split_ifs
        · rw [mul_inv]
        · rw [mul_zero]
    _ ≤ pairCompletionMass W R_p ι₁ ι₂ r := by
        rw [pairCompletionMass_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S_p) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- Completed two-point Paley–Zygmund upper-sieve weight supported at cutoff $R \cdot R_p^2$. -/
noncomputable def pairUpperSieveWeight {d : ℕ} (W R R_p : ℕ) (ι₁ ι₂ : Fin (d + 1))
    (y : (Fin (d + 1) → ℕ) → ℝ) (r : Fin (d + 1) → ℕ) : ℝ :=
  let U'' := ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l
  if ι₁ ≠ ι₂ ∧ U'' < R ∧ Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W ∧
      r ι₁ ∈ sqfreeCoprimeFinset W R_p ∧ r ι₂ ∈ sqfreeCoprimeFinset W R_p ∧
      primeInvTotientSum (r ι₁) ≤ 1 / 4 ∧ primeInvTotientSum (r ι₂) ≤ 1 / 4 ∧
      0 < pairCompletionMass W R_p ι₁ ι₂ r then
    (1 / 4 : ℝ) * pairProjectionWeight W R ι₁ ι₂ y r / pairCompletionMass W R_p ι₁ ι₂ r
  else 0

/-- Definitional unfolding of `Nat.pairUpperSieveWeight`. -/
theorem pairUpperSieveWeight_def {d : ℕ} (W R R_p : ℕ) (ι₁ ι₂ : Fin (d + 1))
    (y : (Fin (d + 1) → ℕ) → ℝ) (r : Fin (d + 1) → ℕ) :
    pairUpperSieveWeight W R R_p ι₁ ι₂ y r =
      let U'' := ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l
      if ι₁ ≠ ι₂ ∧ U'' < R ∧ Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W ∧
          r ι₁ ∈ sqfreeCoprimeFinset W R_p ∧ r ι₂ ∈ sqfreeCoprimeFinset W R_p ∧
          primeInvTotientSum (r ι₁) ≤ 1 / 4 ∧ primeInvTotientSum (r ι₂) ≤ 1 / 4 ∧
          0 < pairCompletionMass W R_p ι₁ ι₂ r then
        (1 / 4 : ℝ) * pairProjectionWeight W R ι₁ ι₂ y r / pairCompletionMass W R_p ι₁ ι₂ r
      else 0 := by
  rfl

/-- Support property of `Nat.pairUpperSieveWeight`: any nonzero value has tuple product
$< R \cdot R_p^2$, squarefree, and coprime to $W$. -/
theorem pairUpperSieveWeight_support {d W R R_p : ℕ} (hR_p : 1 ≤ R_p)
    {ι₁ ι₂ : Fin (d + 1)} {y : (Fin (d + 1) → ℕ) → ℝ} {r : Fin (d + 1) → ℕ}
    (hne : pairUpperSieveWeight W R R_p ι₁ ι₂ y r ≠ 0) :
    (∏ l, r l) < R * R_p ^ 2 ∧ Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W := by
  rw [pairUpperSieveWeight_def] at hne
  dsimp only at hne
  by_cases hc : ι₁ ≠ ι₂ ∧
      (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) < R ∧
      Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W ∧
      r ι₁ ∈ sqfreeCoprimeFinset W R_p ∧ r ι₂ ∈ sqfreeCoprimeFinset W R_p ∧
      primeInvTotientSum (r ι₁) ≤ 1 / 4 ∧ primeInvTotientSum (r ι₂) ≤ 1 / 4 ∧
      0 < pairCompletionMass W R_p ι₁ ι₂ r
  · rcases hc with ⟨hι, hU_lt, hsq, hcop, hr₁, hr₂, _, _, _⟩
    have hr₁_le : r ι₁ ≤ R_p := (mem_sqfreeCoprimeFinset_iff.mp hr₁).2.1
    have hr₂_le : r ι₂ ≤ R_p := (mem_sqfreeCoprimeFinset_iff.mp hr₂).2.1
    have hprod_lt : (∏ l, r l) < R * R_p ^ 2 := by
      rw [prod_eq_mul_restPairProd hι r]
      have hmul_le : r ι₁ * r ι₂ ≤ R_p * R_p := Nat.mul_le_mul hr₁_le hr₂_le
      have hRp_pos : 0 < R_p * R_p := Nat.mul_pos hR_p hR_p
      calc r ι₁ * r ι₂ * restPairProd ι₁ ι₂ r
          ≤ (R_p * R_p) * restPairProd ι₁ ι₂ r := Nat.mul_le_mul_right _ hmul_le
        _ < (R_p * R_p) * R := Nat.mul_lt_mul_of_pos_left hU_lt hRp_pos
        _ = R * R_p ^ 2 := by ring
    exact ⟨hprod_lt, hsq, hcop⟩
  · exact absurd (ite_eq_right hc) hne

/-- Nonnegativity of `Nat.pairUpperSieveWeight` whenever $y \ge 0$. -/
theorem pairUpperSieveWeight_nonneg {d W R R_p : ℕ} (ι₁ ι₂ : Fin (d + 1))
    {y : (Fin (d + 1) → ℕ) → ℝ} (hy_nn : ∀ r, 0 ≤ y r) (r : Fin (d + 1) → ℕ) :
    0 ≤ pairUpperSieveWeight W R R_p ι₁ ι₂ y r := by
  rw [pairUpperSieveWeight_def]
  dsimp only
  split_ifs with hc
  · have hproj_nn : 0 ≤ pairProjectionWeight W R ι₁ ι₂ y r :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        div_nonneg (hy_nn _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact div_nonneg (mul_nonneg (by norm_num) hproj_nn) hc.2.2.2.2.2.2.2.2.le
  · exact le_rfl

/-- Upper bound `pairUpperSieveWeight W R R_p ι₁ ι₂ y r ≤ 1` when $B_0 \ge 129$, $y$ takes
values in $[0, 1]$, coordinates $\iota_1, \iota_2$ on $\mathrm{supp}(y)$ are $\le R_p$, and the
remaining coordinates on $\mathrm{supp}(y)$ have `primeInvTotientSum ≤ 1 / 4`. -/
theorem pairUpperSieveWeight_le_one {d B₀ W R R_p : ℕ} (hB₀ : 129 ≤ B₀)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {ι₁ ι₂ : Fin (d + 1)} {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_bounds : ∀ r, 0 ≤ y r ∧ y r ≤ 1)
    (hy_supp : ∀ r, y r ≠ 0 →
      r ι₁ ≤ R_p ∧ r ι₂ ≤ R_p ∧
        primeInvTotientSum (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ≤ 1 / 4)
    (r : Fin (d + 1) → ℕ) :
    pairUpperSieveWeight W R R_p ι₁ ι₂ y r ≤ 1 := by
  rw [pairUpperSieveWeight_def]
  dsimp only
  split_ifs with hc
  · rcases hc with ⟨hι, _, hsq, _, _, _, _, _, hmass_pos⟩
    by_cases hproj0 : pairProjectionWeight W R ι₁ ι₂ y r = 0
    · rw [hproj0, mul_zero, zero_div]; exact zero_le_one
    have hex : ∃ r₁ ∈ sqfreeCoprimeFinset W R, ∃ r₂ ∈ sqfreeCoprimeFinset W R,
        y (pairTuple ι₁ ι₂ r r₁ r₂) ≠ 0 := by
      by_contra hnone; push Not at hnone
      apply hproj0
      exact Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun r₂ hr₂ ↦ by
        simp [hnone r₁ hr₁ r₂ hr₂]
    rcases hex with ⟨r₁₀, _, r₂₀, _, hy_ne⟩
    have hU_pit : primeInvTotientSum (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ≤ 1 / 4 := by
      have hpit := (hy_supp _ hy_ne).2.2
      have heq : (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, pairTuple ι₁ ι₂ r r₁₀ r₂₀ l) =
          ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l :=
        restPairProd_pairTuple ι₁ ι₂ r r₁₀ r₂₀
      rwa [heq] at hpit
    have hU_sq : Squarefree (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) :=
      hsq.squarefree_of_dvd (by
        rw [prod_eq_mul_restPairProd hι r]; exact dvd_mul_left _ _)
    have hmass_ge : (1 / 4 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2 ≤
        pairCompletionMass W R_p ι₁ ι₂ r :=
      pairCompletionMass_ge hB₀ hW_primes ι₁ ι₂ hU_sq hU_pit
    have hproj_le : pairProjectionWeight W R ι₁ ι₂ y r ≤ (sqfreeTotientSum W (R_p : ℝ)) ^ 2 := by
      have hterm : ∀ r₁ ∈ sqfreeCoprimeFinset W R, ∀ r₂ ∈ sqfreeCoprimeFinset W R,
          y (pairTuple ι₁ ι₂ r r₁ r₂) / ((r₁.totient : ℝ) * (r₂.totient : ℝ)) ≤
            if r₁ ∈ sqfreeCoprimeFinset W R_p ∧ r₂ ∈ sqfreeCoprimeFinset W R_p then
              (r₁.totient : ℝ)⁻¹ * (r₂.totient : ℝ)⁻¹
            else 0 := fun r₁ hr₁ r₂ hr₂ ↦ by
        by_cases hy0 : y (pairTuple ι₁ ι₂ r r₁ r₂) = 0
        · simp only [hy0, zero_div]; split_ifs <;> positivity
        have h12 := hy_supp _ hy0
        have hr₁_le : r₁ ≤ R_p := by simpa only [pairTuple_apply_left hι] using h12.1
        have hr₂_le : r₂ ≤ R_p := by simpa only [pairTuple_apply_right] using h12.2.1
        have hr₁_mem : r₁ ∈ sqfreeCoprimeFinset W R_p :=
          let h := mem_sqfreeCoprimeFinset_iff.mp hr₁
          mem_sqfreeCoprimeFinset_iff.mpr ⟨h.1, hr₁_le, h.2.2⟩
        have hr₂_mem : r₂ ∈ sqfreeCoprimeFinset W R_p :=
          let h := mem_sqfreeCoprimeFinset_iff.mp hr₂
          mem_sqfreeCoprimeFinset_iff.mpr ⟨h.1, hr₂_le, h.2.2⟩
        rw [ite_eq_left ⟨hr₁_mem, hr₂_mem⟩, div_eq_mul_inv, mul_inv]
        exact mul_le_of_le_one_left (by positivity) (hy_bounds _).2
      calc pairProjectionWeight W R ι₁ ι₂ y r
          ≤ ∑ r₁ ∈ sqfreeCoprimeFinset W R, ∑ r₂ ∈ sqfreeCoprimeFinset W R,
              if r₁ ∈ sqfreeCoprimeFinset W R_p ∧ r₂ ∈ sqfreeCoprimeFinset W R_p then
                (r₁.totient : ℝ)⁻¹ * (r₂.totient : ℝ)⁻¹
              else 0 :=
            Finset.sum_le_sum fun r₁ hr₁ ↦ Finset.sum_le_sum fun r₂ hr₂ ↦ hterm r₁ hr₁ r₂ hr₂
        _ = ∑ r₁ ∈ sqfreeCoprimeFinset W R ∩ sqfreeCoprimeFinset W R_p,
              ∑ r₂ ∈ sqfreeCoprimeFinset W R ∩ sqfreeCoprimeFinset W R_p,
                (r₁.totient : ℝ)⁻¹ * (r₂.totient : ℝ)⁻¹ := by
            have hinner : ∀ r₁ : ℕ,
                (∑ r₂ ∈ sqfreeCoprimeFinset W R,
                  if r₁ ∈ sqfreeCoprimeFinset W R_p ∧ r₂ ∈ sqfreeCoprimeFinset W R_p then
                    (r₁.totient : ℝ)⁻¹ * (r₂.totient : ℝ)⁻¹ else 0) =
                if r₁ ∈ sqfreeCoprimeFinset W R_p then
                  ∑ r₂ ∈ sqfreeCoprimeFinset W R ∩ sqfreeCoprimeFinset W R_p,
                    (r₁.totient : ℝ)⁻¹ * (r₂.totient : ℝ)⁻¹
                else 0 := fun r₁ ↦ by
              by_cases h1 : r₁ ∈ sqfreeCoprimeFinset W R_p
              · rw [ite_eq_left h1, ← Finset.sum_filter]
                congr 1; ext r₂; simp [Finset.mem_inter, h1]
              · rw [ite_eq_right h1]
                exact Finset.sum_eq_zero fun r₂ _ ↦ ite_eq_right fun hc ↦ h1 hc.1
            rw [Finset.sum_congr rfl fun r₁ _ ↦ hinner r₁, ← Finset.sum_filter,
              Finset.filter_mem_eq_inter]
        _ ≤ ∑ r₁ ∈ sqfreeCoprimeFinset W R_p,
              ∑ r₂ ∈ sqfreeCoprimeFinset W R_p, (r₁.totient : ℝ)⁻¹ * (r₂.totient : ℝ)⁻¹ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) |>.trans ?_
            refine Finset.sum_le_sum fun r₁ _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun _ _ _ ↦ by positivity
        _ = (sqfreeTotientSum W (R_p : ℝ)) ^ 2 := by
            rw [sq, sqfreeTotientSum_def, Nat.floor_natCast, Finset.sum_mul_sum]
    rw [div_le_one hmass_pos]
    linarith
  · exact zero_le_one

/-! ### 3. Exact prime-pair sieve identity and second-moment upper bound -/

private lemma sum_selbergSupport_pairUpperSieveWeight_bijection {d W R R_p : ℕ}
    (hR_p : 1 ≤ R_p) {ι₁ ι₂ : Fin (d + 1)} (hι : ι₁ ≠ ι₂)
    (y : (Fin (d + 1) → ℕ) → ℝ) (g : (Fin (d + 1) → ℕ) → ℝ)
    (hg_zero : ∀ r, pairUpperSieveWeight W R R_p ι₁ ι₂ y r = 0 → g r = 0) :
    (∑ r ∈ selbergSupportFinset (d + 1) W (R * R_p ^ 2), g r) =
      ∑ r'' ∈ (selbergSupportFinset (d + 1) W R).filter (fun r'' ↦ r'' ι₁ = 1 ∧ r'' ι₂ = 1),
        ∑ s₁ ∈ sqfreeCoprimeFinset W R_p, ∑ s₂ ∈ sqfreeCoprimeFinset W R_p,
          g (pairTuple ι₁ ι₂ r'' s₁ s₂) := by
  classical
  set R_pair := R * R_p ^ 2
  set y_tilde := pairUpperSieveWeight W R R_p ι₁ ι₂ y
  set SupportRest :=
    (selbergSupportFinset (d + 1) W R).filter (fun r'' ↦ r'' ι₁ = 1 ∧ r'' ι₂ = 1)
  set S₁ := selbergSupportFinset (d + 1) W R_pair
  set S₁_nz := S₁.filter (fun r ↦ y_tilde r ≠ 0)
  set S₂ := SupportRest ×ˢ sqfreeCoprimeFinset W R_p ×ˢ sqfreeCoprimeFinset W R_p
  let fwd : (Fin (d + 1) → ℕ) → (Fin (d + 1) → ℕ) × ℕ × ℕ :=
    fun r ↦ (pairTuple ι₁ ι₂ r 1 1, r ι₁, r ι₂)
  let bwd : (Fin (d + 1) → ℕ) × ℕ × ℕ → (Fin (d + 1) → ℕ) :=
    fun p ↦ pairTuple ι₁ ι₂ p.1 p.2.1 p.2.2
  have hS₁_eq_nz : (∑ r ∈ S₁, g r) = ∑ r ∈ S₁_nz, g r := by
    refine (Finset.sum_subset (Finset.filter_subset _ S₁) fun r hrS₁ hrnot ↦ ?_).symm
    have hy0 : y_tilde r = 0 := by
      by_contra hne
      exact hrnot (Finset.mem_filter.mpr ⟨hrS₁, hne⟩)
    exact hg_zero r hy0
  have hinj : Set.InjOn fwd (S₁_nz : Set (Fin (d + 1) → ℕ)) := fun r₁ _ r₂ _ heq ↦ by
    have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg (fun p ↦ p.2.1) heq
    have h3 := congr_arg (fun p ↦ p.2.2) heq
    ext l
    by_cases hl₂ : l = ι₂
    · subst hl₂; exact h3
    · by_cases hl₁ : l = ι₁
      · subst hl₁; exact h2
      · simpa only [fwd, pairTuple_apply_of_ne hl₁ hl₂] using congr_fun h1 l
  have hsub : S₁_nz.image fwd ⊆ S₂ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
    rcases Finset.mem_filter.mp hr with ⟨_, hy_ne⟩
    dsimp [y_tilde] at hy_ne
    rw [pairUpperSieveWeight_def] at hy_ne
    dsimp only at hy_ne
    split_ifs at hy_ne with hc
    · rcases hc with ⟨_, hU_lt, hsq, hcop, hr₁_mem, hr₂_mem, _⟩
      have hprod_dvd : (∏ l, pairTuple ι₁ ι₂ r 1 1 l) ∣ ∏ l, r l := by
        rw [prod_eq_mul_restPairProd hι (pairTuple ι₁ ι₂ r 1 1),
          prod_eq_mul_restPairProd hι r, pairTuple_apply_left hι, pairTuple_apply_right,
          restPairProd_pairTuple, one_mul, one_mul]
        exact dvd_mul_left _ _
      have hprod_rest_eq : (∏ l, pairTuple ι₁ ι₂ r 1 1 l) = restPairProd ι₁ ι₂ r := by
        rw [prod_eq_mul_restPairProd hι (pairTuple ι₁ ι₂ r 1 1),
          pairTuple_apply_left hι, pairTuple_apply_right, restPairProd_pairTuple,
          one_mul, one_mul]
      have hr''_mem : pairTuple ι₁ ι₂ r 1 1 ∈ SupportRest :=
        Finset.mem_filter.mpr ⟨mem_selbergSupportFinset_iff.mpr
            ⟨hprod_rest_eq.symm ▸ hU_lt, hsq.squarefree_of_dvd hprod_dvd,
              hcop.coprime_dvd_left hprod_dvd⟩,
          pairTuple_apply_left hι r 1 1, pairTuple_apply_right ι₁ ι₂ r 1 1⟩
      exact Finset.mem_product.mpr ⟨hr''_mem, Finset.mem_product.mpr ⟨hr₁_mem, hr₂_mem⟩⟩
    · exact absurd rfl hy_ne
  have hbr : ∀ r, bwd (fwd r) = r := fun r ↦ by
    ext l
    by_cases hl₂ : l = ι₂
    · subst hl₂; simp [bwd, fwd, pairTuple]
    · by_cases hl₁ : l = ι₁
      · subst hl₁; simp [bwd, fwd, pairTuple, hl₂]
      · simp [bwd, fwd, pairTuple, hl₁, hl₂]
  have hS_bij : (∑ r ∈ S₁_nz, g r) = ∑ p ∈ S₂, g (bwd p) := by
    conv_lhs => arg 2; ext r; rw [← hbr r]
    rw [← Finset.sum_image (f := fun p ↦ g (bwd p)) hinj]
    refine Finset.sum_subset hsub fun p hpS₂ hpnot ↦ ?_
    rcases Finset.mem_product.mp hpS₂ with ⟨hp₁, _⟩
    have hp_rest := (Finset.mem_filter.mp hp₁).2
    have hfb : fwd (bwd p) = p := by
      rcases p with ⟨r'', s₁, s₂⟩
      dsimp [fwd, bwd]
      refine Prod.ext (funext fun l ↦ ?_)
        (Prod.ext (pairTuple_apply_left hι r'' s₁ s₂) (pairTuple_apply_right ι₁ ι₂ r'' s₁ s₂))
      dsimp only
      by_cases hl₂ : l = ι₂
      · rw [hl₂, pairTuple_apply_right]; exact hp_rest.2.symm
      · by_cases hl₁ : l = ι₁
        · rw [hl₁, pairTuple_apply_left hι]; exact hp_rest.1.symm
        · rw [pairTuple_apply_of_ne hl₁ hl₂, pairTuple_apply_of_ne hl₁ hl₂]
    have hy0 : y_tilde (bwd p) = 0 := by
      by_contra hne
      have hins := pairUpperSieveWeight_support hR_p hne
      have hmemS₁ : bwd p ∈ S₁_nz :=
        Finset.mem_filter.mpr ⟨mem_selbergSupportFinset_iff.mpr hins, hne⟩
      exact hpnot (Finset.mem_image.mpr ⟨bwd p, hmemS₁, hfb⟩)
    exact hg_zero (bwd p) hy0
  rw [hS₁_eq_nz, hS_bij, Finset.sum_product]; simp_rw [Finset.sum_product]; rfl

private lemma pairUpperSieveWeight_pairTuple_of_mem {d B₀ W R R_p : ℕ} (hB₀ : 129 ≤ B₀)
    (hR_p : 1 ≤ R_p) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {ι₁ ι₂ : Fin (d + 1)} (hι : ι₁ ≠ ι₂) {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 →
      (∏ l, r l) < R ∧ Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W ∧
        r ι₁ ≤ R_p ∧ r ι₂ ≤ R_p ∧
        primeInvTotientSum (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ≤ 1 / 4)
    {r'' : Fin (d + 1) → ℕ}
    (hr'' : r'' ∈ (selbergSupportFinset (d + 1) W R).filter (fun r'' ↦ r'' ι₁ = 1 ∧ r'' ι₂ = 1))
    (hF0 : pairProjectionWeight W R ι₁ ι₂ y r'' ≠ 0)
    {s₁ s₂ : ℕ} (hs₁ : s₁ ∈ sqfreeCoprimeFinset W R_p) (hs₂ : s₂ ∈ sqfreeCoprimeFinset W R_p) :
    0 < pairCompletionMass W R_p ι₁ ι₂ r'' ∧
      (1 / 4 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2 ≤ pairCompletionMass W R_p ι₁ ι₂ r'' ∧
      pairUpperSieveWeight W R R_p ι₁ ι₂ y (pairTuple ι₁ ι₂ r'' s₁ s₂) =
        if Squarefree (s₁ * s₂ * ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r'' l) ∧
            primeInvTotientSum s₁ ≤ 1 / 4 ∧ primeInvTotientSum s₂ ≤ 1 / 4 then
          (1 / 4 : ℝ) * pairProjectionWeight W R ι₁ ι₂ y r'' /
            pairCompletionMass W R_p ι₁ ι₂ r''
        else 0 := by
  rcases Finset.mem_filter.mp hr'' with ⟨hr''_sup, hr''₁, hr''₂⟩
  rcases mem_selbergSupportFinset_iff.mp hr''_sup with ⟨hr''_lt, hr''_sq, hr''_cop⟩
  set U'' := ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r'' l
  have hprod_r'' : (∏ l, r'' l) = U'' := by
    rw [prod_eq_mul_restPairProd hι r'', hr''₁, hr''₂, one_mul, one_mul]; rfl
  have hU_lt : U'' < R := hprod_r'' ▸ hr''_lt
  have hU_sq : Squarefree U'' := hprod_r'' ▸ hr''_sq
  have hU_cop : U''.Coprime W := hprod_r'' ▸ hr''_cop
  have hex : ∃ r₁₀ ∈ sqfreeCoprimeFinset W R, ∃ r₂₀ ∈ sqfreeCoprimeFinset W R,
      y (pairTuple ι₁ ι₂ r'' r₁₀ r₂₀) ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hF0
    rw [pairProjectionWeight_def]
    exact Finset.sum_eq_zero fun r₁ hr₁ ↦ Finset.sum_eq_zero fun r₂ hr₂ ↦ by
      simp [hnone r₁ hr₁ r₂ hr₂]
  rcases hex with ⟨r₁₀, _, r₂₀, _, hy_ne⟩
  have hU_pit : primeInvTotientSum U'' ≤ 1 / 4 := by
    have hpit := (hy_supp _ hy_ne).2.2.2.2.2
    have heq : (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, pairTuple ι₁ ι₂ r'' r₁₀ r₂₀ l) = U'' :=
      restPairProd_pairTuple ι₁ ι₂ r'' r₁₀ r₂₀
    rwa [heq] at hpit
  have hmass_ge : (1 / 4 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2 ≤
      pairCompletionMass W R_p ι₁ ι₂ r'' :=
    pairCompletionMass_ge hB₀ hW_primes ι₁ ι₂ hU_sq hU_pit
  have h1_mem : (1 : ℕ) ∈ sqfreeCoprimeFinset W R_p :=
    mem_sqfreeCoprimeFinset_iff.mpr ⟨le_rfl, hR_p, squarefree_one, Nat.coprime_one_left W⟩
  have hS_ge1 : (1 : ℝ) ≤ sqfreeTotientSum W (R_p : ℝ) := by
    rw [sqfreeTotientSum_def, Nat.floor_natCast]
    have h1_eq : (((1 : ℕ).totient : ℝ))⁻¹ = 1 := by simp
    rw [← h1_eq]
    exact Finset.single_le_sum (f := fun u : ℕ ↦ (u.totient : ℝ)⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) h1_mem
  have hmass_pos : 0 < pairCompletionMass W R_p ι₁ ι₂ r'' := by
    have : (1 / 4 : ℝ) * 1 ^ 2 ≤ (1 / 4 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hS_ge1 2) (by norm_num)
    linarith
  refine ⟨hmass_pos, hmass_ge, ?_⟩
  let r' := pairTuple ι₁ ι₂ r'' s₁ s₂
  have hU_r' : (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r' l) = U'' :=
    restPairProd_pairTuple ι₁ ι₂ r'' s₁ s₂
  have hprod_r' : (∏ l, r' l) = s₁ * s₂ * U'' := by
    dsimp [r']
    rw [prod_eq_mul_restPairProd hι (pairTuple ι₁ ι₂ r'' s₁ s₂),
      pairTuple_apply_left hι, pairTuple_apply_right, restPairProd_pairTuple]
    rfl
  have hs₁_cop := (mem_sqfreeCoprimeFinset_iff.mp hs₁).2.2.2
  have hs₂_cop := (mem_sqfreeCoprimeFinset_iff.mp hs₂).2.2.2
  have hcop_r' : (∏ l, r' l).Coprime W := by
    rw [hprod_r']
    exact (hs₁_cop.mul_left hs₂_cop).mul_left hU_cop
  have hr'₁ : r' ι₁ ∈ sqfreeCoprimeFinset W R_p := by
    dsimp [r']; rw [pairTuple_apply_left hι]; exact hs₁
  have hr'₂ : r' ι₂ ∈ sqfreeCoprimeFinset W R_p := by
    dsimp [r']; rw [pairTuple_apply_right]; exact hs₂
  have hmass_r' : pairCompletionMass W R_p ι₁ ι₂ r' = pairCompletionMass W R_p ι₁ ι₂ r'' :=
    pairCompletionMass_pairTuple W R_p ι₁ ι₂ r'' s₁ s₂
  have hproj_r' : pairProjectionWeight W R ι₁ ι₂ y r' = pairProjectionWeight W R ι₁ ι₂ y r'' :=
    pairProjectionWeight_pairTuple W R ι₁ ι₂ y r'' s₁ s₂
  rw [pairUpperSieveWeight_def]
  change (if ι₁ ≠ ι₂ ∧ (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r' l) < R ∧
        Squarefree (∏ l, r' l) ∧ (∏ l, r' l).Coprime W ∧
        r' ι₁ ∈ sqfreeCoprimeFinset W R_p ∧ r' ι₂ ∈ sqfreeCoprimeFinset W R_p ∧
        primeInvTotientSum (r' ι₁) ≤ 1 / 4 ∧ primeInvTotientSum (r' ι₂) ≤ 1 / 4 ∧
        0 < pairCompletionMass W R_p ι₁ ι₂ r' then
      (1 / 4 : ℝ) * pairProjectionWeight W R ι₁ ι₂ y r' / pairCompletionMass W R_p ι₁ ι₂ r'
    else 0) = _
  rw [hU_r', hprod_r', hmass_r', hproj_r']
  have hr'₁_pit : primeInvTotientSum (r' ι₁) = primeInvTotientSum s₁ := by
    dsimp [r']; rw [pairTuple_apply_left hι]
  have hr'₂_pit : primeInvTotientSum (r' ι₂) = primeInvTotientSum s₂ := by
    dsimp [r']; rw [pairTuple_apply_right]
  rw [hr'₁_pit, hr'₂_pit]
  by_cases hcond : Squarefree (s₁ * s₂ * U'') ∧ primeInvTotientSum s₁ ≤ 1 / 4 ∧
      primeInvTotientSum s₂ ≤ 1 / 4
  · have hcop_U : (s₁ * s₂ * U'').Coprime W := hprod_r' ▸ hcop_r'
    rw [ite_eq_left hcond, ite_eq_left ⟨hι, hU_lt, hcond.1, hcop_U, hr'₁, hr'₂, hcond.2.1,
      hcond.2.2, hmass_pos⟩]
  · rw [ite_eq_right hcond]
    split_ifs with hfull
    · exact absurd ⟨hfull.2.2.1, hfull.2.2.2.2.2.2.1, hfull.2.2.2.2.2.2.2.1⟩ hcond
    · rfl

private lemma prod_totient_pairTuple_eq {d : ℕ} {ι₁ ι₂ : Fin (d + 1)} (hι : ι₁ ≠ ι₂)
    {r'' : Fin (d + 1) → ℕ} (hr''₁ : r'' ι₁ = 1) (hr''₂ : r'' ι₂ = 1) (s₁ s₂ : ℕ) :
    (∏ l : Fin (d + 1), ((pairTuple ι₁ ι₂ r'' s₁ s₂ l).totient : ℝ)) =
      ((s₁.totient : ℝ) * (s₂.totient : ℝ)) * ∏ l : Fin (d + 1), ((r'' l).totient : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ι₁),
    ← Finset.mul_prod_erase (Finset.univ.erase ι₁) _
      (Finset.mem_erase.mpr ⟨hι.symm, Finset.mem_univ ι₂⟩),
    ← Finset.mul_prod_erase Finset.univ (fun l ↦ ((r'' l).totient : ℝ))
      (Finset.mem_univ ι₁),
    ← Finset.mul_prod_erase (Finset.univ.erase ι₁) (fun l ↦ ((r'' l).totient : ℝ))
      (Finset.mem_erase.mpr ⟨hι.symm, Finset.mem_univ ι₂⟩),
    pairTuple_apply_left hι, pairTuple_apply_right, hr''₁, hr''₂,
    Nat.totient_one, Nat.cast_one, one_mul, one_mul]
  have hcongr : ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂,
      ((pairTuple ι₁ ι₂ r'' s₁ s₂ l).totient : ℝ) =
      ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, ((r'' l).totient : ℝ) :=
    Finset.prod_congr rfl fun l hl ↦ by
      have hl₂ := (Finset.mem_erase.mp hl).1
      have hl₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      rw [pairTuple_apply_of_ne hl₁ hl₂]
  rw [hcongr, mul_assoc]

/-- Exact `Nat.progressionSieveSum` identity for `Nat.pairUpperSieveWeight`: whenever
$n + h_{\iota_1}$ and $n + h_{\iota_2}$ are primes $\ge \max(R, R \cdot R_p^2)$ (with $\iota_1 \ne
\iota_2$, $B_0 \ge 129$, $1 \le R_p$), the completed sieve sum at cutoff $R \cdot R_p^2$ equals
$\frac{1}{4}$ times the original sieve sum at cutoff $R$. -/
theorem progressionSieveSum_pairUpperSieveWeight_eq {d B₀ W R R_p : ℕ} (hB₀ : 129 ≤ B₀)
    (hR_p : 1 ≤ R_p) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {ι₁ ι₂ : Fin (d + 1)} (hι : ι₁ ≠ ι₂)
    {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 →
      (∏ l, r l) < R ∧ Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W ∧
        r ι₁ ≤ R_p ∧ r ι₂ ≤ R_p ∧
        primeInvTotientSum (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ≤ 1 / 4)
    {h : Fin (d + 1) → ℕ} {n : ℕ}
    (hp₁ : (n + h ι₁).Prime) (hR₁ : R ≤ n + h ι₁) (hRp₁ : R * R_p ^ 2 ≤ n + h ι₁)
    (hp₂ : (n + h ι₂).Prime) (hR₂ : R ≤ n + h ι₂) (hRp₂ : R * R_p ^ 2 ≤ n + h ι₂) :
    progressionSieveSum d W (R * R_p ^ 2) (pairUpperSieveWeight W R R_p ι₁ ι₂ y) h n =
      (1 / 4 : ℝ) * progressionSieveSum d W R y h n := by
  classical
  set R_pair := R * R_p ^ 2
  set y_tilde := pairUpperSieveWeight W R R_p ι₁ ι₂ y
  set SupportRest :=
    (selbergSupportFinset (d + 1) W R).filter (fun r'' ↦ r'' ι₁ = 1 ∧ r'' ι₂ = 1)
  have hprod_lt_coord : ∀ {R_cut : ℕ} {v : Fin (d + 1) → ℕ} (l : Fin (d + 1)),
      v ∈ selbergSupportFinset (d + 1) W R_cut → v l ≤ ∏ j, v j := fun l hv ↦
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mem_selbergSupportFinset_iff.mp hv).2.1.ne_zero)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  have hv_pair_one : ∀ {R_cut : ℕ} {v : Fin (d + 1) → ℕ},
      v ∈ selbergSupportFinset (d + 1) W R_cut →
      R_cut ≤ n + h ι₁ → R_cut ≤ n + h ι₂ →
      (∀ l, v l ∣ n + h l) → v ι₁ = 1 ∧ v ι₂ = 1 := by
    intro R_cut v hv hRc₁ hRc₂ hdvd
    have hv₁_lt : v ι₁ < n + h ι₁ :=
      (hprod_lt_coord ι₁ hv).trans_lt ((mem_selbergSupportFinset_iff.mp hv).1.trans_le hRc₁)
    have hv₂_lt : v ι₂ < n + h ι₂ :=
      (hprod_lt_coord ι₂ hv).trans_lt ((mem_selbergSupportFinset_iff.mp hv).1.trans_le hRc₂)
    exact ⟨(hp₁.eq_one_or_self_of_dvd _ (hdvd ι₁)).resolve_right hv₁_lt.ne,
      (hp₂.eq_one_or_self_of_dvd _ (hdvd ι₂)).resolve_right hv₂_lt.ne⟩
  have hlam_y : ∀ {v : Fin (d + 1) → ℕ},
      v ∈ selbergSupportFinset (d + 1) W R → v ι₁ = 1 → v ι₂ = 1 →
      selbergTupleLambda W R y v =
        (∏ l : Fin (d + 1), (ArithmeticFunction.moebius (v l) : ℝ) * (v l : ℝ)) *
          ∑ r'' ∈ SupportRest,
            if ∀ l, v l ∣ r'' l then
              pairProjectionWeight W R ι₁ ι₂ y r'' /
                ∏ l : Fin (d + 1), ((r'' l).totient : ℝ)
            else 0 := by
    intro v hv hv₁ hv₂
    rw [selbergTupleLambda_def, ite_eq_left hv]
    congr 1
    let fwd : (Fin (d + 1) → ℕ) → (Fin (d + 1) → ℕ) × ℕ × ℕ :=
      fun r ↦ (pairTuple ι₁ ι₂ r 1 1, r ι₁, r ι₂)
    let bwd : (Fin (d + 1) → ℕ) × ℕ × ℕ → (Fin (d + 1) → ℕ) :=
      fun p ↦ pairTuple ι₁ ι₂ p.1 p.2.1 p.2.2
    have hsplit_eq : (∑ r ∈ selbergSupportFinset (d + 1) W R,
          if ∀ l, v l ∣ r l then y r / ∏ l, ((r l).totient : ℝ) else 0) =
        ∑ p ∈ SupportRest ×ˢ sqfreeCoprimeFinset W R ×ˢ sqfreeCoprimeFinset W R,
          if ∀ l, v l ∣ bwd p l then y (bwd p) / ∏ l, ((bwd p l).totient : ℝ) else 0 := by
      let S₁ := selbergSupportFinset (d + 1) W R
      let S₂ := SupportRest ×ˢ sqfreeCoprimeFinset W R ×ˢ sqfreeCoprimeFinset W R
      have hinj : Set.InjOn fwd (S₁ : Set (Fin (d + 1) → ℕ)) := fun r₁ _ r₂ _ heq ↦ by
        have h1 := congr_arg Prod.fst heq
        have h2 := congr_arg (fun p ↦ p.2.1) heq
        have h3 := congr_arg (fun p ↦ p.2.2) heq
        ext l
        by_cases hl₂ : l = ι₂
        · subst hl₂; exact h3
        · by_cases hl₁ : l = ι₁
          · subst hl₁; exact h2
          · simpa only [fwd, pairTuple_apply_of_ne hl₁ hl₂] using congr_fun h1 l
      have hsub : S₁.image fwd ⊆ S₂ := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
        have hr_iff := mem_selbergSupportFinset_iff.mp hr
        have hprod_dvd : (∏ l, pairTuple ι₁ ι₂ r 1 1 l) ∣ ∏ l, r l := by
          rw [prod_eq_mul_restPairProd hι (pairTuple ι₁ ι₂ r 1 1),
            prod_eq_mul_restPairProd hι r, pairTuple_apply_left hι, pairTuple_apply_right,
            restPairProd_pairTuple, one_mul, one_mul]
          exact dvd_mul_left _ _
        have hr_pos : 1 ≤ ∏ l, r l := Nat.pos_of_ne_zero hr_iff.2.1.ne_zero
        have hr''_mem : pairTuple ι₁ ι₂ r 1 1 ∈ SupportRest :=
          Finset.mem_filter.mpr ⟨mem_selbergSupportFinset_iff.mpr
              ⟨(Nat.le_of_dvd hr_pos hprod_dvd).trans_lt hr_iff.1,
                hr_iff.2.1.squarefree_of_dvd hprod_dvd, hr_iff.2.2.coprime_dvd_left hprod_dvd⟩,
            pairTuple_apply_left hι r 1 1, pairTuple_apply_right ι₁ ι₂ r 1 1⟩
        have hr_pi : ∀ l, r l ∈ sqfreeCoprimeFinset W R := fun l ↦
          let hdvd : r l ∣ ∏ j, r j := Finset.dvd_prod_of_mem r (Finset.mem_univ l)
          let hsq_l := hr_iff.2.1.squarefree_of_dvd hdvd
          mem_sqfreeCoprimeFinset_iff.mpr ⟨Nat.pos_of_ne_zero hsq_l.ne_zero,
            (Nat.le_of_dvd hr_pos hdvd).trans hr_iff.1.le, hsq_l, hr_iff.2.2.coprime_dvd_left hdvd⟩
        exact Finset.mem_product.mpr ⟨hr''_mem, Finset.mem_product.mpr ⟨hr_pi ι₁, hr_pi ι₂⟩⟩
      have hterm_fwd : ∀ r ∈ S₁,
          (if ∀ l, v l ∣ r l then y r / ∏ l, ((r l).totient : ℝ) else 0) =
            if ∀ l, v l ∣ bwd (fwd r) l then
              y (bwd (fwd r)) / ∏ l, ((bwd (fwd r) l).totient : ℝ)
            else 0 := fun r _ ↦ by
        have hbr : bwd (fwd r) = r := by
          ext l
          by_cases hl₂ : l = ι₂
          · subst hl₂; simp [bwd, fwd, pairTuple]
          · by_cases hl₁ : l = ι₁
            · subst hl₁; simp [bwd, fwd, pairTuple, hl₂]
            · simp [bwd, fwd, pairTuple, hl₁, hl₂]
        rw [hbr]
      rw [Finset.sum_congr rfl hterm_fwd,
        ← Finset.sum_image (f := fun p ↦ if ∀ l, v l ∣ bwd p l then
          y (bwd p) / ∏ l, ((bwd p l).totient : ℝ) else 0) hinj]
      refine Finset.sum_subset hsub fun p hpS₂ hpnot ↦ ?_
      rcases Finset.mem_product.mp hpS₂ with ⟨hp₁, _⟩
      have hp_rest := (Finset.mem_filter.mp hp₁).2
      have hfb : fwd (bwd p) = p := by
        rcases p with ⟨r'', r₁, r₂⟩
        dsimp [fwd, bwd]
        refine Prod.ext (funext fun l ↦ ?_)
          (Prod.ext (pairTuple_apply_left hι r'' r₁ r₂) (pairTuple_apply_right ι₁ ι₂ r'' r₁ r₂))
        dsimp only
        by_cases hl₂ : l = ι₂
        · rw [hl₂, pairTuple_apply_right]; exact hp_rest.2.symm
        · by_cases hl₁ : l = ι₁
          · rw [hl₁, pairTuple_apply_left hι]; exact hp_rest.1.symm
          · rw [pairTuple_apply_of_ne hl₁ hl₂, pairTuple_apply_of_ne hl₁ hl₂]
      have hy0 : y (bwd p) = 0 := by
        by_contra hne
        have hins := hy_supp _ hne
        have hmemS₁ : bwd p ∈ S₁ :=
          mem_selbergSupportFinset_iff.mpr ⟨hins.1, hins.2.1, hins.2.2.1⟩
        exact hpnot (Finset.mem_image.mpr ⟨bwd p, hmemS₁, hfb⟩)
      simp [hy0]
    rw [hsplit_eq, Finset.sum_product]; simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r'' hr'' ↦ ?_
    have hr''_pair := (Finset.mem_filter.mp hr'').2
    have hdvd_iff : ∀ r₁ r₂ : ℕ, (∀ l, v l ∣ bwd (r'', r₁, r₂) l) ↔ (∀ l, v l ∣ r'' l) := by
      intro r₁ r₂; constructor <;> intro h l
      · by_cases hl₂ : l = ι₂
        · subst hl₂; rw [hr''_pair.2, hv₂]
        · by_cases hl₁ : l = ι₁
          · subst hl₁; rw [hr''_pair.1, hv₁]
          · simpa only [bwd, pairTuple_apply_of_ne hl₁ hl₂] using h l
      · by_cases hl₂ : l = ι₂
        · subst hl₂; rw [hv₂]; exact one_dvd _
        · by_cases hl₁ : l = ι₁
          · subst hl₁; rw [hv₁]; exact one_dvd _
          · simpa only [bwd, pairTuple_apply_of_ne hl₁ hl₂] using h l
    by_cases hvr'' : ∀ l, v l ∣ r'' l
    · rw [ite_eq_left hvr'', pairProjectionWeight_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      rw [ite_eq_left ((hdvd_iff r₁ r₂).mpr hvr'')]
      have htot := prod_totient_pairTuple_eq hι hr''_pair.1 hr''_pair.2 r₁ r₂
      change y (pairTuple ι₁ ι₂ r'' r₁ r₂) /
          ∏ l : Fin (d + 1), ((pairTuple ι₁ ι₂ r'' r₁ r₂ l).totient : ℝ) = _
      rw [htot, div_div]
    · rw [ite_eq_right hvr'']
      exact Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦
        ite_eq_right fun hc ↦ hvr'' ((hdvd_iff r₁ r₂).mp hc)
  have hlam_ytilde : ∀ {v : Fin (d + 1) → ℕ},
      v ∈ selbergSupportFinset (d + 1) W R_pair → v ι₁ = 1 → v ι₂ = 1 →
      selbergTupleLambda W R_pair y_tilde v =
        if v ∈ selbergSupportFinset (d + 1) W R then
          (1 / 4 : ℝ) * selbergTupleLambda W R y v
        else 0 := by
    intro v hv hv₁ hv₂
    have hlam_raw :
        selbergTupleLambda W R_pair y_tilde v =
          (∏ l : Fin (d + 1), (ArithmeticFunction.moebius (v l) : ℝ) * (v l : ℝ)) *
            ∑ r'' ∈ SupportRest,
              if ∀ l, v l ∣ r'' l then
                (1 / 4 : ℝ) *
                  (pairProjectionWeight W R ι₁ ι₂ y r'' /
                    ∏ l : Fin (d + 1), ((r'' l).totient : ℝ))
              else 0 := by
      rw [selbergTupleLambda_def, ite_eq_left hv]
      congr 1
      let g : (Fin (d + 1) → ℕ) → ℝ := fun r ↦
        if ∀ l, v l ∣ r l then y_tilde r / ∏ l, ((r l).totient : ℝ) else 0
      change (∑ r ∈ selbergSupportFinset (d + 1) W R_pair, g r) = _
      rw [sum_selbergSupport_pairUpperSieveWeight_bijection hR_p hι y g
        (fun r hy0 ↦ by dsimp [g]; change y_tilde r = 0 at hy0; simp [hy0])]
      refine Finset.sum_congr rfl fun r'' hr'' ↦ ?_
      have hr''_pair := (Finset.mem_filter.mp hr'').2
      have hdvd_iff : ∀ s₁ s₂ : ℕ,
          (∀ l, v l ∣ pairTuple ι₁ ι₂ r'' s₁ s₂ l) ↔ (∀ l, v l ∣ r'' l) := by
        intro s₁ s₂; constructor <;> intro h l
        · by_cases hl₂ : l = ι₂
          · subst hl₂; rw [hr''_pair.2, hv₂]
          · by_cases hl₁ : l = ι₁
            · subst hl₁; rw [hr''_pair.1, hv₁]
            · simpa only [pairTuple_apply_of_ne hl₁ hl₂] using h l
        · by_cases hl₂ : l = ι₂
          · subst hl₂; rw [hv₂]; exact one_dvd _
          · by_cases hl₁ : l = ι₁
            · subst hl₁; rw [hv₁]; exact one_dvd _
            · simpa only [pairTuple_apply_of_ne hl₁ hl₂] using h l
      by_cases hvr'' : ∀ l, v l ∣ r'' l
      · rw [ite_eq_left hvr'']
        by_cases hF0 : pairProjectionWeight W R ι₁ ι₂ y r'' = 0
        · have hzero : ∀ s₁ ∈ sqfreeCoprimeFinset W R_p, ∀ s₂ ∈ sqfreeCoprimeFinset W R_p,
              g (pairTuple ι₁ ι₂ r'' s₁ s₂) = 0 := fun s₁ _ s₂ _ ↦ by
            have hy0 : y_tilde (pairTuple ι₁ ι₂ r'' s₁ s₂) = 0 := by
              dsimp [y_tilde]
              rw [pairUpperSieveWeight_def, pairProjectionWeight_pairTuple, hF0]
              simp
            dsimp [g]; rw [hy0, zero_div, ite_self]
          rw [Finset.sum_eq_zero fun s₁ hs₁ ↦ Finset.sum_eq_zero fun s₂ hs₂ ↦
            hzero s₁ hs₁ s₂ hs₂]
          simp [hF0]
        · set M := pairCompletionMass W R_p ι₁ ι₂ r''
          set C := (1 / 4 : ℝ) *
            (pairProjectionWeight W R ι₁ ι₂ y r'' / ∏ l, ((r'' l).totient : ℝ))
          have hterm : ∀ s₁ ∈ sqfreeCoprimeFinset W R_p, ∀ s₂ ∈ sqfreeCoprimeFinset W R_p,
              g (pairTuple ι₁ ι₂ r'' s₁ s₂) =
                (C / M) *
                  if Squarefree (s₁ * s₂ * ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r'' l) ∧
                      primeInvTotientSum s₁ ≤ 1 / 4 ∧ primeInvTotientSum s₂ ≤ 1 / 4 then
                    ((s₁.totient : ℝ) * (s₂.totient : ℝ))⁻¹
                  else 0 := fun s₁ hs₁ s₂ hs₂ ↦ by
            have hm := pairUpperSieveWeight_pairTuple_of_mem hB₀ hR_p hW_primes hι hy_supp
              hr'' hF0 hs₁ hs₂
            dsimp [g, y_tilde]
            rw [ite_eq_left ((hdvd_iff s₁ s₂).mpr hvr''), hm.2.2,
              prod_totient_pairTuple_eq hι hr''_pair.1 hr''_pair.2 s₁ s₂]
            split_ifs
            · dsimp [C, M]; ring
            · simp
          have hM_def : M =
              ∑ s₁ ∈ sqfreeCoprimeFinset W R_p, ∑ s₂ ∈ sqfreeCoprimeFinset W R_p,
                if Squarefree (s₁ * s₂ * ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r'' l) ∧
                    primeInvTotientSum s₁ ≤ 1 / 4 ∧ primeInvTotientSum s₂ ≤ 1 / 4 then
                  ((s₁.totient : ℝ) * (s₂.totient : ℝ))⁻¹
                else 0 := pairCompletionMass_def W R_p ι₁ ι₂ r''
          have hsum_eq :
              (∑ s₁ ∈ sqfreeCoprimeFinset W R_p, ∑ s₂ ∈ sqfreeCoprimeFinset W R_p,
                g (pairTuple ι₁ ι₂ r'' s₁ s₂)) = (C / M) * M := by
            rw [Finset.sum_congr rfl fun s₁ hs₁ ↦ Finset.sum_congr rfl fun s₂ hs₂ ↦
              hterm s₁ hs₁ s₂ hs₂]
            simp_rw [← Finset.mul_sum]
            rw [← hM_def]
          have hmass_ne : M ≠ 0 :=
            (pairUpperSieveWeight_pairTuple_of_mem hB₀ hR_p hW_primes hι hy_supp hr'' hF0
              (mem_sqfreeCoprimeFinset_iff.mpr
                ⟨le_rfl, hR_p, squarefree_one, Nat.coprime_one_left W⟩)
              (mem_sqfreeCoprimeFinset_iff.mpr
                ⟨le_rfl, hR_p, squarefree_one, Nat.coprime_one_left W⟩)
              ).1.ne'
          rw [hsum_eq, div_mul_cancel₀ C hmass_ne]
      · rw [ite_eq_right hvr'']
        exact Finset.sum_eq_zero fun s₁ _ ↦ Finset.sum_eq_zero fun s₂ _ ↦ by
          dsimp [g]; rw [ite_eq_right fun hc ↦ hvr'' ((hdvd_iff s₁ s₂).mp hc)]
    rw [hlam_raw]
    by_cases hvR : v ∈ selbergSupportFinset (d + 1) W R
    · rw [ite_eq_left hvR, hlam_y hvR hv₁ hv₂]
      have hpull : (∑ r'' ∈ SupportRest,
          if ∀ l, v l ∣ r'' l then
            (1 / 4 : ℝ) *
              (pairProjectionWeight W R ι₁ ι₂ y r'' / ∏ l : Fin (d + 1), ((r'' l).totient : ℝ))
          else 0) =
          (1 / 4 : ℝ) * ∑ r'' ∈ SupportRest,
            if ∀ l, v l ∣ r'' l then
              pairProjectionWeight W R ι₁ ι₂ y r'' / ∏ l : Fin (d + 1), ((r'' l).totient : ℝ)
            else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r'' _ ↦ by split_ifs <;> ring
      rw [hpull]; ring
    · rw [ite_eq_right hvR]
      have hv_iff := mem_selbergSupportFinset_iff.mp hv
      have hR_le_prod : R ≤ ∏ l, v l := by
        by_contra hlt
        exact hvR (mem_selbergSupportFinset_iff.mpr ⟨not_le.mp hlt, hv_iff.2.1, hv_iff.2.2⟩)
      have hzero_sum : (∑ r'' ∈ SupportRest,
          if ∀ l, v l ∣ r'' l then
            (1 / 4 : ℝ) *
              (pairProjectionWeight W R ι₁ ι₂ y r'' / ∏ l : Fin (d + 1), ((r'' l).totient : ℝ))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun r'' hr'' ↦ ite_eq_right fun hdvd ↦ ?_
        have hr''_sup := (Finset.mem_filter.mp hr'').1
        have hr''_iff := mem_selbergSupportFinset_iff.mp hr''_sup
        have hdvd_prod : (∏ l, v l) ∣ ∏ l, r'' l :=
          Finset.prod_dvd_prod_of_dvd v r'' fun l _ ↦ hdvd l
        have hr''_pos : 1 ≤ ∏ l, r'' l := Nat.pos_of_ne_zero hr''_iff.2.1.ne_zero
        have hle := Nat.le_of_dvd hr''_pos hdvd_prod
        omega
      rw [hzero_sum, mul_zero]
  have hsub_R_Rpair : selbergSupportFinset (d + 1) W R ⊆ selbergSupportFinset (d + 1) W R_pair := by
    intro v hv
    have hv_iff := mem_selbergSupportFinset_iff.mp hv
    have hR_le : R ≤ R_pair := by
      have : 1 ≤ R_p ^ 2 := Nat.one_le_pow 2 R_p hR_p
      simpa [R_pair] using Nat.le_mul_of_pos_right R this
    exact mem_selbergSupportFinset_iff.mpr ⟨hv_iff.1.trans_le hR_le, hv_iff.2.1, hv_iff.2.2⟩
  rw [progressionSieveSum_def, progressionSieveSum_def]
  have hLHS :
      (∑ v ∈ selbergSupportFinset (d + 1) W R_pair,
        if ∀ i, v i ∣ n + h i then selbergTupleLambda W R_pair y_tilde v else 0) =
      ∑ v ∈ selbergSupportFinset (d + 1) W R_pair,
        if v ∈ selbergSupportFinset (d + 1) W R then
          if ∀ i, v i ∣ n + h i then (1 / 4 : ℝ) * selbergTupleLambda W R y v else 0
        else 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    by_cases hdvd : ∀ i, v i ∣ n + h i
    · have hv12 := hv_pair_one hv hRp₁ hRp₂ hdvd
      rw [ite_eq_left hdvd, hlam_ytilde hv hv12.1 hv12.2]
      by_cases hvR : v ∈ selbergSupportFinset (d + 1) W R
      · rw [ite_eq_left hvR, ite_eq_left hvR, ite_eq_left hdvd]
      · rw [ite_eq_right hvR, ite_eq_right hvR]
    · rw [ite_eq_right hdvd]; split_ifs <;> rfl
  rw [hLHS, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_R_Rpair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> ring

/-- Second-moment upper bound for `Nat.pairUpperSieveWeight`: the weighted reciprocal-totient sum
of `pairUpperSieveWeight ^ 2` over `selbergSupportFinset (d + 1) W (R * R_p ^ 2)` is bounded by
`((1 / 4) / (sqfreeTotientSum W R_p) ^ 2)` times the marginalized `pairProjectionWeight ^ 2` sum
over `SupportRest`. -/
theorem sum_pairUpperSieveWeight_sq_div_totient_le {d B₀ W R R_p : ℕ} (hB₀ : 129 ≤ B₀)
    (hR_p : 1 ≤ R_p) (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {ι₁ ι₂ : Fin (d + 1)} (hι : ι₁ ≠ ι₂)
    {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 →
      (∏ l, r l) < R ∧ Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W ∧
        r ι₁ ≤ R_p ∧ r ι₂ ≤ R_p ∧
        primeInvTotientSum (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ≤ 1 / 4) :
    (∑ r ∈ selbergSupportFinset (d + 1) W (R * R_p ^ 2),
        (pairUpperSieveWeight W R R_p ι₁ ι₂ y r) ^ 2 / ∏ l : Fin (d + 1), ((r l).totient : ℝ)) ≤
      ((1 / 4 : ℝ) / (sqfreeTotientSum W (R_p : ℝ)) ^ 2) *
        ∑ r'' ∈ (selbergSupportFinset (d + 1) W R).filter (fun r'' ↦ r'' ι₁ = 1 ∧ r'' ι₂ = 1),
          (pairProjectionWeight W R ι₁ ι₂ y r'') ^ 2 /
            ∏ l : Fin (d + 1), ((r'' l).totient : ℝ) := by
  set y_tilde := pairUpperSieveWeight W R R_p ι₁ ι₂ y
  set SupportRest :=
    (selbergSupportFinset (d + 1) W R).filter (fun r'' ↦ r'' ι₁ = 1 ∧ r'' ι₂ = 1)
  let g : (Fin (d + 1) → ℕ) → ℝ :=
    fun r ↦ (y_tilde r) ^ 2 / ∏ l : Fin (d + 1), ((r l).totient : ℝ)
  change (∑ r ∈ selbergSupportFinset (d + 1) W (R * R_p ^ 2), g r) ≤ _
  rw [sum_selbergSupport_pairUpperSieveWeight_bijection hR_p hι y g
    (fun r hy0 ↦ by
      dsimp [g]; change y_tilde r = 0 at hy0; rw [hy0, zero_pow two_ne_zero, zero_div]),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun r'' hr'' ↦ ?_
  have hr''_pair := (Finset.mem_filter.mp hr'').2
  by_cases hF0 : pairProjectionWeight W R ι₁ ι₂ y r'' = 0
  · have hzero : ∀ s₁ ∈ sqfreeCoprimeFinset W R_p, ∀ s₂ ∈ sqfreeCoprimeFinset W R_p,
        g (pairTuple ι₁ ι₂ r'' s₁ s₂) = 0 := fun s₁ _ s₂ _ ↦ by
      have hy0 : y_tilde (pairTuple ι₁ ι₂ r'' s₁ s₂) = 0 := by
        dsimp [y_tilde]
        rw [pairUpperSieveWeight_def, pairProjectionWeight_pairTuple, hF0]
        simp
      dsimp [g]; rw [hy0, zero_pow two_ne_zero, zero_div]
    rw [Finset.sum_eq_zero fun s₁ hs₁ ↦ Finset.sum_eq_zero fun s₂ hs₂ ↦ hzero s₁ hs₁ s₂ hs₂]
    simp [hF0]
  · have h1_mem : (1 : ℕ) ∈ sqfreeCoprimeFinset W R_p :=
      mem_sqfreeCoprimeFinset_iff.mpr ⟨le_rfl, hR_p, squarefree_one, Nat.coprime_one_left W⟩
    have hm₀ := pairUpperSieveWeight_pairTuple_of_mem hB₀ hR_p hW_primes hι hy_supp
      hr'' hF0 h1_mem h1_mem
    set M := pairCompletionMass W R_p ι₁ ι₂ r''
    set Q := (pairProjectionWeight W R ι₁ ι₂ y r'') ^ 2 /
      ∏ l : Fin (d + 1), ((r'' l).totient : ℝ)
    have hQ_nn : 0 ≤ Q := div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hS_ge1 : (1 : ℝ) ≤ sqfreeTotientSum W (R_p : ℝ) := by
      rw [sqfreeTotientSum_def, Nat.floor_natCast]
      have h1_eq : (((1 : ℕ).totient : ℝ))⁻¹ = 1 := by simp
      rw [← h1_eq]
      exact Finset.single_le_sum (f := fun u : ℕ ↦ (u.totient : ℝ)⁻¹)
        (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) h1_mem
    have hS2_pos : 0 < (sqfreeTotientSum W (R_p : ℝ)) ^ 2 := by positivity
    have hterm : ∀ s₁ ∈ sqfreeCoprimeFinset W R_p, ∀ s₂ ∈ sqfreeCoprimeFinset W R_p,
        g (pairTuple ι₁ ι₂ r'' s₁ s₂) =
          ((1 / 16 : ℝ) * Q / M ^ 2) *
            if Squarefree (s₁ * s₂ * ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r'' l) ∧
                primeInvTotientSum s₁ ≤ 1 / 4 ∧ primeInvTotientSum s₂ ≤ 1 / 4 then
              ((s₁.totient : ℝ) * (s₂.totient : ℝ))⁻¹
            else 0 := fun s₁ hs₁ s₂ hs₂ ↦ by
      have hm := pairUpperSieveWeight_pairTuple_of_mem hB₀ hR_p hW_primes hι hy_supp
        hr'' hF0 hs₁ hs₂
      dsimp [g, y_tilde]
      rw [hm.2.2, prod_totient_pairTuple_eq hι hr''_pair.1 hr''_pair.2 s₁ s₂]
      split_ifs
      · dsimp [Q, M]; ring
      · simp
    have hM_def : M =
        ∑ s₁ ∈ sqfreeCoprimeFinset W R_p, ∑ s₂ ∈ sqfreeCoprimeFinset W R_p,
          if Squarefree (s₁ * s₂ * ∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r'' l) ∧
              primeInvTotientSum s₁ ≤ 1 / 4 ∧ primeInvTotientSum s₂ ≤ 1 / 4 then
            ((s₁.totient : ℝ) * (s₂.totient : ℝ))⁻¹
          else 0 := pairCompletionMass_def W R_p ι₁ ι₂ r''
    have hsum_eq :
        (∑ s₁ ∈ sqfreeCoprimeFinset W R_p, ∑ s₂ ∈ sqfreeCoprimeFinset W R_p,
          g (pairTuple ι₁ ι₂ r'' s₁ s₂)) = ((1 / 16 : ℝ) * Q / M ^ 2) * M := by
      rw [Finset.sum_congr rfl fun s₁ hs₁ ↦ Finset.sum_congr rfl fun s₂ hs₂ ↦
        hterm s₁ hs₁ s₂ hs₂]
      simp_rw [← Finset.mul_sum]
      rw [← hM_def]
    have hM_pos : 0 < M := hm₀.1
    have hM_ge : (1 / 4 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2 ≤ M := hm₀.2.1
    calc (∑ s₁ ∈ sqfreeCoprimeFinset W R_p, ∑ s₂ ∈ sqfreeCoprimeFinset W R_p,
            g (pairTuple ι₁ ι₂ r'' s₁ s₂))
        = (1 / 16 : ℝ) * Q / M := by rw [hsum_eq]; field_simp [hM_pos.ne']
      _ ≤ (1 / 16 : ℝ) * Q / ((1 / 4 : ℝ) * (sqfreeTotientSum W (R_p : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hQ_nn) (by positivity) hM_ge
      _ = ((1 / 4 : ℝ) / (sqfreeTotientSum W (R_p : ℝ)) ^ 2) * Q := by ring

/-- Pointwise-summed prime-pair sieve inequality on `Nat.progressionAPWindow`: the sum of
`progressionSieveWeight d W R y h n` over pairs with both $n + h_{\iota_1}$ and $n + h_{\iota_2}$
prime is at most $16$ times the full progression sieve weight sum of
`pairUpperSieveWeight W R R_p ι₁ ι₂ y` at cutoff $R \cdot R_p^2$. -/
theorem sum_pairUpperSieveWeight_le {d B₀ W R R_p N ν₀ : ℕ} (hB₀ : 129 ≤ B₀)
    (hR_p : 1 ≤ R_p) (hRN : R ≤ N) (hRpN : R * R_p ^ 2 ≤ N)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ B₀ → p ∣ W)
    {ι₁ ι₂ : Fin (d + 1)} (hι : ι₁ ≠ ι₂)
    {y : (Fin (d + 1) → ℕ) → ℝ}
    (hy_supp : ∀ r, y r ≠ 0 →
      (∏ l, r l) < R ∧ Squarefree (∏ l, r l) ∧ (∏ l, r l).Coprime W ∧
        r ι₁ ≤ R_p ∧ r ι₂ ≤ R_p ∧
        primeInvTotientSum (∏ l ∈ (Finset.univ.erase ι₁).erase ι₂, r l) ≤ 1 / 4)
    (h : Fin (d + 1) → ℕ) :
    (∑ n ∈ (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h ι₁).Prime ∧ (n + h ι₂).Prime),
        progressionSieveWeight d W R y h n) ≤
      16 * ∑ n ∈ progressionAPWindow N W ν₀,
        progressionSieveWeight d W (R * R_p ^ 2) (pairUpperSieveWeight W R R_p ι₁ ι₂ y) h n := by
  set P_pair := (progressionAPWindow N W ν₀).filter (fun n ↦ (n + h ι₁).Prime ∧ (n + h ι₂).Prime)
  calc ∑ n ∈ P_pair, progressionSieveWeight d W R y h n
      = ∑ n ∈ P_pair,
          16 * progressionSieveWeight d W (R * R_p ^ 2)
            (pairUpperSieveWeight W R R_p ι₁ ι₂ y) h n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rcases Finset.mem_filter.mp hn with ⟨hnW, hp₁, hp₂⟩
        have hn_ge_N : N ≤ n := (mem_progressionAPWindow_iff.mp hnW).1
        have heq := progressionSieveSum_pairUpperSieveWeight_eq hB₀ hR_p hW_primes hι hy_supp
          (h := h) (n := n) hp₁ (by omega) (by omega) hp₂ (by omega) (by omega)
        have hsum_eq : progressionSieveSum d W R y h n =
            4 * progressionSieveSum d W (R * R_p ^ 2)
              (pairUpperSieveWeight W R R_p ι₁ ι₂ y) h n := by linarith
        rw [progressionSieveWeight_def, progressionSieveWeight_def, hsum_eq]
        ring
    _ = 16 * ∑ n ∈ P_pair,
          progressionSieveWeight d W (R * R_p ^ 2)
            (pairUpperSieveWeight W R R_p ι₁ ι₂ y) h n := (Finset.mul_sum _ _ _).symm
    _ ≤ 16 * ∑ n ∈ progressionAPWindow N W ν₀,
          progressionSieveWeight d W (R * R_p ^ 2)
            (pairUpperSieveWeight W R R_p ι₁ ι₂ y) h n :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            progressionSieveWeight_nonneg _ _ _ _ _ _)
          (by norm_num)

end Nat
