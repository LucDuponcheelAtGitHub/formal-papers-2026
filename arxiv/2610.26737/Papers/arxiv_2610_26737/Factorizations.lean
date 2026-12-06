module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Harrison Lemley and David Chew,
"The sum-product conjecture holds for fixed-field lattice product constructions",
arXiv:2610.26737 (v1), https://arxiv.org/abs/2610.26737. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_26737.Defs

import PaperLib.NumberTheory.NumberField.UnitHeightCount

/-!
# Factorizations of Bounded Algebraic Integers, Coefficient Product Growth, and Scale Forcing

Product-growth estimates for admissible coefficient sets and scale-forcing consequences under
multiplicative saving in a fixed number field $F$, proved under standard Lean axioms:

1. **Ideal-divisor bound**: `Papers.arxiv_2610_26737.idealDivisorCount` ($\tau_F(\mathfrak{a})$),
   finiteness of integral ideal divisors of any nonzero ideal $\mathfrak{a} \subseteq
   \mathcal{O}_F$, and the uniform divisor bound $\tau_F(\mathfrak{a}) \ll_{F, \eta}
   (N\mathfrak{a})^\eta$ for every $\eta > 0$.
2. **Bounded integral factorizations**: `Papers.arxiv_2610_26737.mulFactorizationCount` ($r_Q(z)$),
   the sum-of-squares identity $\sum_{z \in Q \cdot Q} r_Q(z) = |Q|^2$, and the uniform bound
   $r_Q(z) \ll_{F, \eta} T^\eta$ for finite subsets $Q \subseteq \mathcal{O}_F \setminus \{0\}$
   whose complex conjugates have modulus at most $T \ge 2$, combining the ideal-divisor bound with
   Lang's unit-height counting bound on $\mathcal{O}_F^\times$.
3. **Near-quadratic product growth of admissible coefficients**: for every
   $(C_P, \kappa)$-admissible coefficient set $P \subseteq F$ and every $\varepsilon > 0$,
   $|(P \setminus \{0\})(P \setminus \{0\})| \gg_{F, C_P, \kappa, \varepsilon}
   |P \setminus \{0\}|^{2 - \varepsilon}$, together with the uniform and asymptotic forms for
   admissible coefficient families.
4. **Scale forcing under product saving**: if $A = P G_0$ satisfies $|A A| \le |A|^{2 - \delta}$
   for fixed $\delta \in (0, 1]$, then $|P \setminus \{0\}|^{\delta / 2} \ll |G_0|^{2 - \delta}$;
   when $G \subseteq \Gamma$ is a full-dimensional multiplicative lattice set at scale $Y \ge 2$,
   this forces $|P \setminus \{0\}| \ll Y^{2 \rho (2 - \delta) / \delta}$ and
   $R(P) \ll \log Y$.

## Main declarations

* `Papers.arxiv_2610_26737.idealDivisorCount`, `Papers.arxiv_2610_26737.idealDivisorCount_def`,
  `Papers.arxiv_2610_26737.idealDivisorCount_one`, `Papers.arxiv_2610_26737.finite_idealDivisors`,
  `Papers.arxiv_2610_26737.exists_idealDivisorCount_le_absNorm_rpow`: divisor function
  $\tau_F(\mathfrak{a})$ on ideals of $\mathcal{O}_F$, finiteness for $\mathfrak{a} \ne 0$, and the
  subpolynomial norm bound $\tau_F(\mathfrak{a}) \le C (N\mathfrak{a})^\eta$.
* `Papers.arxiv_2610_26737.mulFactorizationCount`,
  `Papers.arxiv_2610_26737.mulFactorizationCount_def`,
  `Papers.arxiv_2610_26737.mulFactorizationCount_empty`,
  `Papers.arxiv_2610_26737.mulFactorizationCount_eq_zero_of_notMem_mul`,
  `Papers.arxiv_2610_26737.sum_mulFactorizationCount_eq_sq`,
  `Papers.arxiv_2610_26737.exists_mulFactorizationCount_le_rpow`: multiplicative representation
  count $r_Q(z)$, total fiber identity $\sum_{z \in Q \cdot Q} r_Q(z) = |Q|^2$, and the bound
  $r_Q(z) \le C T^\eta$ for bounded nonzero algebraic integers.
* `Papers.arxiv_2610_26737.exists_ncard_mul_self_ge_of_isAdmissibleCoeffSet`,
  `Papers.arxiv_2610_26737.exists_ncard_mul_self_ge_of_isAdmissibleCoeffFamily`,
  `Papers.arxiv_2610_26737.eventually_ncard_mul_self_ge_rpow_of_isAdmissibleCoeffFamily`:
  near-quadratic growth of $|P^* P^*|$ for admissible coefficient sets and families.
* `Papers.arxiv_2610_26737.exists_scale_forcing_of_product_saving`,
  `Papers.arxiv_2610_26737.exists_forced_scales_of_isMulLatticeSetAt`: scale-forcing bounds on
  $|P \setminus \{0\}|$ and $R(P)$ whenever $A = P G$ has a multiplicative power saving
  $|A A| \le |A|^{2 - \delta}$.

## Source correspondence

* `main.tex` (`arXiv:2610.26737v1`):
  * `\label{lem:ideal-divisors}`: `Papers.arxiv_2610_26737.idealDivisorCount`,
    `Papers.arxiv_2610_26737.finite_idealDivisors`,
    `Papers.arxiv_2610_26737.exists_idealDivisorCount_le_absNorm_rpow`.
  * `\label{lem:integral-factorizations}`: `Papers.arxiv_2610_26737.mulFactorizationCount`,
    `Papers.arxiv_2610_26737.sum_mulFactorizationCount_eq_sq`,
    `Papers.arxiv_2610_26737.exists_mulFactorizationCount_le_rpow`.
  * `\label{cor:coefficient-products}`:
    `Papers.arxiv_2610_26737.exists_ncard_mul_self_ge_of_isAdmissibleCoeffSet`,
    `Papers.arxiv_2610_26737.exists_ncard_mul_self_ge_of_isAdmissibleCoeffFamily`,
    `Papers.arxiv_2610_26737.eventually_ncard_mul_self_ge_rpow_of_isAdmissibleCoeffFamily`.
  * `\label{lem:scale-forcing}`, `\label{eq:forced-scales}`:
    `Papers.arxiv_2610_26737.exists_scale_forcing_of_product_saving`,
    `Papers.arxiv_2610_26737.exists_forced_scales_of_isMulLatticeSetAt`.

## Formalization notes

None.
-/

public section

open IsDedekindDomain
open scoped NumberField Pointwise

namespace Papers.arxiv_2610_26737

open NumberField

/-! ### Ideal-divisor bound -/

section IdealDivisors

variable {F : Type*} [Field F]

/-- The number $\tau_F(\mathfrak{a})$ of integral ideal divisors of an ideal
$\mathfrak{a} \subseteq \mathcal{O}_F$. -/
noncomputable def idealDivisorCount (I : Ideal (𝓞 F)) : ℕ :=
  {J : Ideal (𝓞 F) | J ∣ I}.ncard

/-- Defining formula for `Papers.arxiv_2610_26737.idealDivisorCount`. -/
theorem idealDivisorCount_def (I : Ideal (𝓞 F)) :
    idealDivisorCount I = {J : Ideal (𝓞 F) | J ∣ I}.ncard :=
  (rfl)

@[simp, grind =]
theorem idealDivisorCount_top : idealDivisorCount (⊤ : Ideal (𝓞 F)) = 1 := by
  rw [idealDivisorCount_def]
  have hset : {J : Ideal (𝓞 F) | J ∣ (⊤ : Ideal (𝓞 F))} = {⊤} := by
    ext J
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    conv_lhs => rw [← Ideal.one_eq_top, ← isUnit_iff_dvd_one, Ideal.isUnit_iff]
  rw [hset, Set.ncard_singleton]

/-- The unit ideal $(1) = \mathcal{O}_F$ has exactly one integral ideal divisor. -/
theorem idealDivisorCount_one : idealDivisorCount (1 : Ideal (𝓞 F)) = 1 := by
  simp

variable [NumberField F]

/-- Every nonzero ideal $\mathfrak{a} \subseteq \mathcal{O}_F$ has only finitely many integral ideal
divisors. -/
theorem finite_idealDivisors {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    {J : Ideal (𝓞 F) | J ∣ I}.Finite := by
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  refine (Ring.HasFiniteQuotients.finite_absNorm_le (Ideal.absNorm I)).subset fun J hJ ↦ ?_
  exact Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hJ)

private lemma idealDivisorCount_le_prod_count_add_one {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    let M := UniqueFactorizationMonoid.normalizedFactors I
    idealDivisorCount I ≤ ∏ q ∈ M.toFinset, (M.count q + 1) := by
  classical
  intro M
  have hI0 : I ≠ 0 := hI
  let f : {J : Ideal (𝓞 F) // J ∣ I} → ∀ q : M.toFinset, Fin (M.count q.1 + 1) :=
    fun ⟨J, hJ⟩ q ↦
      have hJ0 : J ≠ 0 := fun h0 ↦ hI0 (zero_dvd_iff.mp (h0 ▸ hJ))
      have hle : UniqueFactorizationMonoid.normalizedFactors J ≤ M :=
        (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJ0 hI0).mp hJ
      ⟨(UniqueFactorizationMonoid.normalizedFactors J).count q.1,
        Nat.lt_succ_of_le (Multiset.count_le_of_le q.1 hle)⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨J₁, hJ₁⟩ ⟨J₂, hJ₂⟩ hfeq
    have hJ₁0 : J₁ ≠ 0 := fun h0 ↦ hI0 (zero_dvd_iff.mp (h0 ▸ hJ₁))
    have hJ₂0 : J₂ ≠ 0 := fun h0 ↦ hI0 (zero_dvd_iff.mp (h0 ▸ hJ₂))
    have hle₁ : UniqueFactorizationMonoid.normalizedFactors J₁ ≤ M :=
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJ₁0 hI0).mp hJ₁
    have hle₂ : UniqueFactorizationMonoid.normalizedFactors J₂ ≤ M :=
      (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJ₂0 hI0).mp hJ₂
    have hnf : UniqueFactorizationMonoid.normalizedFactors J₁ =
        UniqueFactorizationMonoid.normalizedFactors J₂ := by
      ext q
      by_cases hq : q ∈ M.toFinset
      · exact congrArg Fin.val (congrFun hfeq ⟨q, hq⟩)
      · have hqM : q ∉ M := Multiset.mem_toFinset.not.mp hq
        have hc₁ : (UniqueFactorizationMonoid.normalizedFactors J₁).count q = 0 :=
          Multiset.count_eq_zero.mpr fun hm ↦ hqM (Multiset.mem_of_le hle₁ hm)
        have hc₂ : (UniqueFactorizationMonoid.normalizedFactors J₂).count q = 0 :=
          Multiset.count_eq_zero.mpr fun hm ↦ hqM (Multiset.mem_of_le hle₂ hm)
        rw [hc₁, hc₂]
    exact Subtype.ext ((Ideal.prod_normalizedFactors_eq_self hJ₁0).symm.trans
      (hnf ▸ Ideal.prod_normalizedFactors_eq_self hJ₂0))
  have hfin_sub : Finite {J : Ideal (𝓞 F) // J ∣ I} := (finite_idealDivisors hI).to_subtype
  let _ : Fintype {J : Ideal (𝓞 F) // J ∣ I} := Fintype.ofFinite _
  calc idealDivisorCount I
      = Nat.card {J : Ideal (𝓞 F) | J ∣ I} := by
        rw [idealDivisorCount_def, Nat.card_coe_set_eq]
    _ = Fintype.card {J : Ideal (𝓞 F) // J ∣ I} := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (∀ q : M.toFinset, Fin (M.count q.1 + 1)) :=
        Fintype.card_le_of_injective f hf_inj
    _ = ∏ q ∈ M.toFinset, (M.count q + 1) := by
        rw [Fintype.card_pi]
        simp_rw [Fintype.card_fin]
        exact Finset.prod_coe_sort M.toFinset (fun q ↦ M.count q + 1)

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (η : ℝ) :
    (∏ x ∈ s, f x) ^ η = ∏ x ∈ s, f x ^ η := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))]

private lemma add_one_le_const_mul_pow_rpow {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : 2 ≤ N) (a : ℕ) :
    let K := max 1 (1 / (η * Real.log 2))
    ((a + 1 : ℕ) : ℝ) ≤ K * ((N ^ a : ℕ) : ℝ) ^ η := by
  intro K
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ : 0 < η * Real.log 2 := mul_pos hη hlog2
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKδ : 1 ≤ K * (η * Real.log 2) := by
    calc (1 : ℝ) = (1 / (η * Real.log 2)) * (η * Real.log 2) := (one_div_mul_cancel hδ.ne').symm
      _ ≤ K * (η * Real.log 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  have hstep1 : ((a + 1 : ℕ) : ℝ) ≤ K * ((a : ℝ) * (η * Real.log 2) + 1) := by
    push_cast
    nlinarith
  have hstep2 : (a : ℝ) * (η * Real.log 2) + 1 ≤ (2 : ℝ) ^ ((a : ℝ) * η) := by
    calc (a : ℝ) * (η * Real.log 2) + 1
        ≤ Real.exp ((a : ℝ) * (η * Real.log 2)) := Real.add_one_le_exp _
      _ = Real.exp (Real.log 2 * ((a : ℝ) * η)) := by ring_nf
      _ = (2 : ℝ) ^ ((a : ℝ) * η) := (Real.rpow_def_of_pos two_pos _).symm
  have hstep3 : (2 : ℝ) ^ ((a : ℝ) * η) ≤ ((N ^ a : ℕ) : ℝ) ^ η := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (2 : ℝ) ^ ((a : ℝ) * η)
        ≤ (N : ℝ) ^ ((a : ℝ) * η) := Real.rpow_le_rpow two_pos.le h2N (by positivity)
      _ = ((N : ℝ) ^ a) ^ η := by
          rw [← Real.rpow_natCast (N : ℝ) a, ← Real.rpow_mul (Nat.cast_nonneg N), mul_comm]
      _ = ((N ^ a : ℕ) : ℝ) ^ η := by rw [Nat.cast_pow]
  calc ((a + 1 : ℕ) : ℝ)
      ≤ K * ((a : ℝ) * (η * Real.log 2) + 1) := hstep1
    _ ≤ K * ((N ^ a : ℕ) : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (by positivity)

/-- **Ideal-divisor bound**: for every $\eta > 0$, there exists $C > 0$ depending only on $F$ and
$\eta$ such that every nonzero ideal $\mathfrak{a} \subseteq \mathcal{O}_F$ satisfies
$\tau_F(\mathfrak{a}) \le C (N\mathfrak{a})^\eta$. -/
theorem exists_idealDivisorCount_le_absNorm_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ (I : Ideal (𝓞 F)), I ≠ ⊥ →
      (idealDivisorCount I : ℝ) ≤ C * (Ideal.absNorm I : ℝ) ^ η := by
  classical
  let K : ℝ := max 1 (1 / (η * Real.log 2))
  have hK1 : 1 ≤ K := le_max_left _ _
  let B : ℕ := ⌊(2 : ℝ) ^ (1 / η)⌋₊
  have hS_fin : {Q : Ideal (𝓞 F) | Ideal.absNorm Q ≤ B}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_le B
  let S_fin : Finset (Ideal (𝓞 F)) := hS_fin.toFinset
  refine ⟨K ^ S_fin.card, by positivity, fun I hI ↦ ?_⟩
  let M := UniqueFactorizationMonoid.normalizedFactors I
  let s := M.toFinset
  have hdiv_le : (idealDivisorCount I : ℝ) ≤ ∏ q ∈ s, ((M.count q + 1 : ℕ) : ℝ) := by
    exact_mod_cast idealDivisorCount_le_prod_count_add_one hI
  let factor : Ideal (𝓞 F) → ℝ := fun q ↦ if q ∈ S_fin then K else 1
  have hterm : ∀ q ∈ s,
      ((M.count q + 1 : ℕ) : ℝ) ≤ factor q * ((Ideal.absNorm q ^ M.count q : ℕ) : ℝ) ^ η := by
    intro q hqs
    have hqM : q ∈ M := Multiset.mem_toFinset.mp hqs
    obtain ⟨hq_prime, hIq⟩ := (Ideal.mem_normalizedFactors_iff hI).mp hqM
    have hq_bot : q ≠ ⊥ := fun h0 ↦ hI (le_bot_iff.mp (h0 ▸ hIq))
    have hq_top : q ≠ ⊤ := hq_prime.ne_top
    have hnorm0 : Ideal.absNorm q ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hq_bot
    have hnorm1 : Ideal.absNorm q ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr hq_top
    have hnorm2 : 2 ≤ Ideal.absNorm q := by omega
    by_cases hqS : q ∈ S_fin
    · simp only [factor, ite_eq_left hqS]
      exact add_one_le_const_mul_pow_rpow hη hnorm2 (M.count q)
    · simp only [factor, ite_eq_right hqS, one_mul]
      have hgtB : ¬ Ideal.absNorm q ≤ B := fun hle ↦ hqS (hS_fin.mem_toFinset.mpr hle)
      have h2_le_rpow : (2 : ℝ) ≤ (Ideal.absNorm q : ℝ) ^ η := by
        by_contra! hlt
        apply hgtB
        refine Nat.le_floor ?_
        have h1 : ((Ideal.absNorm q : ℝ) ^ η) ^ (1 / η) ≤ (2 : ℝ) ^ (1 / η) :=
          Real.rpow_le_rpow (by positivity) hlt.le (by positivity)
        rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hη.ne', Real.rpow_one] at h1
      have ha_pow : M.count q + 1 ≤ 2 ^ M.count q := Nat.lt_two_pow_self
      calc ((M.count q + 1 : ℕ) : ℝ)
          ≤ ((2 ^ M.count q : ℕ) : ℝ) := by exact_mod_cast ha_pow
        _ = (2 : ℝ) ^ M.count q := by push_cast; rfl
        _ ≤ ((Ideal.absNorm q : ℝ) ^ η) ^ M.count q :=
            pow_le_pow_left₀ two_pos.le h2_le_rpow _
        _ = ((Ideal.absNorm q ^ M.count q : ℕ) : ℝ) ^ η := by
            rw [← Real.rpow_natCast ((Ideal.absNorm q : ℝ) ^ η),
              ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm η,
              Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast, Nat.cast_pow]
  have hprod_factor : ∏ q ∈ s, factor q ≤ K ^ S_fin.card := by
    calc ∏ q ∈ s, factor q
        = ∏ q ∈ s with q ∈ S_fin, K := by
          simp only [factor, Finset.prod_ite, Finset.prod_const_one, mul_one]
      _ = K ^ (s.filter (· ∈ S_fin)).card := Finset.prod_const K
      _ ≤ K ^ S_fin.card :=
          pow_le_pow_right₀ hK1 (Finset.card_le_card fun q hq ↦ (Finset.mem_filter.mp hq).2)
  have hnorm_eq : ∏ q ∈ s, Ideal.absNorm q ^ M.count q = Ideal.absNorm I := by
    conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self hI]
    rw [map_multiset_prod Ideal.absNorm M, ← Finset.prod_multiset_map_count]
  calc (idealDivisorCount I : ℝ)
      ≤ ∏ q ∈ s, ((M.count q + 1 : ℕ) : ℝ) := hdiv_le
    _ ≤ ∏ q ∈ s, (factor q * ((Ideal.absNorm q ^ M.count q : ℕ) : ℝ) ^ η) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hterm
    _ = (∏ q ∈ s, factor q) * ∏ q ∈ s, ((Ideal.absNorm q ^ M.count q : ℕ) : ℝ) ^ η :=
        Finset.prod_mul_distrib
    _ = (∏ q ∈ s, factor q) * (∏ q ∈ s, ((Ideal.absNorm q ^ M.count q : ℕ) : ℝ)) ^ η := by
        rw [finset_prod_rpow s _ (fun _ _ ↦ Nat.cast_nonneg _) η]
    _ = (∏ q ∈ s, factor q) * (Ideal.absNorm I : ℝ) ^ η := by
        rw [← Nat.cast_prod, hnorm_eq]
    _ ≤ K ^ S_fin.card * (Ideal.absNorm I : ℝ) ^ η :=
        mul_le_mul_of_nonneg_right hprod_factor (by positivity)

end IdealDivisors

/-! ### Bounded integral factorizations -/

section MulFactorizationCount

variable {F : Type*} [Field F]

/-- The number $r_Q(z) := |\{(q_1, q_2) \in Q \times Q \mid q_1 q_2 = z\}|$ of ordered
factorizations of $z \in F$ as a product of two elements of $Q \subseteq F$. -/
noncomputable def mulFactorizationCount (Q : Set F) (z : F) : ℕ :=
  {p : F × F | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 * p.2 = z}.ncard

/-- Defining formula for `Papers.arxiv_2610_26737.mulFactorizationCount`. -/
theorem mulFactorizationCount_def (Q : Set F) (z : F) :
    mulFactorizationCount Q z = {p : F × F | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 * p.2 = z}.ncard :=
  (rfl)

@[simp, grind =]
theorem mulFactorizationCount_empty (z : F) : mulFactorizationCount (∅ : Set F) z = 0 := by
  simp [mulFactorizationCount_def]

/-- If $z \notin Q \cdot Q$, then $r_Q(z) = 0$. -/
theorem mulFactorizationCount_eq_zero_of_notMem_mul {Q : Set F} {z : F} (hz : z ∉ Q * Q) :
    mulFactorizationCount Q z = 0 := by
  have hemp : {p : F × F | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 * p.2 = z} = ∅ := by
    ext ⟨q₁, q₂⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hq₁, hq₂, rfl⟩
    exact hz (Set.mul_mem_mul hq₁ hq₂)
  rw [mulFactorizationCount_def, hemp, Set.ncard_empty]

/-- Partitioning $Q \times Q$ by product values gives $\sum_{z \in Q \cdot Q} r_Q(z) = |Q|^2$ for
any finite set $Q \subseteq F$. -/
theorem sum_mulFactorizationCount_eq_sq {Q : Set F} (hQ : Q.Finite) :
    ∑ z ∈ (hQ.mul hQ).toFinset, mulFactorizationCount Q z = Q.ncard ^ 2 := by
  classical
  let A : Finset F := hQ.toFinset
  let T : Finset F := (hQ.mul hQ).toFinset
  have hmaps : ∀ p ∈ A ×ˢ A, p.1 * p.2 ∈ T := by
    intro p hp
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
    exact (hQ.mul hQ).mem_toFinset.mpr (Set.mul_mem_mul hp.1 hp.2)
  have hfib : ∀ z ∈ T,
      mulFactorizationCount Q z = ((A ×ˢ A).filter (fun p ↦ p.1 * p.2 = z)).card := by
    intro z _
    rw [mulFactorizationCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext ⟨q₁, q₂⟩
    simp [A, Set.Finite.mem_toFinset, and_assoc]
  rw [Finset.sum_congr rfl hfib, ← Finset.card_eq_sum_card_fiberwise hmaps, Finset.card_product,
    ← sq, Set.ncard_eq_toFinset_card Q hQ]

variable [NumberField F]

private lemma absNorm_span_le_pow_of_norm_le {z : F} (hz_int : IsIntegral ℤ z) {R : ℝ}
    (hemb : ∀ σ : F →+* ℂ, ‖σ z‖ ≤ R) :
    (Ideal.absNorm (Ideal.span ({(⟨z, hz_int⟩ : 𝓞 F)} : Set (𝓞 F))) : ℝ) ≤
      R ^ Module.finrank ℚ F := by
  set α : 𝓞 F := ⟨z, hz_int⟩
  have hprod_le : (∏ w : InfinitePlace F, w z ^ w.mult) ≤ R ^ Module.finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (apply_nonneg w z) _) fun w _ ↦ ?_
    refine pow_le_pow_left₀ (apply_nonneg w z) ?_ _
    rw [← InfinitePlace.norm_embedding_eq]
    exact hemb w.embedding
  have hnorm_eq : (Ideal.absNorm (Ideal.span ({α} : Set (𝓞 F))) : ℝ) =
      ∏ w : InfinitePlace F, w z ^ w.mult := by
    rw [Ideal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
    have hq : ((Algebra.norm ℤ α).natAbs : ℚ) = |Algebra.norm ℚ (α : F)| := by
      rw [Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int]
    exact_mod_cast hq
  exact hnorm_eq.le.trans hprod_le

private lemma mulHeight₁_le_pow_of_absLogHeight₁_le_two_log {x : F} {T : ℝ} (hT : 1 ≤ T)
    (hx : absLogHeight₁ x ≤ 2 * Real.log T) :
    Height.mulHeight₁ x ≤ T ^ (2 * Module.finrank ℚ F) := by
  have hd_pos : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  rw [absLogHeight₁_eq_div, div_le_iff₀ hd_pos, Height.logHeight₁_eq_log_mulHeight₁] at hx
  have hlog : Real.log (Height.mulHeight₁ x) ≤ Real.log (T ^ (2 * Module.finrank ℚ F)) := by
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  exact (Real.log_le_log_iff (Height.mulHeight₁_pos x) (pow_pos hT_pos _)).mp hlog

private lemma exists_max_log_pow_le_rpow (d r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ K > 0, ∀ {T : ℝ}, 2 ≤ T →
      (max 1 (Real.log (T ^ (2 * d)))) ^ r ≤ K * T ^ (η / 2) := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine ⟨1, one_pos, fun {T} hT ↦ ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_rpow (by linarith) (by positivity)
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    let α : ℝ := η / (2 * (r : ℝ))
    have hα : 0 < α := div_pos hη (by positivity)
    let K₀ : ℝ := max 1 ((2 * (d : ℝ)) / α)
    have hK₀ : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨K₀ ^ r, pow_pos hK₀ r, fun {T} hT ↦ ?_⟩
    have hT_pos : 0 < T := by linarith
    have hT1 : 1 ≤ T := by linarith
    have h1_le : 1 ≤ K₀ * T ^ α :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hT1 hα.le)
    have hlog_le : Real.log T ≤ (1 / α) * T ^ α := by
      have hexp : α * Real.log T ≤ T ^ α := by
        calc α * Real.log T
            ≤ α * Real.log T + 1 := le_add_of_nonneg_right zero_le_one
          _ ≤ Real.exp (α * Real.log T) := Real.add_one_le_exp _
          _ = Real.exp (Real.log T * α) := by ring_nf
          _ = T ^ α := (Real.rpow_def_of_pos hT_pos α).symm
      rw [one_div_mul_eq_div, le_div_iff₀' hα]
      exact hexp
    have h2d_le : Real.log (T ^ (2 * d)) ≤ K₀ * T ^ α := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      calc 2 * (d : ℝ) * Real.log T
          ≤ 2 * (d : ℝ) * ((1 / α) * T ^ α) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = ((2 * (d : ℝ)) / α) * T ^ α := by ring
        _ ≤ K₀ * T ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc (max 1 (Real.log (T ^ (2 * d)))) ^ r
        ≤ (K₀ * T ^ α) ^ r :=
          pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le h1_le h2d_le) r
      _ = K₀ ^ r * (T ^ α) ^ r := mul_pow _ _ _
      _ = K₀ ^ r * T ^ (η / 2) := by
          rw [← Real.rpow_natCast (T ^ α) r, ← Real.rpow_mul hT_pos.le]
          congr 2
          dsimp [α]
          field_simp

/-- **Bounded integral factorizations**: for every $\eta > 0$, there exists $C > 0$ depending only
on $F$ and $\eta$ such that for every $T \ge 2$, every finite set
$Q \subseteq \mathcal{O}_F \setminus \{0\}$ whose elements have all complex conjugates bounded in
modulus by $T$, and every nonzero $z \in F^\times$, $r_Q(z) \le C T^\eta$. -/
theorem exists_mulFactorizationCount_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∀ {T : ℝ}, 2 ≤ T → ∀ {Q : Set F}, Q.Finite →
      (∀ q ∈ Q, q ≠ 0 ∧ IsIntegral ℤ q ∧ ∀ σ : F →+* ℂ, ‖σ q‖ ≤ T) →
      ∀ {z : F}, z ≠ 0 →
      (mulFactorizationCount Q z : ℝ) ≤ C * T ^ η := by
  classical
  let d : ℕ := Module.finrank ℚ F
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  obtain ⟨C₁, hC₁, hdiv⟩ :=
    exists_idealDivisorCount_le_absNorm_rpow (F := F) (show 0 < η / (4 * (d : ℝ)) by positivity)
  obtain ⟨C₂, hC₂, hunit⟩ := NumberField.Units.exists_ncard_mulHeight₁_le_bound F
  obtain ⟨K₃, hK₃, hlog_pow⟩ := exists_max_log_pow_le_rpow d (NumberField.Units.rank F) hη
  refine ⟨C₁ * (C₂ * K₃), by positivity, fun {T} hT {Q} hQ hQ_prop {z} hz ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set S_pairs : Set (F × F) := {p : F × F | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 * p.2 = z}
  rcases S_pairs.eq_empty_or_nonempty with hemp | ⟨⟨q₁₀, q₂₀⟩, hq₁₀, hq₂₀, hprod₀⟩
  · rw [mulFactorizationCount_def, show {p : F × F | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 * p.2 = z} = S_pairs
      from rfl, hemp, Set.ncard_empty, Nat.cast_zero]
    positivity
  · have hz_int : IsIntegral ℤ z :=
      hprod₀ ▸ (hQ_prop q₁₀ hq₁₀).2.1.mul (hQ_prop q₂₀ hq₂₀).2.1
    let z_int : 𝓞 F := ⟨z, hz_int⟩
    have hz_int_ne : z_int ≠ 0 := fun h0 ↦ hz (congrArg Subtype.val h0)
    set I_z : Ideal (𝓞 F) := Ideal.span {z_int}
    have hIz_ne : I_z ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hz_int_ne
    have hz_emb : ∀ σ : F →+* ℂ, ‖σ z‖ ≤ T ^ 2 := by
      intro σ
      rw [← hprod₀, map_mul, norm_mul, sq]
      exact mul_le_mul ((hQ_prop q₁₀ hq₁₀).2.2 σ) ((hQ_prop q₂₀ hq₂₀).2.2 σ)
        (norm_nonneg _) hT_pos.le
    have hIz_norm : (Ideal.absNorm I_z : ℝ) ≤ (T ^ 2) ^ d :=
      absNorm_span_le_pow_of_norm_le hz_int hz_emb
    let Q_div : Set F := Prod.fst '' S_pairs
    have hS_fin : S_pairs.Finite := (hQ.prod hQ).subset fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    have hQdiv_fin : Q_div.Finite := hS_fin.image Prod.fst
    have hinj_fst : Set.InjOn Prod.fst S_pairs := by
      rintro ⟨a₁, b₁⟩ ⟨ha₁, _, hab₁⟩ ⟨a₂, b₂⟩ ⟨_, _, hab₂⟩ (rfl : a₁ = a₂)
      ext
      · rfl
      · exact mul_left_cancel₀ (hQ_prop a₁ ha₁).1 (hab₁.trans hab₂.symm)
    have hncard_eq : mulFactorizationCount Q z = Q_div.ncard := by
      rw [mulFactorizationCount_def,
        show {p : F × F | p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 * p.2 = z} = S_pairs from rfl,
        ← hinj_fst.ncard_image]
    let toInt : ∀ q : F, q ∈ Q → 𝓞 F := fun q hq ↦ ⟨q, (hQ_prop q hq).2.1⟩
    let spanQ : F → Ideal (𝓞 F) := fun q ↦
      if hq : q ∈ Q then Ideal.span {toInt q hq} else ⊥
    have hspan_dvd : ∀ q ∈ Q_div, spanQ q ∣ I_z := by
      rintro q ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂, hmul⟩, rfl⟩
      simp only [spanQ, dite_eq_left hq₁]
      refine ⟨Ideal.span {toInt q₂ hq₂}, ?_⟩
      rw [Ideal.span_singleton_mul_span_singleton]
      have heq_int : z_int = toInt q₁ hq₁ * toInt q₂ hq₂ := Subtype.ext hmul.symm
      rw [← heq_int]
    let U_T : Set (𝓞 F)ˣ := {u : (𝓞 F)ˣ | Height.mulHeight₁ ((u : 𝓞 F) : F) ≤ T ^ (2 * d)}
    have hUT_fin : U_T.Finite := NumberField.Units.finite_mulHeight₁_le (T ^ (2 * d))
    have hdiv_fin : {J : Ideal (𝓞 F) | J ∣ I_z}.Finite := finite_idealDivisors hIz_ne
    have hmaps : ∀ q ∈ hQdiv_fin.toFinset, spanQ q ∈ hdiv_fin.toFinset :=
      fun q hq ↦ hdiv_fin.mem_toFinset.mpr (hspan_dvd q (hQdiv_fin.mem_toFinset.mp hq))
    have hfib_le : ∀ J ∈ hdiv_fin.toFinset,
        (hQdiv_fin.toFinset.filter (fun q ↦ spanQ q = J)).card ≤ U_T.ncard := by
      intro J _
      set fib := hQdiv_fin.toFinset.filter (fun q ↦ spanQ q = J)
      rcases fib.eq_empty_or_nonempty with hfib_emp | ⟨q₀, hq₀_mem⟩
      · rw [hfib_emp, Finset.card_empty]
        exact Nat.zero_le _
      · obtain ⟨hq₀_div, hJ_eq⟩ := Finset.mem_filter.mp hq₀_mem
        have hq₀Q : q₀ ∈ Q := by
          rcases hQdiv_fin.mem_toFinset.mp hq₀_div with ⟨⟨_, _⟩, ⟨hq, _, _⟩, rfl⟩
          exact hq
        have hsub : (fib : Set F) ⊆ (fun u : (𝓞 F)ˣ ↦ (((u : 𝓞 F) : F) * q₀)) '' U_T := by
          intro q₁ hq₁_coe
          obtain ⟨hq₁_div, hspan_eq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq₁_coe)
          have hq₁Q : q₁ ∈ Q := by
            rcases hQdiv_fin.mem_toFinset.mp hq₁_div with ⟨⟨_, _⟩, ⟨hq, _, _⟩, rfl⟩
            exact hq
          have hspan_α : Ideal.span {toInt q₀ hq₀Q} = Ideal.span {toInt q₁ hq₁Q} := by
            simpa only [spanQ, dite_eq_left hq₀Q, dite_eq_left hq₁Q] using hJ_eq.trans hspan_eq.symm
          obtain ⟨u, hu_eq⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_α
          have hu_val : ((u : 𝓞 F) : F) * q₀ = q₁ := by
            have hval := congrArg (algebraMap (𝓞 F) F) hu_eq
            rw [map_mul, mul_comm] at hval
            exact hval
          have hu_div : ((u : 𝓞 F) : F) = q₁ / q₀ := by
            rw [← hu_val, mul_div_cancel_right₀ _ (hQ_prop q₀ hq₀Q).1]
          have hhq₁ : absLogHeight₁ q₁ ≤ Real.log T :=
            absLogHeight₁_le_log_of_isIntegral_of_norm_le (hQ_prop q₁ hq₁Q).2.1 hT1
              (hQ_prop q₁ hq₁Q).2.2
          have hhq₀ : absLogHeight₁ q₀ ≤ Real.log T :=
            absLogHeight₁_le_log_of_isIntegral_of_norm_le (hQ_prop q₀ hq₀Q).2.1 hT1
              (hQ_prop q₀ hq₀Q).2.2
          have hhu : absLogHeight₁ ((u : 𝓞 F) : F) ≤ 2 * Real.log T := by
            rw [hu_div]
            linarith [absLogHeight₁_div_le q₁ q₀]
          exact ⟨u, mulHeight₁_le_pow_of_absLogHeight₁_le_two_log hT1 hhu, hu_val⟩
        calc fib.card
            = (fib : Set F).ncard := (Set.ncard_coe_finset fib).symm
          _ ≤ ((fun u : (𝓞 F)ˣ ↦ (((u : 𝓞 F) : F) * q₀)) '' U_T).ncard :=
              Set.ncard_le_ncard hsub (hUT_fin.image _)
          _ ≤ U_T.ncard := Set.ncard_image_le hUT_fin
    have hcount_nat : mulFactorizationCount Q z ≤ idealDivisorCount I_z * U_T.ncard := by
      rw [hncard_eq, Set.ncard_eq_toFinset_card Q_div hQdiv_fin,
        Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ J ∈ hdiv_fin.toFinset, (hQdiv_fin.toFinset.filter (fun q ↦ spanQ q = J)).card
          ≤ ∑ _J ∈ hdiv_fin.toFinset, U_T.ncard := Finset.sum_le_sum hfib_le
        _ = hdiv_fin.toFinset.card * U_T.ncard := by rw [Finset.sum_const, smul_eq_mul]
        _ = idealDivisorCount I_z * U_T.ncard := by
            rw [idealDivisorCount_def, Set.ncard_eq_toFinset_card _ hdiv_fin]
    have hdiv_bound : (idealDivisorCount I_z : ℝ) ≤ C₁ * T ^ (η / 2) := by
      calc (idealDivisorCount I_z : ℝ)
          ≤ C₁ * (Ideal.absNorm I_z : ℝ) ^ (η / (4 * (d : ℝ))) := hdiv I_z hIz_ne
        _ ≤ C₁ * ((T ^ 2) ^ d) ^ (η / (4 * (d : ℝ))) := by
            gcongr
        _ = C₁ * T ^ (η / 2) := by
            congr 1
            rw [← pow_mul, ← Real.rpow_natCast T (2 * d), ← Real.rpow_mul hT_pos.le]
            congr 1
            push_cast
            field_simp
            ring
    have hB1 : 1 ≤ T ^ (2 * d) := one_le_pow₀ hT1
    have hunit_bound : (U_T.ncard : ℝ) ≤ C₂ * K₃ * T ^ (η / 2) := by
      calc (U_T.ncard : ℝ)
          ≤ C₂ * (max 1 (Real.log (T ^ (2 * d)))) ^ NumberField.Units.rank F :=
            hunit (T ^ (2 * d)) hB1
        _ ≤ C₂ * (K₃ * T ^ (η / 2)) := mul_le_mul_of_nonneg_left (hlog_pow hT) hC₂.le
        _ = C₂ * K₃ * T ^ (η / 2) := by ring
    calc (mulFactorizationCount Q z : ℝ)
        ≤ (idealDivisorCount I_z : ℝ) * (U_T.ncard : ℝ) := by exact_mod_cast hcount_nat
      _ ≤ (C₁ * T ^ (η / 2)) * (C₂ * K₃ * T ^ (η / 2)) :=
          mul_le_mul hdiv_bound hunit_bound (Nat.cast_nonneg _) (by positivity)
      _ = C₁ * (C₂ * K₃) * (T ^ (η / 2) * T ^ (η / 2)) := by ring
      _ = C₁ * (C₂ * K₃) * T ^ η := by
          rw [← Real.rpow_add hT_pos]
          ring_nf

end MulFactorizationCount

/-! ### Product growth of admissible coefficients -/

section CoefficientProducts

variable {F : Type*} [Field F] [NumberField F]

/-- **Product growth of an admissible coefficient set**: for fixed $C_P \ge 1$, $\kappa > 0$, and
$\varepsilon > 0$, there exists $c > 0$ depending only on $F$, $C_P$, $\kappa$, and $\varepsilon$
such that every $(C_P, \kappa)$-admissible subset $P \subseteq F$ satisfies
$c |P \setminus \{0\}|^{2 - \varepsilon} \le |(P \setminus \{0\})(P \setminus \{0\})|$. -/
theorem exists_ncard_mul_self_ge_of_isAdmissibleCoeffSet
    {C_P κ ε : ℝ} (hCP : 1 ≤ C_P) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ c > 0, ∀ {P : Set F}, IsAdmissibleCoeffSet C_P κ P →
      c * ((P \ {0}).ncard : ℝ) ^ (2 - ε) ≤ (((P \ {0}) * (P \ {0})).ncard : ℝ) := by
  obtain ⟨C₀, hC₀, hfac⟩ :=
    exists_mulFactorizationCount_le_rpow (F := F) (show 0 < ε / κ from div_pos hε hκ)
  let K : ℝ := C₀ * (2 * C_P * (2 : ℝ) ^ κ) ^ (ε / κ)
  have hK : 0 < K := by positivity
  refine ⟨1 / K, by positivity, fun {P} hP ↦ ?_⟩
  rcases isAdmissibleCoeffSet_iff.mp hP with ⟨hP_fin, hM1, w, hw⟩
  set Pstar : Set F := P \ {0}
  set M : ℕ := Pstar.ncard
  set Mhat : ℝ := (max 2 M : ℝ)
  have hM1_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM_pos : 0 < (M : ℝ) := by linarith
  have hMhat_le : Mhat ≤ 2 * (M : ℝ) := max_le (by linarith) (by linarith)
  have hMhat1 : 1 ≤ Mhat := by linarith [le_max_left (2 : ℝ) (M : ℝ)]
  let T : ℝ := max 2 (C_P * Mhat ^ κ)
  have hT2 : 2 ≤ T := le_max_left _ _
  have hCPM_ge1 : 1 ≤ C_P * Mhat ^ κ :=
    one_le_mul_of_one_le_of_one_le hCP (Real.one_le_rpow hMhat1 hκ.le)
  have hT_le : T ≤ (2 * C_P * (2 : ℝ) ^ κ) * (M : ℝ) ^ κ := by
    have h1 : T ≤ 2 * (C_P * Mhat ^ κ) := max_le (by linarith) (by linarith)
    calc T
        ≤ 2 * C_P * Mhat ^ κ := by linarith
      _ ≤ 2 * C_P * (2 * (M : ℝ)) ^ κ := by
          gcongr
      _ = (2 * C_P * (2 : ℝ) ^ κ) * (M : ℝ) ^ κ := by
          rw [Real.mul_rpow two_pos.le hM_pos.le]
          ring
  let Q : Set F := (fun p : F ↦ (w : F) * p) '' Pstar
  have hQ_fin : Q.Finite := hP_fin.sdiff.image _
  have hQ_ncard : Q.ncard = M :=
    Set.ncard_image_of_injective Pstar (mul_right_injective₀ w.ne_zero)
  have hQ_prop : ∀ q ∈ Q, q ≠ 0 ∧ IsIntegral ℤ q ∧ ∀ σ : F →+* ℂ, ‖σ q‖ ≤ T := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hint, hemb⟩ := hw p hp
    exact ⟨mul_ne_zero w.ne_zero hp.2, hint, fun σ ↦ (hemb σ).trans (le_max_right _ _)⟩
  have hQQ_ncard : (Q * Q).ncard = (Pstar * Pstar).ncard := by
    have himg : Q * Q = (fun x : F ↦ ((w : F) * (w : F)) * x) '' (Pstar * Pstar) := by
      ext z
      constructor
      · rintro ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨p₂, hp₂, rfl⟩, rfl⟩
        exact ⟨p₁ * p₂, Set.mul_mem_mul hp₁ hp₂, by ring⟩
      · rintro ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, rfl⟩
        exact ⟨(w : F) * p₁, ⟨p₁, hp₁, rfl⟩, (w : F) * p₂, ⟨p₂, hp₂, rfl⟩, by ring⟩
    rw [himg]
    exact Set.ncard_image_of_injective _ (mul_right_injective₀ (mul_ne_zero w.ne_zero w.ne_zero))
  have hr_bound : ∀ z ∈ (hQ_fin.mul hQ_fin).toFinset,
      (mulFactorizationCount Q z : ℝ) ≤ K * (M : ℝ) ^ ε := by
    intro z hz_mem
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := (hQ_fin.mul hQ_fin).mem_toFinset.mp hz_mem
    have hz0 : q₁ * q₂ ≠ 0 := mul_ne_zero (hQ_prop q₁ hq₁).1 (hQ_prop q₂ hq₂).1
    calc (mulFactorizationCount Q (q₁ * q₂) : ℝ)
        ≤ C₀ * T ^ (ε / κ) := hfac hT2 hQ_fin hQ_prop hz0
      _ ≤ C₀ * ((2 * C_P * (2 : ℝ) ^ κ) * (M : ℝ) ^ κ) ^ (ε / κ) := by
          gcongr
      _ = K * (M : ℝ) ^ ε := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM_pos.le,
            mul_div_cancel₀ ε hκ.ne']
          ring
  have hsum_sq : (M : ℝ) ^ 2 ≤ ((Pstar * Pstar).ncard : ℝ) * (K * (M : ℝ) ^ ε) := by
    have hnat := sum_mulFactorizationCount_eq_sq hQ_fin
    rw [hQ_ncard] at hnat
    have hreal : ((M : ℝ)) ^ 2 =
        ∑ z ∈ (hQ_fin.mul hQ_fin).toFinset, (mulFactorizationCount Q z : ℝ) := by
      exact_mod_cast hnat.symm
    rw [hreal]
    calc ∑ z ∈ (hQ_fin.mul hQ_fin).toFinset, (mulFactorizationCount Q z : ℝ)
        ≤ ∑ _z ∈ (hQ_fin.mul hQ_fin).toFinset, K * (M : ℝ) ^ ε := Finset.sum_le_sum hr_bound
      _ = ((hQ_fin.mul hQ_fin).toFinset.card : ℝ) * (K * (M : ℝ) ^ ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Pstar * Pstar).ncard : ℝ) * (K * (M : ℝ) ^ ε) := by
          rw [← Set.ncard_eq_toFinset_card (Q * Q) (hQ_fin.mul hQ_fin), hQQ_ncard]
  have hM_rpow : (M : ℝ) ^ 2 = (M : ℝ) ^ (2 - ε) * (M : ℝ) ^ ε := by
    rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_two]
  have hMe_pos : 0 < K * (M : ℝ) ^ ε := by positivity
  refine le_of_mul_le_mul_right ?_ hMe_pos
  calc (1 / K) * (M : ℝ) ^ (2 - ε) * (K * (M : ℝ) ^ ε)
      = ((1 / K) * K) * ((M : ℝ) ^ (2 - ε) * (M : ℝ) ^ ε) := by ring
    _ = 1 * (M : ℝ) ^ 2 := by rw [one_div_mul_cancel hK.ne', hM_rpow]
    _ = (M : ℝ) ^ 2 := one_mul _
    _ ≤ ((Pstar * Pstar).ncard : ℝ) * (K * (M : ℝ) ^ ε) := hsum_sq

/-- **Product growth of an admissible coefficient family**: for every admissible coefficient family
$(P_n)$ in $F$ and every $\varepsilon > 0$, there exists $c > 0$ such that
$c |P_n \setminus \{0\}|^{2 - \varepsilon} \le |(P_n \setminus \{0\})(P_n \setminus \{0\})|$ for
every $n$. -/
theorem exists_ncard_mul_self_ge_of_isAdmissibleCoeffFamily
    {P : ℕ → Set F} (hP : IsAdmissibleCoeffFamily P) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ n,
      c * ((P n \ {0}).ncard : ℝ) ^ (2 - ε) ≤ (((P n \ {0}) * (P n \ {0})).ncard : ℝ) := by
  rcases isAdmissibleCoeffFamily_iff.mp hP with ⟨C_P, hCP, κ, hκ, hall⟩
  obtain ⟨c, hc, hbound⟩ := exists_ncard_mul_self_ge_of_isAdmissibleCoeffSet (F := F) hCP hκ hε
  exact ⟨c, hc, fun n ↦ hbound (hall n)⟩

/-- Asymptotic $M_n^{2 - o(1)}$ product growth: for every admissible coefficient family $(P_n)$ in
$F$ with $|P_n \setminus \{0\}| \to \infty$ and every $\varepsilon > 0$,
$|P_n \setminus \{0\}|^{2 - \varepsilon} \le |(P_n \setminus \{0\})(P_n \setminus \{0\})|$ holds
for all sufficiently large $n$. -/
theorem eventually_ncard_mul_self_ge_rpow_of_isAdmissibleCoeffFamily
    {P : ℕ → Set F} (hP : IsAdmissibleCoeffFamily P)
    (hM : Filter.Tendsto (fun n ↦ (P n \ {0}).ncard) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ((P n \ {0}).ncard : ℝ) ^ (2 - ε) ≤ (((P n \ {0}) * (P n \ {0})).ncard : ℝ) := by
  obtain ⟨c, hc, hbound⟩ :=
    exists_ncard_mul_self_ge_of_isAdmissibleCoeffFamily hP (half_pos hε)
  let N₀ : ℕ := max 1 ⌈(1 / c) ^ (2 / ε)⌉₊
  filter_upwards [hM.eventually_ge_atTop N₀] with n hn
  set M : ℕ := (P n \ {0}).ncard
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hn
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hM1)
  have hM_ge : (1 / c) ^ (2 / ε) ≤ (M : ℝ) := by
    calc (1 / c) ^ (2 / ε)
        ≤ (⌈(1 / c) ^ (2 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N₀ : ℝ) := by exact_mod_cast le_max_right 1 _
      _ ≤ (M : ℝ) := by exact_mod_cast hn
  have h1_le_cM : 1 ≤ c * (M : ℝ) ^ (ε / 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) hM_ge (half_pos hε).le
    rw [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ hε.ne', div_self two_ne_zero,
      Real.rpow_one] at hpow
    calc (1 : ℝ) = c * (1 / c) := (mul_one_div_cancel hc.ne').symm
      _ ≤ c * (M : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left hpow hc.le
  calc ((M : ℝ)) ^ (2 - ε)
      ≤ (c * (M : ℝ) ^ (ε / 2)) * (M : ℝ) ^ (2 - ε) :=
        le_mul_of_one_le_left (by positivity) h1_le_cM
    _ = c * ((M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (2 - ε)) := by ring
    _ = c * (M : ℝ) ^ (2 - ε / 2) := by
        rw [← Real.rpow_add hM_pos]
        ring_nf
    _ ≤ (((P n \ {0}) * (P n \ {0})).ncard : ℝ) := hbound n

end CoefficientProducts

/-! ### Product saving and scale forcing -/

section ScaleForcing

variable {F : Type*} [Field F]

private lemma ncard_mul_le {S T : Set F} (hS : S.Finite) (hT : T.Finite) :
    (S * T).ncard ≤ S.ncard * T.ncard := by
  have heq : S * T = (fun p : F × F ↦ p.1 * p.2) '' (S ×ˢ T) := by
    ext x
    simp [Set.mem_mul]
  rw [heq, ← Set.ncard_prod]
  exact Set.ncard_image_le (hS.prod hT)

variable [NumberField F]

/-- **Scale forcing under multiplicative saving**: for fixed $C_P \ge 1$, $\kappa > 0$, and
$\delta \in (0, 1]$, there exists $C > 0$ depending only on $F$, $C_P$, $\kappa$, and $\delta$ such
that for every $(C_P, \kappa)$-admissible set $P \subseteq F$ and every finite nonempty set
$G_0 \subseteq F^\times$, if $A := P \cdot G_0$ satisfies $|A A| \le |A|^{2 - \delta}$, then
$|P \setminus \{0\}|^{\delta / 2} \le C |G_0|^{2 - \delta}$. -/
theorem exists_scale_forcing_of_product_saving
    {C_P κ δ : ℝ} (hCP : 1 ≤ C_P) (hκ : 0 < κ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C > 0, ∀ {P : Set F} {G₀ : Set Fˣ},
      IsAdmissibleCoeffSet C_P κ P →
      G₀.Finite → G₀.Nonempty →
      let A : Set F := P * (Units.val '' G₀)
      ((A * A).ncard : ℝ) ≤ (A.ncard : ℝ) ^ (2 - δ) →
      ((P \ {0}).ncard : ℝ) ^ (δ / 2) ≤ C * (G₀.ncard : ℝ) ^ (2 - δ) := by
  obtain ⟨c, hc, hprod_ge⟩ :=
    exists_ncard_mul_self_ge_of_isAdmissibleCoeffSet (F := F) hCP hκ (half_pos hδ0)
  refine ⟨(2 : ℝ) ^ (2 - δ) / c, by positivity, fun {P} {G₀} hP hG₀_fin hG₀_ne hAA ↦ ?_⟩
  rcases isAdmissibleCoeffSet_iff.mp hP with ⟨hP_fin, hM1, -⟩
  set Pstar : Set F := P \ {0}
  set M : ℕ := Pstar.ncard
  set L : ℕ := G₀.ncard
  let A : Set F := P * (Units.val '' G₀)
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hM1)
  have h2d_nonneg : 0 ≤ 2 - δ := by linarith
  have hA_fin : A.Finite := hP_fin.mul (hG₀_fin.image Units.val)
  obtain ⟨g₀, hg₀⟩ := hG₀_ne
  have hPP_le_AA : (Pstar * Pstar).ncard ≤ (A * A).ncard := by
    have hsub : (fun x : F ↦ ((g₀ : F) * (g₀ : F)) * x) '' (Pstar * Pstar) ⊆ A * A := by
      rintro _ ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, rfl⟩
      have ha₁ : p₁ * (g₀ : F) ∈ A := Set.mul_mem_mul hp₁.1 ⟨g₀, hg₀, rfl⟩
      have ha₂ : p₂ * (g₀ : F) ∈ A := Set.mul_mem_mul hp₂.1 ⟨g₀, hg₀, rfl⟩
      convert Set.mul_mem_mul ha₁ ha₂ using 1
      ring
    calc (Pstar * Pstar).ncard
        = ((fun x : F ↦ ((g₀ : F) * (g₀ : F)) * x) '' (Pstar * Pstar)).ncard :=
          (Set.ncard_image_of_injective _
            (mul_right_injective₀ (mul_ne_zero g₀.ne_zero g₀.ne_zero))).symm
      _ ≤ (A * A).ncard := Set.ncard_le_ncard hsub (hA_fin.mul hA_fin)
  have hP_le_2M : P.ncard ≤ 2 * M := by
    have hcov : P ⊆ Pstar ∪ {0} := fun x hx ↦ by
      by_cases hx0 : x = 0
      · exact Or.inr hx0
      · exact Or.inl ⟨hx, hx0⟩
    calc P.ncard
        ≤ (Pstar ∪ {0}).ncard :=
          Set.ncard_le_ncard hcov (hP_fin.sdiff.union (Set.finite_singleton 0))
      _ ≤ Pstar.ncard + ({0} : Set F).ncard := Set.ncard_union_le Pstar {0}
      _ = M + 1 := by rw [Set.ncard_singleton]
      _ ≤ 2 * M := by omega
  have hA_le : A.ncard ≤ 2 * M * L := by
    calc A.ncard
        ≤ P.ncard * (Units.val '' G₀).ncard := ncard_mul_le hP_fin (hG₀_fin.image Units.val)
      _ = P.ncard * L := by rw [Set.ncard_image_of_injective G₀ Units.val_injective]
      _ ≤ (2 * M) * L := Nat.mul_le_mul_right L hP_le_2M
  have hchain : c * (M : ℝ) ^ (2 - δ / 2) ≤
      (2 : ℝ) ^ (2 - δ) * (M : ℝ) ^ (2 - δ) * (L : ℝ) ^ (2 - δ) := by
    calc c * (M : ℝ) ^ (2 - δ / 2)
        ≤ ((Pstar * Pstar).ncard : ℝ) := hprod_ge hP
      _ ≤ ((A * A).ncard : ℝ) := by exact_mod_cast hPP_le_AA
      _ ≤ (A.ncard : ℝ) ^ (2 - δ) := hAA
      _ ≤ ((2 * M * L : ℕ) : ℝ) ^ (2 - δ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hA_le) h2d_nonneg
      _ = (2 * (M : ℝ) * (L : ℝ)) ^ (2 - δ) := by push_cast; rfl
      _ = (2 : ℝ) ^ (2 - δ) * (M : ℝ) ^ (2 - δ) * (L : ℝ) ^ (2 - δ) := by
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
            Real.mul_rpow two_pos.le hM_pos.le]
  have hsplit : (M : ℝ) ^ (2 - δ / 2) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (2 - δ) := by
    rw [← Real.rpow_add hM_pos]
    ring_nf
  rw [hsplit] at hchain
  have hM2d_pos : 0 < (M : ℝ) ^ (2 - δ) := Real.rpow_pos_of_pos hM_pos _
  have h1 : c * (M : ℝ) ^ (δ / 2) ≤ (2 : ℝ) ^ (2 - δ) * (L : ℝ) ^ (2 - δ) := by
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  exact h1

/-- **Forced coefficient cardinality and ratio height for full-dimensional lattice sets**: for fixed
parameters $C_P \ge 1$, $\kappa > 0$, $c_G > 0$, $C_G \ge 1$, and $\delta \in (0, 1]$, there exist
constants $C_M, C_h > 0$ such that whenever $Y \ge 2$, $P \subseteq F$ is
$(C_P, \kappa)$-admissible, $G \subseteq \Gamma$ satisfies `IsMulLatticeSetAt ψ c_G C_G Y G`, and
$A := P \cdot G$ satisfies $|A A| \le |A|^{2 - \delta}$, one has
$|P \setminus \{0\}| \le C_M Y^{2 \rho (2 - \delta) / \delta}$ and $R(P) \le C_h \log Y$. -/
theorem exists_forced_scales_of_isMulLatticeSetAt
    {Γ : Subgroup Fˣ} {ρ : ℕ}
    (ψ : (Γ ⧸ CommGroup.torsion Γ) ≃* Multiplicative (Fin ρ → ℤ))
    {C_P κ c_G C_G δ : ℝ}
    (hCP : 1 ≤ C_P) (hκ : 0 < κ) (hcG : 0 < c_G) (hCG : 1 ≤ C_G)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C_M > 0, ∃ C_h > 0, ∀ {Y : ℝ}, 2 ≤ Y → ∀ {P : Set F} {G : Set Γ},
      IsAdmissibleCoeffSet C_P κ P →
      IsMulLatticeSetAt ψ c_G C_G Y G →
      ((mulLatticeProd P G * mulLatticeProd P G).ncard : ℝ) ≤
        ((mulLatticeProd P G).ncard : ℝ) ^ (2 - δ) →
      ((P \ {0}).ncard : ℝ) ≤ C_M * Y ^ (2 * (ρ : ℝ) * (2 - δ) / δ) ∧
        ratioHeight P ≤ C_h * Real.log Y := by
  obtain ⟨C₀, hC₀, hsf⟩ := exists_scale_forcing_of_product_saving (F := F) hCP hκ hδ0 hδ1
  have _ : Finite (CommGroup.torsion Γ) := finite_torsion_subgroup Γ
  have htor_pos : 0 < (Nat.card (CommGroup.torsion Γ) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let K_G : ℝ := (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G) ^ ρ
  have hKG_pos : 0 < K_G := by positivity
  let C_M : ℝ := max 2 ((C₀ * K_G ^ (2 - δ)) ^ (2 / δ))
  have hCM_ge2 : 2 ≤ C_M := le_max_left _ _
  have hCM_pos : 0 < C_M := by linarith
  let E : ℝ := 2 * (ρ : ℝ) * (2 - δ) / δ
  have h2d_nonneg : 0 ≤ 2 - δ := by linarith
  have hE_nonneg : 0 ≤ E := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogCP : 0 ≤ Real.log C_P := Real.log_nonneg hCP
  have hlogCM : 0 ≤ Real.log C_M := Real.log_nonneg (by linarith)
  let C_h : ℝ := (2 * Real.log C_P + 2 * κ * Real.log C_M) / Real.log 2 + 2 * κ * E + 1
  have hCh_pos : 0 < C_h := by positivity
  refine ⟨C_M, hCM_pos, C_h, hCh_pos, fun {Y} hY {P} {G} hP hG hAA ↦ ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  rcases (isMulLatticeSetAt_iff ψ).mp hG with ⟨hG_fin, -, hG_lb⟩
  have hG_ncard_pos : 0 < G.ncard := by
    have hpos : (0 : ℝ) < (G.ncard : ℝ) := lt_of_lt_of_le (by positivity) hG_lb
    exact Nat.cast_pos.mp hpos
  have hG_ne : G.Nonempty := (Set.ncard_pos hG_fin).mp hG_ncard_pos
  let G₀ : Set Fˣ := Subtype.val '' G
  have hG₀_fin : G₀.Finite := hG_fin.image Subtype.val
  have hG₀_ne : G₀.Nonempty := hG_ne.image Subtype.val
  have hG₀_ncard : G₀.ncard = G.ncard := Set.ncard_image_of_injective G Subtype.val_injective
  have hA_eq : P * (Units.val '' G₀) = mulLatticeProd P G := by
    rw [mulLatticeProd_def, mulLatticeSet_def, Set.image_image]
  have hM_sf : ((P \ {0}).ncard : ℝ) ^ (δ / 2) ≤ C₀ * (G.ncard : ℝ) ^ (2 - δ) := by
    rw [← hG₀_ncard]
    exact hsf hP hG₀_fin hG₀_ne (by rwa [hA_eq])
  have hG_ub : (G.ncard : ℝ) ≤ K_G * Y ^ ρ := by
    calc (G.ncard : ℝ)
        ≤ (Nat.card (CommGroup.torsion Γ) : ℝ) * (3 * C_G * Y) ^ ρ :=
          ncard_le_of_isMulLatticeSetAt ψ hCG hY hG
      _ = K_G * Y ^ ρ := by
          dsimp [K_G]
          rw [mul_pow, mul_assoc]
  have hM_half : ((P \ {0}).ncard : ℝ) ^ (δ / 2) ≤
      (C₀ * K_G ^ (2 - δ)) * (Y ^ ρ) ^ (2 - δ) := by
    calc ((P \ {0}).ncard : ℝ) ^ (δ / 2)
        ≤ C₀ * (G.ncard : ℝ) ^ (2 - δ) := hM_sf
      _ ≤ C₀ * (K_G * Y ^ ρ) ^ (2 - δ) := by
          gcongr
      _ = (C₀ * K_G ^ (2 - δ)) * (Y ^ ρ) ^ (2 - δ) := by
          rw [Real.mul_rpow hKG_pos.le (by positivity), mul_assoc]
  have hM_bound : ((P \ {0}).ncard : ℝ) ≤ C_M * Y ^ E := by
    have hpow := Real.rpow_le_rpow (by positivity) hM_half (show 0 ≤ 2 / δ by positivity)
    have hlhs : (((P \ {0}).ncard : ℝ) ^ (δ / 2)) ^ (2 / δ) = ((P \ {0}).ncard : ℝ) := by
      have hexp1 : δ / 2 * (2 / δ) = 1 := by field_simp
      rw [← Real.rpow_mul (Nat.cast_nonneg _), hexp1, Real.rpow_one]
    have hrhs : ((C₀ * K_G ^ (2 - δ)) * (Y ^ ρ) ^ (2 - δ)) ^ (2 / δ) =
        (C₀ * K_G ^ (2 - δ)) ^ (2 / δ) * Y ^ E := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Y ρ,
        ← Real.rpow_mul hY_pos.le, ← Real.rpow_mul hY_pos.le]
      congr 2
      dsimp [E]
      ring
    rw [hlhs, hrhs] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hYE_ge1 : 1 ≤ Y ^ E := Real.one_le_rpow hY1 hE_nonneg
  have hmax_le : (max 2 (P \ {0}).ncard : ℝ) ≤ C_M * Y ^ E := by
    refine max_le ?_ hM_bound
    calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
      _ ≤ C_M * Y ^ E := mul_le_mul hCM_ge2 hYE_ge1 zero_le_one hCM_pos.le
  have hlogY_ge : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
  have hconst_scale : 2 * Real.log C_P + 2 * κ * Real.log C_M ≤
      ((2 * Real.log C_P + 2 * κ * Real.log C_M) / Real.log 2) * Real.log Y := by
    calc 2 * Real.log C_P + 2 * κ * Real.log C_M
        = ((2 * Real.log C_P + 2 * κ * Real.log C_M) / Real.log 2) * Real.log 2 :=
          (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ ((2 * Real.log C_P + 2 * κ * Real.log C_M) / Real.log 2) * Real.log Y :=
          mul_le_mul_of_nonneg_left hlogY_ge (by positivity)
  have hR_bound : ratioHeight P ≤ C_h * Real.log Y := by
    have hlog_max : Real.log (max 2 (P \ {0}).ncard : ℝ) ≤ Real.log C_M + E * Real.log Y := by
      have hpos_max : (0 : ℝ) < (max 2 (P \ {0}).ncard : ℝ) :=
        lt_of_lt_of_le two_pos (le_max_left _ _)
      calc Real.log (max 2 (P \ {0}).ncard : ℝ)
          ≤ Real.log (C_M * Y ^ E) := Real.log_le_log hpos_max hmax_le
        _ = Real.log C_M + E * Real.log Y := by
            rw [Real.log_mul hCM_pos.ne' (Real.rpow_pos_of_pos hY_pos E).ne',
              Real.log_rpow hY_pos]
    calc ratioHeight P
        ≤ 2 * Real.log C_P + 2 * κ * Real.log (max 2 (P \ {0}).ncard : ℝ) :=
          ratioHeight_le_of_isAdmissibleCoeffSet hCP hκ hP
      _ ≤ 2 * Real.log C_P + 2 * κ * (Real.log C_M + E * Real.log Y) := by
          gcongr
      _ = (2 * Real.log C_P + 2 * κ * Real.log C_M) + (2 * κ * E) * Real.log Y := by ring
      _ ≤ ((2 * Real.log C_P + 2 * κ * Real.log C_M) / Real.log 2) * Real.log Y +
            (2 * κ * E) * Real.log Y := by linarith
      _ ≤ C_h * Real.log Y := by
          dsimp [C_h]
          have hlogY_pos : 0 < Real.log Y := hlog2.trans_le hlogY_ge
          nlinarith
  exact ⟨hM_bound, hR_bound⟩

end ScaleForcing

end Papers.arxiv_2610_26737
