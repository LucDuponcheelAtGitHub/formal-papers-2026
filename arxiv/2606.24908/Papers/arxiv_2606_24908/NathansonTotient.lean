module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "On common values of $F_n$
   and Nathanson's totient function $\Phi(m)$", arXiv:2606.24908 (v1),
   https://arxiv.org/abs/2606.24908v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Nathanson's Totient Function $\Phi(m)$ (`arXiv:2606.24908`, Sections 1–3)

This module defines Nathanson's totient function $\Phi(m)$ (Nathanson 2007) on `ℕ` and proves
the arithmetic properties used in Sagar Mandal, *On common values of $F_n$ and Nathanson's
totient function $\Phi(m)$* (`arXiv:2606.24908v1`):

- **Theorem 1.1**: For every integer $m > 1$,
  $\Phi(m) = \sum_{d \mid m} \mu(d) 2^{m/d}$ (`nathansonTotient_eq_sum_moebius`).
- **Theorem 2.3**: For every integer $n \ge 4$,
  $\Phi(n) \ge 2^n - 2^{n-2}$ (`nathansonTotient_ge_two_pow_sub`).
- **Lemma 2.4**: For every integer $n \ge 3$,
  $6 \mid \Phi(n)$ (`six_dvd_nathansonTotient`).
- **Lemma 3.1**: For every integer $n \ge 79$,
  $\bigl\lvert \sum_{d \mid n,\, d > 1} \mu(d) 2^{n/d} \bigr\rvert \le 2^{2n/3}$
  (`abs_sum_moebius_two_pow_le`).
-/

public section

namespace Papers.arxiv_2606_24908

open Finset
open scoped ArithmeticFunction.Moebius

/-- Nathanson's totient function $\Phi(m)$ (Nathanson 2007): for $m \ge 1$, the number of
nonempty subsets $A \subseteq \{1, 2, \dots, m\}$ whose greatest common divisor $\gcd(A)$ is
relatively prime to $m$. For $m = 0$, $\{1, \dots, 0\} = \emptyset$, so $\Phi(0) = 0$. -/
@[expose] def nathansonTotient (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).powerset.filter fun A ↦ A.Nonempty ∧ Nat.Coprime (A.gcd id) m).card

/-- Unfolding characterization of `nathansonTotient`. -/
theorem nathansonTotient_def (m : ℕ) :
    nathansonTotient m =
      ((Finset.Icc 1 m).powerset.filter fun A ↦ A.Nonempty ∧ Nat.Coprime (A.gcd id) m).card :=
  rfl

@[simp]
theorem nathansonTotient_zero : nathansonTotient 0 = 0 := by
  decide

@[simp]
theorem nathansonTotient_one : nathansonTotient 1 = 1 := by
  decide

@[simp]
theorem nathansonTotient_two : nathansonTotient 2 = 2 := by
  decide

@[simp]
theorem nathansonTotient_three : nathansonTotient 3 = 6 := by
  decide

/-- For every positive integer $m \ge 1$, $\Phi(m) \ge 1$ because $\{1\} \subseteq \{1, \dots, m\}$
has $\gcd(\{1\}) = 1$, which is coprime to $m$. -/
theorem nathansonTotient_pos {m : ℕ} (hm : 1 ≤ m) : 0 < nathansonTotient m := by
  rw [nathansonTotient_def, Finset.card_pos]
  refine ⟨{1}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.singleton_nonempty 1, ?_⟩⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  · simp

/-- Every subset counted by $\Phi(m)$ is a nonempty subset of $\{1, \dots, m\}$, so
$\Phi(m) \le 2^m - 1 < 2^m$ for $m \ge 1$. -/
theorem nathansonTotient_le_two_pow_sub_one {m : ℕ} (_hm : 1 ≤ m) :
    nathansonTotient m ≤ 2 ^ m - 1 := by
  have hsub :
      ((Finset.Icc 1 m).powerset.filter fun A ↦ A.Nonempty ∧ Nat.Coprime (A.gcd id) m) ⊆
        (Finset.Icc 1 m).powerset.erase ∅ := by
    intro A hA
    obtain ⟨hApow, hAne, _⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hAne, hApow⟩
  calc nathansonTotient m
      ≤ ((Finset.Icc 1 m).powerset.erase ∅).card := Finset.card_le_card hsub
    _ = (Finset.Icc 1 m).powerset.card - 1 :=
        Finset.card_erase_of_mem (Finset.empty_mem_powerset _)
    _ = 2 ^ m - 1 := by simp [Nat.card_Icc]

private lemma gcd_id_image_mul (g : ℕ) (B : Finset ℕ) :
    (B.image (g * ·)).gcd id = g * B.gcd id := by
  rw [Finset.gcd_image]
  change B.gcd (fun x ↦ g * x) = g * B.gcd id
  rw [Finset.gcd_mul_left]
  simp only [normalize_eq]
  rfl

private lemma mem_Icc_div_of_dvd {m g a : ℕ} (hga : g ∣ a) (ha : a ∈ Finset.Icc 1 m) :
    a / g ∈ Finset.Icc 1 (m / g) := by
  rw [Finset.mem_Icc] at ha ⊢
  obtain ⟨k, rfl⟩ := hga
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp at ha
  · rw [Nat.mul_div_cancel_left k hg]
    refine ⟨?_, ?_⟩
    · by_contra hk0
      have hk : k = 0 := by omega
      subst hk
      simp at ha
    · have ha2 : g * k ≤ m := ha.2
      calc k = g * k / g := (Nat.mul_div_cancel_left k hg).symm
        _ ≤ m / g := Nat.div_le_div_right ha2

private lemma gcd_id_image_div {g : ℕ} {A : Finset ℕ} (hdiv : ∀ a ∈ A, g ∣ a) :
    g * (A.image (· / g)).gcd id = A.gcd id := by
  rw [← gcd_id_image_mul g]
  congr 1
  ext x
  simp only [Finset.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [Nat.mul_div_cancel' (hdiv a ha)]
  · intro hx
    exact ⟨x, hx, Nat.mul_div_cancel' (hdiv x hx)⟩

/-- Divisor sum identity for Nathanson's totient function: for every $m \ge 1$,
$\sum_{d \mid m} \Phi(d) = 2^m - 1$. -/
theorem sum_divisors_nathansonTotient {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, nathansonTotient d = 2 ^ m - 1 := by
  have hm0 : m ≠ 0 := by omega
  let S : Finset (Finset ℕ) := (Finset.Icc 1 m).powerset.filter Finset.Nonempty
  have hcardS : S.card = 2 ^ m - 1 := by
    have heq : S = (Finset.Icc 1 m).powerset.erase ∅ := by
      ext A
      simp [S, Finset.nonempty_iff_ne_empty, and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
      Nat.card_Icc]
    simp
  let f : Finset ℕ → ℕ := fun A ↦ m / Nat.gcd (A.gcd id) m
  have hf_mem : ∀ A ∈ S, f A ∈ m.divisors := by
    intro A _
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), hm0⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (t := m.divisors) hf_mem
  rw [hcardS] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
  let g : ℕ := m / d
  have hgd : g * d = m := Nat.div_mul_cancel hdm
  have hg0 : 0 < g := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd0
  have hmd : m / g = d := by
    rw [← hgd, Nat.mul_div_cancel_left d hg0]
  rw [nathansonTotient_def]
  symm
  refine Finset.card_bij (fun A _ ↦ A.image (· / g)) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAS, hfd⟩ := Finset.mem_filter.mp hA
    obtain ⟨hApow, hAne⟩ := Finset.mem_filter.mp hAS
    have hgcd_eq : Nat.gcd (A.gcd id) m = g := by
      have hdvd : Nat.gcd (A.gcd id) m ∣ m := Nat.gcd_dvd_right _ _
      have hfd' : m / Nat.gcd (A.gcd id) m = d := hfd
      have h1 : Nat.gcd (A.gcd id) m * d = m := by
        rw [← hfd']
        exact Nat.mul_div_cancel' hdvd
      exact Nat.eq_of_mul_eq_mul_right hd0 (h1.trans hgd.symm)
    have hdivA : ∀ a ∈ A, g ∣ a := fun a ha ↦
      hgcd_eq ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Finset.gcd_dvd ha)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hAne.image _, ?_⟩
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hmd ▸ mem_Icc_div_of_dvd (hdivA a ha) (Finset.mem_powerset.mp hApow ha)
    · have hgcd_mul : g * Nat.gcd ((A.image (· / g)).gcd id) d = g := by
        calc g * Nat.gcd ((A.image (· / g)).gcd id) d
            = Nat.gcd (g * (A.image (· / g)).gcd id) (g * d) := (Nat.gcd_mul_left _ _ _).symm
          _ = Nat.gcd (A.gcd id) m := by rw [gcd_id_image_div hdivA, hgd]
          _ = g := hgcd_eq
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (Nat.eq_of_mul_eq_mul_left hg0 (hgcd_mul.trans (mul_one g).symm))
  · intro A₁ hA₁ A₂ hA₂ heq
    obtain ⟨_, hfd₁⟩ := Finset.mem_filter.mp hA₁
    obtain ⟨_, hfd₂⟩ := Finset.mem_filter.mp hA₂
    have hfd₁' : m / Nat.gcd (A₁.gcd id) m = d := hfd₁
    have hfd₂' : m / Nat.gcd (A₂.gcd id) m = d := hfd₂
    have h1 : Nat.gcd (A₁.gcd id) m * d = m := by
      rw [← hfd₁']
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h2 : Nat.gcd (A₂.gcd id) m * d = m := by
      rw [← hfd₂']
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hgcd₁ : Nat.gcd (A₁.gcd id) m = g :=
      Nat.eq_of_mul_eq_mul_right hd0 (h1.trans hgd.symm)
    have hgcd₂ : Nat.gcd (A₂.gcd id) m = g :=
      Nat.eq_of_mul_eq_mul_right hd0 (h2.trans hgd.symm)
    ext x
    constructor
    · intro hx
      have hdiv₁ : g ∣ x := hgcd₁ ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Finset.gcd_dvd hx)
      have hximg : x / g ∈ A₂.image (· / g) := heq ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hximg
      have hdiv₂ : g ∣ y := hgcd₂ ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Finset.gcd_dvd hy)
      have hxy : x = y := by
        calc x = g * (x / g) := (Nat.mul_div_cancel' hdiv₁).symm
          _ = g * (y / g) := by rw [hyx]
          _ = y := Nat.mul_div_cancel' hdiv₂
      rwa [hxy]
    · intro hx
      have hdiv₂ : g ∣ x := hgcd₂ ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Finset.gcd_dvd hx)
      have hximg : x / g ∈ A₁.image (· / g) := heq.symm ▸ Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hximg
      have hdiv₁ : g ∣ y := hgcd₁ ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Finset.gcd_dvd hy)
      have hxy : x = y := by
        calc x = g * (x / g) := (Nat.mul_div_cancel' hdiv₂).symm
          _ = g * (y / g) := by rw [hyx]
          _ = y := Nat.mul_div_cancel' hdiv₁
      rwa [hxy]
  · intro B hB
    obtain ⟨hBpow, hBne, hBcop⟩ := Finset.mem_filter.mp hB
    let A : Finset ℕ := B.image (g * ·)
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      hBne.image _⟩, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp (Finset.mem_powerset.mp hBpow hb)
      exact Finset.mem_Icc.mpr ⟨by nlinarith, hgd ▸ Nat.mul_le_mul_left g hbd⟩
    · have hgcdA : Nat.gcd (A.gcd id) m = g := by
        calc Nat.gcd (A.gcd id) m
            = Nat.gcd (g * B.gcd id) (g * d) := by rw [gcd_id_image_mul, hgd]
          _ = g * Nat.gcd (B.gcd id) d := Nat.gcd_mul_left _ _ _
          _ = g * 1 := by rw [Nat.coprime_iff_gcd_eq_one.mp hBcop]
          _ = g := mul_one g
      dsimp [f]
      rw [hgcdA, ← hgd, Nat.mul_div_cancel_left d hg0]
    · ext b
      simp only [A, Finset.mem_image, exists_exists_and_eq_and, Nat.mul_div_cancel_left _ hg0,
        exists_eq_right]

private lemma sum_moebius_divisors_eq_zero {m : ℕ} (hm : 1 < m) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun n ↦ if n = 1 then (1 : ℤ) else 0) (g := fun _ ↦ (1 : ℤ))
  have h1 : ∀ n > 0, ∑ i ∈ n.divisors, (if i = 1 then (1 : ℤ) else 0) = 1 := by
    intro n hn
    rw [Finset.sum_ite_eq']
    simp [Nat.one_mem_divisors.mpr (by omega : n ≠ 0)]
  have h2 := h.mp h1 m (by omega)
  rw [ite_eq_right_iff.mpr (fun h_eq ↦ by omega)] at h2
  rw [← h2]
  symm
  simpa using Nat.sum_divisorsAntidiagonal' (f := fun d _ ↦ (μ d : ℤ) * 1) (n := m)

/-- General Möbius inversion formula for Nathanson's totient function: for all $m \ge 1$,
$\Phi(m) = \sum_{d \mid m} \mu(d)(2^{m/d} - 1)$. -/
theorem nathansonTotient_eq_sum_moebius_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (nathansonTotient m : ℤ) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * ((2 : ℤ) ^ (m / d) - 1) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun n ↦ (nathansonTotient n : ℤ))
    (g := fun n ↦ (2 : ℤ) ^ n - 1)).mp
  have hsum : ∀ n > 0, ∑ i ∈ n.divisors, (nathansonTotient i : ℤ) = (2 : ℤ) ^ n - 1 := by
    intro n hn
    have hnat : ∑ i ∈ n.divisors, nathansonTotient i = 2 ^ n - 1 :=
      sum_divisors_nathansonTotient hn
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hcast : ((∑ i ∈ n.divisors, nathansonTotient i : ℕ) : ℤ) = ((2 ^ n - 1 : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    simpa [Nat.cast_sub h1] using hcast
  have hres := hinv hsum m hm
  rw [← hres]
  exact Nat.sum_divisorsAntidiagonal (f := fun d e ↦ (μ d : ℤ) * ((2 : ℤ) ^ e - 1)) (n := m)

/-- **Theorem 1.1 (`\label{Nathanson Theorem}`, Nathanson 2007, Theorem 3)**:
For all positive integers $m > 1$,
$$\Phi(m) = \sum_{d \mid m} \mu(d) 2^{m/d}.$$ -/
theorem nathansonTotient_eq_sum_moebius {m : ℕ} (hm : 1 < m) :
    (nathansonTotient m : ℤ) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (m / d) := by
  rw [nathansonTotient_eq_sum_moebius_sub_one (by omega)]
  have hsplit :
      ∑ d ∈ m.divisors, (μ d : ℤ) * ((2 : ℤ) ^ (m / d) - 1) =
        ∑ d ∈ m.divisors, ((μ d : ℤ) * (2 : ℤ) ^ (m / d) - (μ d : ℤ)) :=
    Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hsplit, Finset.sum_sub_distrib, sum_moebius_divisors_eq_zero hm, sub_zero]

/-- Computable natural-number evaluation of $\Phi(m)$ for $m > 1$ via `Int.natAbs`. -/
theorem nathansonTotient_eq_natAbs_sum_moebius {m : ℕ} (hm : 1 < m) :
    nathansonTotient m =
      (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (m / d)).natAbs := by
  have h := nathansonTotient_eq_sum_moebius hm
  exact_mod_cast congrArg Int.natAbs h

/-- **Theorem 2.3 (`\label{thm for bound}`, Chatterjee–Mandal–Mohan)**:
For every integer $n \ge 4$, $\Phi(n) \ge 2^n - 2^{n-2}$. -/
theorem nathansonTotient_ge_two_pow_sub {n : ℕ} (hn : 4 ≤ n) :
    2 ^ n - 2 ^ (n - 2) ≤ nathansonTotient n := by
  let S₁ : Finset (Finset ℕ) := (Finset.Icc 2 n).powerset.image (insert 1)
  let T : Finset ℕ := (Finset.Icc 2 n).erase (n - 1)
  let S₂ : Finset (Finset ℕ) := T.powerset.image (insert (n - 1))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    obtain ⟨B₁, _, rfl⟩ := Finset.mem_image.mp hA₁
    obtain ⟨B₂, hB₂, hB₂eq⟩ := Finset.mem_image.mp hA₂
    have h1 : 1 ∈ insert (n - 1) B₂ := hB₂eq ▸ Finset.mem_insert_self 1 B₁
    rcases Finset.mem_insert.mp h1 with h1eq | h1B₂
    · omega
    · have h1T := Finset.mem_powerset.mp hB₂ h1B₂
      have h1Icc := (Finset.mem_erase.mp h1T).2
      rw [Finset.mem_Icc] at h1Icc
      omega
  have hsub : S₁ ∪ S₂ ⊆
      (Finset.Icc 1 n).powerset.filter fun A ↦ A.Nonempty ∧ Nat.Coprime (A.gcd id) n := by
    intro A hA
    rcases Finset.mem_union.mp hA with hA₁ | hA₂
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA₁
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.insert_nonempty 1 B, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        · have hxIcc := Finset.mem_Icc.mp (Finset.mem_powerset.mp hB hxB)
          exact Finset.mem_Icc.mpr ⟨by omega, hxIcc.2⟩
      · have hgcd1 : (insert 1 B).gcd id = 1 :=
          Nat.dvd_one.mp (Finset.gcd_dvd (Finset.mem_insert_self 1 B))
        simp [hgcd1]
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA₂
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ?_, Finset.insert_nonempty (n - 1) B, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hxIcc := Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hB hxB)).2
          exact Finset.mem_Icc.mpr ⟨by omega, hxIcc.2⟩
      · have hdvd : (insert (n - 1) B).gcd id ∣ n - 1 :=
          Finset.gcd_dvd (Finset.mem_insert_self (n - 1) B)
        have hcop : Nat.Coprime (n - 1) n := by
          have h1 : (n - 1) + 1 = n := by omega
          rw [← h1]
          exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n - 1))
        exact hcop.coprime_dvd_left hdvd
  have hcardS₁ : S₁.card = 2 ^ (n - 1) := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powerset, Nat.card_Icc]
      congr 1
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1₁ : 1 ∉ B₁ := fun h ↦ by
        have := (Finset.mem_Icc.mp (Finset.mem_powerset.mp hB₁ h)).1; omega
      have h1₂ : 1 ∉ B₂ := fun h ↦ by
        have := (Finset.mem_Icc.mp (Finset.mem_powerset.mp hB₂ h)).1; omega
      have her := congrArg (fun s ↦ s.erase 1) heq
      simpa [Finset.erase_insert h1₁, Finset.erase_insert h1₂] using her
  have hcardS₂ : S₂.card = 2 ^ (n - 2) := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powerset]
      have hmem : n - 1 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcardT : T.card = n - 2 := by
        rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]
        omega
      rw [hcardT]
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1₁ : n - 1 ∉ B₁ := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_powerset.mp hB₁ h)).1 rfl
      have h1₂ : n - 1 ∉ B₂ := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_powerset.mp hB₂ h)).1 rfl
      have her := congrArg (fun s ↦ s.erase (n - 1)) heq
      simpa [Finset.erase_insert h1₁, Finset.erase_insert h1₂] using her
  have hpow_eq : 2 ^ n - 2 ^ (n - 2) = 2 ^ (n - 1) + 2 ^ (n - 2) := by
    have hn1 : n = (n - 2) + 2 := by omega
    have hsub1 : (n - 2) + 2 - 1 = (n - 2) + 1 := by omega
    have hsub2 : (n - 2) + 2 - 2 = n - 2 := by omega
    rw [hn1, hsub1, hsub2, pow_add, pow_add]
    omega
  rw [hpow_eq, ← hcardS₁, ← hcardS₂, ← Finset.card_union_of_disjoint hdisj, nathansonTotient_def]
  exact Finset.card_le_card hsub

private lemma three_dvd_two_pow_sub_neg_one_pow (k : ℕ) :
    (3 : ℤ) ∣ (2 : ℤ) ^ k - (-1 : ℤ) ^ k := by
  have hmod : ((2 : ℤ) ^ k) ≡ (-1 : ℤ) ^ k [ZMOD 3] :=
    (by decide : (2 : ℤ) ≡ -1 [ZMOD 3]).pow k
  exact hmod.symm.dvd

private lemma dvd_two_mul_of_squarefree_dvd_two_pow_mul {a m d : ℕ}
    (hsq : Squarefree d) (hdvd : d ∣ 2 ^ a * m) :
    d ∣ 2 * m := by
  have hnot4 : ¬ (4 ∣ d) := fun h4 ↦ by
    have h2u := hsq 2 h4
    norm_num at h2u
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | hd_odd
  · have hk_odd : Odd k := by
      by_contra hnot_odd
      obtain ⟨r, rfl⟩ := Nat.not_odd_iff_even.mp hnot_odd
      exact hnot4 ⟨r, by ring⟩
    have hcop_k : Nat.Coprime k (2 ^ a) :=
      Nat.Coprime.pow_right a (Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd.not_two_dvd_nat).symm
    have hk_dvd : k ∣ 2 ^ a * m := dvd_trans ⟨2, by ring⟩ hdvd
    have hk_m : k ∣ m := hcop_k.dvd_of_dvd_mul_left hk_dvd
    have heq : k + k = 2 * k := by ring
    rw [heq]
    exact mul_dvd_mul_left 2 hk_m
  · have hcop_d : Nat.Coprime d (2 ^ a) :=
      Nat.Coprime.pow_right a (Nat.prime_two.coprime_iff_not_dvd.mpr hd_odd.not_two_dvd_nat).symm
    exact dvd_trans (hcop_d.dvd_of_dvd_mul_left hdvd) (dvd_mul_left m 2)

/-- **Lemma 2.4 (`\label{Lemma 1}`, Ayad–Kihel 2009; Chatterjee–Mandal–Mohan)**:
For every integer $n \ge 3$, $6$ divides $\Phi(n)$. -/
theorem six_dvd_nathansonTotient {n : ℕ} (hn : 3 ≤ n) :
    6 ∣ nathansonTotient n := by
  suffices hZ : (6 : ℤ) ∣ (nathansonTotient n : ℤ) by exact_mod_cast hZ
  have h2 : (2 : ℤ) ∣ (nathansonTotient n : ℤ) := by
    rw [nathansonTotient_eq_sum_moebius (by omega)]
    refine Finset.dvd_sum fun d hd ↦ ?_
    obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdm
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
    have hdiv_pos : 1 ≤ n / d := Nat.div_pos hd_le hd_pos
    exact dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) (by omega)) _
  have h3 : (3 : ℤ) ∣ (nathansonTotient n : ℤ) := by
    rw [nathansonTotient_eq_sum_moebius (by omega)]
    have hdiff :
        (3 : ℤ) ∣
          (∑ d ∈ n.divisors, (μ d : ℤ) * (2 : ℤ) ^ (n / d)) -
            ∑ d ∈ n.divisors, (μ d : ℤ) * (-1 : ℤ) ^ (n / d) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun d _ ↦ ?_
      have hfactor :
          (μ d : ℤ) * (2 : ℤ) ^ (n / d) - (μ d : ℤ) * (-1 : ℤ) ^ (n / d) =
            (μ d : ℤ) * ((2 : ℤ) ^ (n / d) - (-1 : ℤ) ^ (n / d)) := by ring
      rw [hfactor]
      exact dvd_mul_of_dvd_right (three_dvd_two_pow_sub_neg_one_pow (n / d)) _
    suffices halt : ∑ d ∈ n.divisors, (μ d : ℤ) * (-1 : ℤ) ^ (n / d) = 0 by
      rw [halt, sub_zero] at hdiff
      exact hdiff
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨a, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
      rcases le_or_gt 2 a with ha2 | ha1
      · have hterm : ∀ d ∈ (2 ^ a * m).divisors,
            (μ d : ℤ) * (-1 : ℤ) ^ (2 ^ a * m / d) = (μ d : ℤ) := by
          intro d hd
          by_cases hsq : Squarefree d
          · obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
            have hd_dvd : d ∣ 2 * m := dvd_two_mul_of_squarefree_dvd_two_pow_mul hsq hdm
            obtain ⟨q, hq⟩ := hd_dvd
            have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (by positivity)
            have ha_split : 2 ^ a * m = 2 ^ (a - 1) * (d * q) := by
              have ha_eq : a = (a - 1) + 1 := by omega
              calc 2 ^ a * m = 2 ^ ((a - 1) + 1) * m := by rw [← ha_eq]
                _ = 2 ^ (a - 1) * (2 * m) := by rw [pow_succ]; ring
                _ = 2 ^ (a - 1) * (d * q) := by rw [hq]
            have hquot : (2 ^ a * m) / d = 2 ^ (a - 1) * q := by
              rw [ha_split, mul_left_comm, Nat.mul_div_cancel_left _ hd0]
            have hdiv_even : Even ((2 ^ a * m) / d) := by
              rw [hquot]
              exact Even.mul_right (even_two.pow_of_ne_zero (by omega)) q
            rw [hdiv_even.neg_one_pow, mul_one]
          · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        rw [Finset.sum_congr rfl hterm, sum_moebius_divisors_eq_zero (by omega)]
      · have ha : a = 1 := by
          rcases Nat.eq_zero_or_pos a with rfl | hpos
          · simp only [pow_zero, one_mul] at heven
            exact absurd hm_odd (Nat.not_odd_iff_even.mpr heven)
          · omega
        subst ha
        simp only [pow_one] at hn ⊢
        have hm2 : 1 < m := by omega
        have hdisj : Disjoint m.divisors (m.divisors.image (2 * ·)) := by
          rw [Finset.disjoint_left]
          intro z hzm hz2
          obtain ⟨d, _, hzd⟩ := Finset.mem_image.mp hz2
          have hzm_odd : Odd z := hm_odd.of_dvd_nat (Nat.dvd_of_mem_divisors hzm)
          exact hzm_odd.not_two_dvd_nat ⟨d, hzd.symm⟩
        have hunion : (2 * m).divisors = m.divisors ∪ m.divisors.image (2 * ·) := by
          ext z
          simp only [Nat.mem_divisors, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
            Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hz2m, hm0⟩
            rcases Nat.even_or_odd z with ⟨k, hz⟩ | hzodd
            · right
              refine ⟨k, ⟨?_, hm0⟩, by omega⟩
              rw [hz] at hz2m
              have h2k : 2 * k ∣ 2 * m := by rwa [← two_mul] at hz2m
              exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h2k
            · left
              have hcopz2 : Nat.Coprime z 2 :=
                (Nat.prime_two.coprime_iff_not_dvd.mpr hzodd.not_two_dvd_nat).symm
              exact ⟨hcopz2.dvd_of_dvd_mul_left hz2m, hm0⟩
          · rintro (⟨hzm, hm0⟩ | ⟨d, ⟨hdm, hm0⟩, rfl⟩)
            · exact ⟨dvd_mul_of_dvd_right hzm 2, hm0⟩
            · exact ⟨mul_dvd_mul_left 2 hdm, hm0⟩
        rw [hunion, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ (by decide : 2 ≠ 0) h)]
        have hs1 : ∑ d ∈ m.divisors, (μ d : ℤ) * (-1 : ℤ) ^ (2 * m / d) =
            ∑ d ∈ m.divisors, (μ d : ℤ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdm := Nat.dvd_of_mem_divisors hd
          have hquot : 2 * m / d = 2 * (m / d) := Nat.mul_div_assoc 2 hdm
          rw [hquot, (even_two_mul (m / d)).neg_one_pow, mul_one]
        have hs2 : ∑ d ∈ m.divisors, (μ (2 * d) : ℤ) * (-1 : ℤ) ^ (2 * m / (2 * d)) =
            ∑ d ∈ m.divisors, (μ d : ℤ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdm := Nat.dvd_of_mem_divisors hd
          have hquot : 2 * m / (2 * d) = m / d := Nat.mul_div_mul_left m d (by decide)
          have hodd_q : Odd (m / d) := hm_odd.of_dvd_nat (Nat.div_dvd_of_dvd hdm)
          have hd_odd : Odd d := hm_odd.of_dvd_nat hdm
          have hcop2d : Nat.Coprime 2 d :=
            Nat.prime_two.coprime_iff_not_dvd.mpr hd_odd.not_two_dvd_nat
          have hmu2d : μ (2 * d) = -μ d := by
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop2d,
              ArithmeticFunction.moebius_apply_prime Nat.prime_two]
            ring
          rw [hquot, hodd_q.neg_one_pow, hmu2d]
          ring
        rw [hs1, hs2, sum_moebius_divisors_eq_zero hm2, add_zero]
    · have hsum_odd : ∑ d ∈ n.divisors, (μ d : ℤ) * (-1 : ℤ) ^ (n / d) =
          -∑ d ∈ n.divisors, (μ d : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdn := Nat.dvd_of_mem_divisors hd
        have hodd_q : Odd (n / d) := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hdn)
        rw [hodd_q.neg_one_pow]
        ring
      rw [hsum_odd, sum_moebius_divisors_eq_zero (by omega), neg_zero]
  exact Int.ofNat_dvd.mpr (Nat.lcm_dvd (Int.ofNat_dvd.mp h2) (Int.ofNat_dvd.mp h3))

private lemma sub_one_pow_six_le_two_pow {n : ℕ} (hn : 79 ≤ n) :
    (n - 1) ^ 6 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : k ^ 6 ≤ 2 * (k - 1) ^ 6 := by
      let u := k - 1
      have hu : 78 ≤ u := by omega
      have hk_eq : k = u + 1 := by omega
      conv_lhs => rw [hk_eq]
      change (u + 1) ^ 6 ≤ 2 * u ^ 6
      nlinarith [sq_nonneg (u ^ 3), sq_nonneg (u ^ 2), sq_nonneg u]
    calc (k + 1 - 1) ^ 6 = k ^ 6 := by congr 1
      _ ≤ 2 * (k - 1) ^ 6 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- **Lemma 3.1**: For every integer $n \ge 79$,
$$\left\lvert \sum_{\substack{d \mid n \\ d > 1}} \mu(d) 2^{n/d} \right\rvert \le 2^{2n/3}.$$ -/
theorem abs_sum_moebius_two_pow_le {n : ℕ} (hn : 79 ≤ n) :
    |∑ d ∈ n.divisors.filter (1 < ·),
      (ArithmeticFunction.moebius d : ℝ) * (2 : ℝ) ^ (n / d)| ≤
      (2 : ℝ) ^ ((2 * (n : ℝ)) / 3) := by
  let S := n.divisors.filter fun d ↦ 1 < d ∧ Squarefree d
  have hsum_eq :
      ∑ d ∈ n.divisors.filter (1 < ·), (μ d : ℝ) * (2 : ℝ) ^ (n / d) =
        ∑ d ∈ S, (μ d : ℝ) * (2 : ℝ) ^ (n / d) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h1 : 1 < d
    · by_cases hsq : Squarefree d
      · simp [h1, hsq]
      · simp [h1, hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    · simp [h1]
  have hcardS : S.card ≤ n - 1 := by
    have hsub : S ⊆ Finset.Icc 2 n := by
      intro d hd
      obtain ⟨hdn, hd1, _⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hdn)⟩
    calc S.card ≤ (Finset.Icc 2 n).card := Finset.card_le_card hsub
      _ = n - 1 := by rw [Nat.card_Icc]; omega
  have hterm : ∀ d ∈ S, |(μ d : ℝ) * (2 : ℝ) ^ (n / d)| ≤ (2 : ℝ) ^ (n / 2) := by
    intro d hd
    obtain ⟨_, hd1, hsq⟩ := Finset.mem_filter.mp hd
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n / d))]
    have hmu : |(μ d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
    rw [hmu, one_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_left (by omega) (by decide))
  have hbound1 :
      |∑ d ∈ n.divisors.filter (1 < ·), (μ d : ℝ) * (2 : ℝ) ^ (n / d)| ≤
        ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n / 2) := by
    rw [hsum_eq]
    calc |∑ d ∈ S, (μ d : ℝ) * (2 : ℝ) ^ (n / d)|
        ≤ ∑ d ∈ S, |(μ d : ℝ) * (2 : ℝ) ^ (n / d)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ S, (2 : ℝ) ^ (n / 2) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (2 : ℝ) ^ (n / 2) := by simp
      _ ≤ ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n / 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcardS) (by positivity)
  refine hbound1.trans ?_
  have hlhs_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n / 2) := by positivity
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ ((2 * (n : ℝ)) / 3) := Real.rpow_nonneg (by norm_num) _
  rw [← pow_le_pow_iff_left₀ hlhs_nn hrhs_nn (by decide : 6 ≠ 0)]
  have hpow6_nat : (((n - 1) ^ 6 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (sub_one_pow_six_le_two_pow hn)
  have hdiv2 : 6 * (n / 2) ≤ 3 * n := by omega
  have hpow_le : (2 : ℝ) ^ (6 * (n / 2)) ≤ (2 : ℝ) ^ (3 * n) :=
    pow_le_pow_right₀ (by norm_num) hdiv2
  have hrhs6 : ((2 : ℝ) ^ ((2 * (n : ℝ)) / 3)) ^ 6 = (2 : ℝ) ^ (4 * n) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 * (n : ℝ)) / 3)) 6,
      ← Real.rpow_mul (by norm_num)]
    have hexp : (2 * (n : ℝ)) / 3 * (6 : ℕ) = ((4 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  calc (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n / 2)) ^ 6
      = (((n - 1) ^ 6 : ℕ) : ℝ) * (2 : ℝ) ^ (6 * (n / 2)) := by
        rw [mul_pow, ← pow_mul]
        push_cast
        ring
    _ ≤ ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (3 * n) :=
        mul_le_mul hpow6_nat hpow_le (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (4 * n) := by
        push_cast
        rw [← pow_add, show n + 3 * n = 4 * n by ring]
    _ = ((2 : ℝ) ^ ((2 * (n : ℝ)) / 3)) ^ 6 := hrhs6.symm

end Papers.arxiv_2606_24908
