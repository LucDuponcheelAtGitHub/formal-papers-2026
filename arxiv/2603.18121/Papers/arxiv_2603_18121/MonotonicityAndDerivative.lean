module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Pasteka, "One one type of
   ud-preserving mapping", arXiv:2603.18121 (v3), https://arxiv.org/abs/2603.18121. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2603_18121.Mapping

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Data.Fin.Basic

/-!
# Monotonicity and Differentiability of Cantor Digit-Permutation Mappings

This module formalizes Section 3 of Milan Paštéka, *On one type of ud-preserving mapping*
(`arXiv:2603.18121v3`), analyzing the monotonicity and differentiability of the Cantor
digit-permutation mapping $T_{\boldsymbol{\pi}} : [0, 1] \to [0, 1]$ (`udPermMap`) under
standard Lean axioms:

1. For full-length cyclic permutations $\pi_i$ (`Equiv.Perm.cycleType`) on pairwise coprime
   radices $m_i$, every subinterval $I \subseteq [0, 1]$ of positive length contains both
   strictly ascending and strictly descending pairs for $T_{\boldsymbol{\pi}}$, so
   $T_{\boldsymbol{\pi}}$ is neither monotone nor antitone on $I$.
2. Single-digit Cantor perturbations reduce the difference quotients of $T_{\boldsymbol{\pi}}$
   at $\alpha \in [0, 1)$ to discrete digit secants, forcing any derivative on $[0, 1]$ to be a
   nonzero integer matching the adjacent-digit permutation differences eventually.
3. Combining the integrality of derivatives on $(0, 1)$, Darboux's intermediate value theorem
   for derivatives, and nowhere-monotonicity shows that every positive-length subinterval of
   $[0, 1]$ contains a point of non-differentiability.
4. Under a subsequence secant-limit-$1$ criterion—and unconditionally whenever the standard
   cyclic rotation $\pi_s = (0\,1\,\dots\,m_s - 1)$ (`finRotate`) occurs infinitely often—the
   mapping $T_{\boldsymbol{\pi}}$ is nowhere differentiable on $[0, 1]$.

## Main declarations

- Monotonicity obstructions: `exists_asc_and_desc_pairs_of_cycleType_eq_singleton`,
  `udPermMap_not_monotoneOn_and_not_antitoneOn`.
- Digit-perturbation secant identity and integer derivative formula:
  `udPermMap_secant_perturbCantorDigit`, `hasDerivWithinAt_udPermMap_int_formula`,
  `hasDerivAt_udPermMap_int_formula`.
- Dense non-differentiability via Darboux's theorem:
  `exists_not_differentiable_udPermMap_on_subinterval`.
- Nowhere-differentiability on $[0, 1]$ and prime-radix instantiation:
  `not_differentiable_udPermMap_of_secant_tendsto_one`,
  `finRotate_secant_tendsto_one_of_lt_pred`,
  `not_differentiable_udPermMap_of_frequently_finRotate`,
  `udPermMap_prime_finRotate_not_monotone_and_not_differentiable`.

## Source correspondence

Corresponds to Section 3 of `Buckudtiterationsnew.tex`
(`arXiv:2603.18121v3`):
- Section 3, Eqs. (9)–(10) (L333–341):
  `exists_asc_and_desc_pairs_of_cycleType_eq_singleton`.
- Section 3, Theorem 3 (L326–350):
  `udPermMap_not_monotoneOn_and_not_antitoneOn`.
- Section 3, Eq. (11) (L353–369): `udPermMap_secant_perturbCantorDigit`.
- Section 3, Point 11 repaired (L371–374):
  `hasDerivWithinAt_udPermMap_int_formula`, `hasDerivAt_udPermMap_int_formula`.
- Section 3, Theorem 4 (L375–383): `exists_not_differentiable_udPermMap_on_subinterval`.
- Section 3, Point 12 (L384–390):
  `not_differentiable_udPermMap_of_secant_tendsto_one`.
- Section 3, Point 13 repaired (L391–393):
  `finRotate_secant_tendsto_one_of_lt_pred`,
  `not_differentiable_udPermMap_of_frequently_finRotate`.

## Formalization Notes

Two statement discrepancies in Section 3 of `Buckudtiterationsnew.tex` (`arXiv:2603.18121v3`) are
repaired here (with genuine-carrier counterexamples formalized in
`Papers/arxiv_2603_18121/ErrataCounterexamples.lean` and documented in
`README.md#formalization-notes`):
- In Point 11 (L371–374), the text writes $T_{\boldsymbol{\pi}}(\alpha)$ for
  $T'_{\boldsymbol{\pi}}(\alpha)$ and records the $a_s = 0$ difference as
  $\pi_s(0) - \pi_s(1)$; substituting $a_s = 0$ and $\ell_s = 1$ into Eq. (11) gives
  $(\pi_s(0) - \pi_s(1)) / (0 - 1) = \pi_s(1) - \pi_s(0)$ on $\alpha \in [0, 1]$.
- In Point 13 (L391–393), the literal secant-limit-$1$ condition of Point 12 fails for the
  maximal digit sequence $a_s = m_s - 1$ under $\pi_s = (0\,1\,\dots\,m_s - 1)$ because every
  secant quotient $(\pi_s(m_s - 1) - \pi_s(\ell_s)) / (m_s - 1 - \ell_s) =
  -(\ell_s + 1) / (m_s - 1 - \ell_s)$ is strictly negative. The secant-limit-$1$ condition holds
  for all sequences with $a_s < m_s - 1$ (`finRotate_secant_tendsto_one_of_lt_pred`), and
  the nowhere-differentiability conclusion on all of $[0, 1]$ holds unconditionally whenever
  $\pi_s = \mathrm{finRotate}(m_s)$ infinitely often
  (`not_differentiable_udPermMap_of_frequently_finRotate`).
-/

public section

namespace Papers.arxiv_2603_18121

open Filter Function Set PaperLib
open scoped Topology

/-! ### Section 3.1: Absence of monotonicity on subintervals of positive length -/

private lemma eventually_three_le_of_pairwise_coprime {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (hcop : Pairwise (Nat.Coprime on m)) :
    ∀ᶠ s in Filter.atTop, 3 ≤ m s := by
  by_cases h2 : ∃ i₀, m i₀ = 2
  · obtain ⟨i₀, hi₀⟩ := h2
    refine Filter.eventually_atTop.mpr ⟨i₀ + 1, fun s hs ↦ ?_⟩
    have hc : Nat.Coprime 2 (m s) := hi₀ ▸ hcop (by omega : i₀ ≠ s)
    have hms : 2 ≤ m s := hm s
    by_contra hlt
    rw [show m s = 2 by omega] at hc
    exact absurd hc (by decide)
  · push Not at h2
    exact Filter.Eventually.of_forall fun s ↦ by have := hm s; have := h2 s; omega

private lemma val_le_of_strictMono_fin {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    ∀ (n : ℕ) (hn : n < k), n ≤ (f ⟨n, hn⟩).val
  | 0, _ => Nat.zero_le _
  | n + 1, hn => by
    have hle := val_le_of_strictMono_fin hf n (Nat.lt_of_succ_lt hn)
    have hlt : (f ⟨n, Nat.lt_of_succ_lt hn⟩).val < (f ⟨n + 1, hn⟩).val :=
      hf (show (⟨n, Nat.lt_of_succ_lt hn⟩ : Fin k) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
    omega

private lemma perm_eq_one_of_strictMono {k : ℕ} {τ : Equiv.Perm (Fin k)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hid_le : ∀ x : Fin k, x ≤ τ x := fun x ↦
    Fin.le_iff_val_le_val.mpr (val_le_of_strictMono_fin hτ x.val x.isLt)
  have hsymm : StrictMono τ.symm := fun a b hab ↦ by
    by_contra hnot
    exact not_le_of_gt hab (by simpa using hτ.monotone (le_of_not_gt hnot))
  ext x
  have h2 : τ x ≤ x := by
    simpa using Fin.le_iff_val_le_val.mpr
      (val_le_of_strictMono_fin hsymm (τ x).val (τ x).isLt)
  exact congrArg Fin.val (le_antisymm h2 (hid_le x))

private lemma two_le_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) :
    2 ≤ k :=
  Equiv.Perm.two_le_of_mem_cycleType (hσ ▸ Multiset.mem_singleton_self k)

private lemma apply_ne_self_of_cycleType_eq_singleton {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (hσ : σ.cycleType = {k}) (x : Fin k) :
    σ x ≠ x := by
  have hcard : σ.support.card = k := by
    rw [← Equiv.Perm.sum_cycleType, hσ, Multiset.sum_singleton]
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_card σ.support (by simpa using hcard)
  exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)

/-- Every full-length cyclic permutation on `Fin k` (`σ.cycleType = {k}`) with `3 ≤ k` admits
both an order-preserving pair `k₁ < k₂` with `σ k₁ < σ k₂` and an order-reversing pair
`k₃ < k₄` with `σ k₄ < σ k₃`. -/
theorem exists_asc_and_desc_pairs_of_cycleType_eq_singleton {k : ℕ} (hk : 3 ≤ k)
    {σ : Equiv.Perm (Fin k)} (hσ : σ.cycleType = {k}) :
    ∃ k₁ k₂ k₃ k₄ : Fin k, k₁ < k₂ ∧ σ k₁ < σ k₂ ∧ k₃ < k₄ ∧ σ k₄ < σ k₃ := by
  have hord : orderOf σ = k := by
    rw [← Equiv.Perm.lcm_cycleType, hσ, Multiset.lcm_singleton, normalize_eq]
  have hasc : ∃ k₁ k₂ : Fin k, k₁ < k₂ ∧ σ k₁ < σ k₂ := by
    by_contra hno
    push Not at hno
    have hanti : StrictAnti σ := fun x y hxy ↦
      lt_of_le_of_ne (hno x y hxy) (σ.injective.ne (ne_of_gt hxy))
    have hsq : σ ^ 2 = 1 := perm_eq_one_of_strictMono fun x y hxy ↦ by
      simp only [sq, Equiv.Perm.mul_apply]; exact hanti (hanti hxy)
    have hle : orderOf σ ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq)
    omega
  have hdesc : ∃ k₃ k₄ : Fin k, k₃ < k₄ ∧ σ k₄ < σ k₃ := by
    by_contra hno
    push Not at hno
    have h1 : σ = 1 := perm_eq_one_of_strictMono fun x y hxy ↦
      lt_of_le_of_ne (hno x y hxy) (σ.injective.ne (ne_of_lt hxy))
    rw [h1, orderOf_one] at hord
    omega
  obtain ⟨k₁, k₂, h₁₂, hσ₁₂⟩ := hasc
  obtain ⟨k₃, k₄, h₃₄, hσ₃₄⟩ := hdesc
  exact ⟨k₁, k₂, k₃, k₄, h₁₂, hσ₁₂, h₃₄, hσ₃₄⟩

/-- Under pairwise coprime radices `m` and full-length cyclic permutations `π i` on `Fin (m i)`
(`(π i).cycleType = {m i}`), `udPermMap m π` admits both strictly increasing and strictly
decreasing pairs inside every order-connected subinterval `I ⊆ [0, 1]` of positive length, and is
therefore neither monotone nor antitone on `I`. -/
theorem udPermMap_not_monotoneOn_and_not_antitoneOn {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (i : ℕ) → Equiv.Perm (Fin (m i))}
    (hπ : ∀ i, (π i).cycleType = {m i}) {I : Set ℝ} (hI_ord : I.OrdConnected)
    (hI_sub : I ⊆ Set.Icc (0 : ℝ) 1) (hI_len : ∃ x₁ ∈ I, ∃ x₂ ∈ I, x₁ < x₂) :
    (∃ α₁ ∈ I, ∃ α₂ ∈ I, ∃ α₃ ∈ I, ∃ α₄ ∈ I,
      α₁ < α₂ ∧ udPermMap m π α₁ < udPermMap m π α₂ ∧
      α₃ < α₄ ∧ udPermMap m π α₄ < udPermMap m π α₃) ∧
      ¬ MonotoneOn (udPermMap m π) I ∧ ¬ AntitoneOn (udPermMap m π) I := by
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  obtain ⟨x₁, hx₁, x₂, hx₂, hlt⟩ := hI_len
  have hx₁_01 := hI_sub hx₁
  have hx₂_01 := hI_sub hx₂
  obtain ⟨s, hs_inv, hs3⟩ := (((Real.tendsto_inv_cantorBaseProd_atTop hm).eventually
    (gt_mem_nhds (by linarith : 0 < (x₂ - x₁) / 2))).and
    (eventually_three_le_of_pairwise_coprime hm hcop)).exists
  let mid : ℝ := (x₁ + x₂) / 2
  have hmid_Ico : mid ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by dsimp only [mid]; linarith [hx₁_01.1], by dsimp only [mid]; linarith [hx₂_01.2]⟩
  have hmid_union : mid ∈ ⋃ j ∈ Finset.range (Real.cantorBaseProd m s),
      Real.cantorCylinder m s j := by
    rw [Real.biUnion_cantorCylinder_eq_Ico hm₁ s]; exact hmid_Ico
  simp only [Set.mem_iUnion, Finset.mem_range] at hmid_union
  obtain ⟨j, hj, hmid_cyl⟩ := hmid_union
  have hcyl_sub : Real.cantorCylinder m s j ⊆ I := by
    intro y hy
    rw [Real.cantorCylinder_def] at hmid_cyl hy
    have hstep : (((j + 1 : ℕ) : ℝ) / (Real.cantorBaseProd m s : ℝ)) =
        (j : ℝ) / (Real.cantorBaseProd m s : ℝ) +
          (1 : ℝ) / (Real.cantorBaseProd m s : ℝ) := by push_cast; rw [add_div]
    refine hI_ord.out hx₁ hx₂ ⟨?_, ?_⟩
    · dsimp only [mid] at hmid_cyl; linarith [hy.1, hmid_cyl.2, hstep, hs_inv]
    · dsimp only [mid] at hmid_cyl; linarith [hy.2, hmid_cyl.1, hstep, hs_inv]
  obtain ⟨b, hb, _⟩ := exists_associated_digits_cantorCylinder hm s ⟨j, hj⟩
  have hmid_dig := ((hb mid).mp hmid_cyl).2
  let β : Fin (m s) → ℝ := fun k ↦ perturbCantorDigit m mid s k
  have hβ_mem : ∀ k : Fin (m s), β k ∈ I := fun k ↦
    hcyl_sub ((hb (β k)).mpr ⟨perturbCantorDigit_mem_Ico hm hmid_Ico s k, fun i ↦ by
      rw [cantorDigit_perturbCantorDigit_of_ne hm hmid_Ico s k (ne_of_lt i.isLt), hmid_dig i]⟩)
  have hBs1 : (0 : ℝ) < (Real.cantorBaseProd m (s + 1) : ℝ) :=
    Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ (s + 1))
  have hβ_lt : ∀ {a c : Fin (m s)}, a < c → β a < β c := fun {a c} hac ↦ by
    have ha := sub_perturbCantorDigit (m := m) mid s a
    have hc := sub_perturbCantorDigit (m := m) mid s c
    have hpos := div_pos (sub_pos.mpr (by exact_mod_cast hac : (a.val : ℝ) < c.val)) hBs1
    rw [sub_div] at ha hc hpos
    dsimp only [β] at *; linarith
  have hT_lt : ∀ {a c : Fin (m s)}, π s a < π s c →
      udPermMap m π (β a) < udPermMap m π (β c) := fun {a c} hac ↦ by
    have ha := udPermMap_sub_perturbCantorDigit hm π hmid_Ico s a
    have hc := udPermMap_sub_perturbCantorDigit hm π hmid_Ico s c
    have hpos := div_pos
      (sub_pos.mpr (by exact_mod_cast hac : ((π s a).val : ℝ) < (π s c).val)) hBs1
    rw [sub_div] at ha hc hpos
    dsimp only [β] at *; linarith
  obtain ⟨k₁, k₂, k₃, k₄, hk₁₂, hπ₁₂, hk₃₄, hπ₃₄⟩ :=
    exists_asc_and_desc_pairs_of_cycleType_eq_singleton hs3 (hπ s)
  refine ⟨⟨β k₁, hβ_mem k₁, β k₂, hβ_mem k₂, β k₃, hβ_mem k₃, β k₄, hβ_mem k₄,
    hβ_lt hk₁₂, hT_lt hπ₁₂, hβ_lt hk₃₄, hT_lt hπ₃₄⟩,
    fun hmono ↦ not_le_of_gt (hT_lt hπ₃₄) (hmono (hβ_mem k₃) (hβ_mem k₄) (hβ_lt hk₃₄).le),
    fun hanti ↦ not_le_of_gt (hT_lt hπ₁₂) (hanti (hβ_mem k₁) (hβ_mem k₂) (hβ_lt hk₁₂).le)⟩

/-! ### Section 3.2: Secant identity, integer derivatives, and Darboux non-differentiability -/

/-- Secant quotient identity for single-digit Cantor perturbations on `[0, 1)`: whenever
`ℓ.val ≠ Real.cantorDigit m α s`, the difference quotient of `udPermMap m π` between `α` and
`perturbCantorDigit m α s ℓ` equals the discrete digit secant at coordinate `s`. -/
theorem udPermMap_secant_perturbCantorDigit {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (s : ℕ) {ℓ : Fin (m s)} (hℓ : ℓ.val ≠ Real.cantorDigit m α s) :
    (udPermMap m π α - udPermMap m π (perturbCantorDigit m α s ℓ)) /
        (α - perturbCantorDigit m α s ℓ) =
      ((applyPermDigit m π s (Real.cantorDigit m α s) : ℝ) - ((π s ℓ).val : ℝ)) /
        ((Real.cantorDigit m α s : ℝ) - (ℓ.val : ℝ)) := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  have hB : (0 : ℝ) < (Real.cantorBaseProd m (s + 1) : ℝ) :=
    Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ (s + 1))
  have hdig_ne : (Real.cantorDigit m α s : ℝ) - (ℓ.val : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hℓ.symm)
  have hden_ne : α - perturbCantorDigit m α s ℓ ≠ 0 := by
    rw [sub_perturbCantorDigit]; exact div_ne_zero hdig_ne hB.ne'
  rw [div_eq_iff hden_ne, udPermMap_sub_perturbCantorDigit hm π hα s ℓ, sub_perturbCantorDigit]
  field_simp [hB.ne', hdig_ne]

private lemma cantorPrefixEncode_max_digits {m : ℕ → ℕ} (hm₁ : ∀ i, 1 ≤ m i) (n : ℕ) :
    Real.cantorPrefixEncode m n (fun i ↦ ⟨m i.val - 1, Nat.sub_lt (hm₁ i.val) Nat.one_pos⟩) =
      Real.cantorBaseProd m n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Real.cantorPrefixEncode_succ hm₁ n]
    simp only [Fin.val_castSucc]
    rw [ih]
    have hBn := Real.cantorBaseProd_pos hm₁ n
    have hmn := hm₁ n
    have hBn1 := Real.cantorBaseProd_pos hm₁ (n + 1)
    zify [hBn, hmn, hBn1]
    rw [Real.cantorBaseProd_succ]
    push_cast; ring

private lemma uniform_digit_secant_of_hasDerivWithinAt {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {L : ℝ}
    (hd : HasDerivWithinAt (udPermMap m π) L (Set.Icc (0 : ℝ) 1) α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in Filter.atTop, ∀ ℓ : Fin (m s),
      ℓ.val ≠ Real.cantorDigit m α s →
        |((applyPermDigit m π s (Real.cantorDigit m α s) : ℝ) - ((π s ℓ).val : ℝ)) /
          ((Real.cantorDigit m α s : ℝ) - (ℓ.val : ℝ)) - L| < ε := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  have hslope_tend := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp hd)
  rcases eq_or_lt_of_le hα.2 with rfl | hlt_one
  · obtain ⟨δ, hδ, hδ_close⟩ := hslope_tend (ε / 3) (by positivity)
    filter_upwards [(Real.tendsto_inv_cantorBaseProd_atTop hm).eventually
      (gt_mem_nhds hδ)] with s hs_inv ℓ hℓ_ne
    rw [Real.cantorDigit_one] at hℓ_ne ⊢
    have hℓ_lt : ℓ.val < m s - 1 := by have := ℓ.isLt; omega
    have hBs : (0 : ℝ) < (Real.cantorBaseProd m s : ℝ) :=
      Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ s)
    have hBs1_nat : 1 ≤ Real.cantorBaseProd m (s + 1) := Real.cantorBaseProd_pos hm₁ (s + 1)
    have hBs1 : (0 : ℝ) < (Real.cantorBaseProd m (s + 1) : ℝ) := Nat.cast_pos.mpr hBs1_nat
    let u_s : ℝ :=
      ((Real.cantorBaseProd m (s + 1) - 1 : ℕ) : ℝ) / (Real.cantorBaseProd m (s + 1) : ℝ)
    have hu_cyl : u_s ∈ Real.cantorCylinder m (s + 1) (Real.cantorBaseProd m (s + 1) - 1) := by
      rw [Real.cantorCylinder_def]
      refine ⟨le_rfl, div_lt_div_of_pos_right ?_ hBs1⟩
      exact_mod_cast Nat.lt_succ_self (Real.cantorBaseProd m (s + 1) - 1)
    rw [← cantorPrefixEncode_max_digits hm₁ (s + 1),
      Real.mem_cantorCylinder_iff_cantorDigit hm (s + 1)] at hu_cyl
    have hu_Ico : u_s ∈ Set.Ico (0 : ℝ) 1 := hu_cyl.1
    have hu_dig : Real.cantorDigit m u_s s = m s - 1 := by simpa using hu_cyl.2 (Fin.last s)
    have h1_sub_u : 1 - u_s = (1 : ℝ) / (Real.cantorBaseProd m (s + 1) : ℝ) := by
      dsimp only [u_s]
      rw [Nat.cast_sub hBs1_nat, Nat.cast_one]; field_simp [hBs1.ne']; ring
    let w_s : ℝ := perturbCantorDigit m u_s s ℓ
    have hw_Ico : w_s ∈ Set.Ico (0 : ℝ) 1 := perturbCantorDigit_mem_Ico hm hu_Ico s ℓ
    have hu_sub_w : u_s - w_s =
        (((m s - 1 : ℕ) : ℝ) - (ℓ.val : ℝ)) / (Real.cantorBaseProd m (s + 1) : ℝ) := by
      dsimp only [w_s]; rw [sub_perturbCantorDigit, hu_dig]
    have hnum_ge1 : (1 : ℝ) ≤ ((m s - 1 : ℕ) : ℝ) - (ℓ.val : ℝ) := by
      have : (ℓ.val : ℝ) + 1 ≤ ((m s - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hℓ_lt
      linarith
    have hu_sub_w_ge : 1 - u_s ≤ u_s - w_s := by
      rw [h1_sub_u, hu_sub_w]; exact div_le_div_of_nonneg_right hnum_ge1 hBs1.le
    have h1_sub_u_pos : 0 < 1 - u_s := by rw [h1_sub_u]; positivity
    have hu_sub_w_pos : 0 < u_s - w_s := lt_of_lt_of_le h1_sub_u_pos hu_sub_w_ge
    have h1_sub_w_le : 1 - w_s ≤ (1 : ℝ) / (Real.cantorBaseProd m s : ℝ) := by
      rw [show 1 - w_s = (1 - u_s) + (u_s - w_s) by ring, h1_sub_u, hu_sub_w, ← add_div]
      have htop : 1 + (((m s - 1 : ℕ) : ℝ) - (ℓ.val : ℝ)) ≤ (m s : ℝ) := by
        have hℓ_nn : (0 : ℝ) ≤ (ℓ.val : ℝ) := Nat.cast_nonneg _
        rw [Nat.cast_sub (hm₁ s), Nat.cast_one]; linarith
      calc (1 + (((m s - 1 : ℕ) : ℝ) - (ℓ.val : ℝ))) / (Real.cantorBaseProd m (s + 1) : ℝ)
          ≤ (m s : ℝ) / (Real.cantorBaseProd m (s + 1) : ℝ) :=
            div_le_div_of_nonneg_right htop hBs1.le
        _ = (1 : ℝ) / (Real.cantorBaseProd m s : ℝ) := by
            rw [Real.cantorBaseProd_succ, Nat.cast_mul]
            have hms_pos : (0 : ℝ) < (m s : ℝ) := Nat.cast_pos.mpr (hm₁ s)
            field_simp [hBs.ne', hms_pos.ne']
    have hu_close : |slope (udPermMap m π) 1 u_s - L| < ε / 3 := by
      have hu_dist : dist u_s 1 < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos h1_sub_u_pos]
        exact (le_trans (by linarith [hu_sub_w_pos]) h1_sub_w_le).trans_lt hs_inv
      simpa [Real.dist_eq] using
        hδ_close ⟨Set.Ico_subset_Icc_self hu_Ico, ne_of_lt hu_Ico.2⟩ hu_dist
    have hw_close : |slope (udPermMap m π) 1 w_s - L| < ε / 3 := by
      have hw_dist : dist w_s 1 < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
        exact h1_sub_w_le.trans_lt hs_inv
      simpa [Real.dist_eq] using
        hδ_close ⟨Set.Ico_subset_Icc_self hw_Ico, ne_of_lt hw_Ico.2⟩ hw_dist
    let lam : ℝ := (1 - u_s) / (u_s - w_s)
    have hlam_pos : 0 < lam := div_pos h1_sub_u_pos hu_sub_w_pos
    have hlam_le : lam ≤ 1 := (div_le_one hu_sub_w_pos).mpr hu_sub_w_ge
    have hQ_sec : (udPermMap m π u_s - udPermMap m π w_s) / (u_s - w_s) =
        ((applyPermDigit m π s (m s - 1) : ℝ) - ((π s ℓ).val : ℝ)) /
          (((m s - 1 : ℕ) : ℝ) - (ℓ.val : ℝ)) := by
      simpa [w_s, hu_dig] using udPermMap_secant_perturbCantorDigit hm π hu_Ico s
        (show ℓ.val ≠ Real.cantorDigit m u_s s by rw [hu_dig]; exact hℓ_ne)
    have hcomb : (udPermMap m π u_s - udPermMap m π w_s) / (u_s - w_s) - L =
        (1 + lam) * (slope (udPermMap m π) 1 w_s - L) -
          lam * (slope (udPermMap m π) 1 u_s - L) := by
      rw [slope_def_field, slope_def_field]; dsimp only [lam]
      have hu1_ne : u_s - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hu_Ico.2)
      have hw1_ne : w_s - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hw_Ico.2)
      field_simp [hu_sub_w_pos.ne', hu1_ne, hw1_ne]; ring
    rw [← hQ_sec, hcomb]
    have htri : |(1 + lam) * (slope (udPermMap m π) 1 w_s - L) -
          lam * (slope (udPermMap m π) 1 u_s - L)| ≤
        (1 + lam) * |slope (udPermMap m π) 1 w_s - L| +
          lam * |slope (udPermMap m π) 1 u_s - L| := by
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hlam_pos]
    have h2 : (1 + lam) * |slope (udPermMap m π) 1 w_s - L| ≤
        2 * |slope (udPermMap m π) 1 w_s - L| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h1 : lam * |slope (udPermMap m π) 1 u_s - L| ≤
        1 * |slope (udPermMap m π) 1 u_s - L| :=
      mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)
    linarith
  · have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1, hlt_one⟩
    obtain ⟨δ, hδ, hδ_close⟩ := hslope_tend ε hε
    filter_upwards [(Real.tendsto_inv_cantorBaseProd_atTop hm).eventually
      (gt_mem_nhds hδ)] with s hs_inv ℓ hℓ_ne
    let y : ℝ := perturbCantorDigit m α s ℓ
    have hy_Ico : y ∈ Set.Ico (0 : ℝ) 1 := perturbCantorDigit_mem_Ico hm hα_Ico s ℓ
    have hBs : (0 : ℝ) < (Real.cantorBaseProd m s : ℝ) :=
      Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ s)
    have hBs1 : (0 : ℝ) < (Real.cantorBaseProd m (s + 1) : ℝ) :=
      Nat.cast_pos.mpr (Real.cantorBaseProd_pos hm₁ (s + 1))
    have hdiff_ne : α - y ≠ 0 := by
      dsimp only [y]; rw [sub_perturbCantorDigit]
      exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hℓ_ne.symm)) hBs1.ne'
    have hy_dist : dist y α < δ := by
      rw [Real.dist_eq, abs_sub_comm]; dsimp only [y]
      rw [sub_perturbCantorDigit, abs_div, abs_of_pos hBs1]
      have ha_lt : (Real.cantorDigit m α s : ℝ) < (m s : ℝ) := by
        exact_mod_cast Real.cantorDigit_lt hm₁ α s
      have hℓ_lt : (ℓ.val : ℝ) < (m s : ℝ) := by exact_mod_cast ℓ.isLt
      have ha_nn : (0 : ℝ) ≤ (Real.cantorDigit m α s : ℝ) := Nat.cast_nonneg _
      have hℓ_nn : (0 : ℝ) ≤ (ℓ.val : ℝ) := Nat.cast_nonneg _
      have habs_le : |(Real.cantorDigit m α s : ℝ) - (ℓ.val : ℝ)| ≤ (m s : ℝ) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(Real.cantorDigit m α s : ℝ) - (ℓ.val : ℝ)| /
            (Real.cantorBaseProd m (s + 1) : ℝ)
          ≤ (m s : ℝ) / (Real.cantorBaseProd m (s + 1) : ℝ) :=
            div_le_div_of_nonneg_right habs_le hBs1.le
        _ = (1 : ℝ) / (Real.cantorBaseProd m s : ℝ) := by
            rw [Real.cantorBaseProd_succ, Nat.cast_mul]
            have hms_pos : (0 : ℝ) < (m s : ℝ) := Nat.cast_pos.mpr (hm₁ s)
            field_simp [hBs.ne', hms_pos.ne']
        _ < δ := hs_inv
    have hclose := hδ_close
      ⟨Set.Ico_subset_Icc_self hy_Ico, fun heq ↦ hdiff_ne (sub_eq_zero.mpr heq.symm)⟩ hy_dist
    rw [Real.dist_eq, slope_def_field, show (udPermMap m π y - udPermMap m π α) / (y - α) =
        (udPermMap m π α - udPermMap m π y) / (α - y) by
      rw [← neg_sub (udPermMap m π α), ← neg_sub α, neg_div_neg_eq]] at hclose
    dsimp only [y] at hclose
    rwa [udPermMap_secant_perturbCantorDigit hm π hα_Ico s hℓ_ne] at hclose

/-- If `udPermMap m π` has derivative `L` within `[0, 1]` at `α ∈ [0, 1]`, then `L` is a nonzero
integer `z` which eventually equals `π_s(a_s) - π_s(a_s - 1)` whenever `a_s ≠ 0` and
`π_s(1) - π_s(0)` whenever `a_s = 0`, where `a_s = Real.cantorDigit m α s`. -/
theorem hasDerivWithinAt_udPermMap_int_formula {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {L : ℝ}
    (hd : HasDerivWithinAt (udPermMap m π) L (Set.Icc (0 : ℝ) 1) α) :
    ∃ z : ℤ, z ≠ 0 ∧ L = (z : ℝ) ∧ ∀ᶠ s in Filter.atTop,
      (Real.cantorDigit m α s ≠ 0 →
        z = (applyPermDigit m π s (Real.cantorDigit m α s) : ℤ) -
          (applyPermDigit m π s (Real.cantorDigit m α s - 1) : ℤ)) ∧
      (Real.cantorDigit m α s = 0 →
        z = (applyPermDigit m π s 1 : ℤ) - (applyPermDigit m π s 0 : ℤ)) := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  let ℓ₀ : (s : ℕ) → Fin (m s) := fun s ↦
    if Real.cantorDigit m α s = 0 then ⟨1, hm s⟩
    else ⟨Real.cantorDigit m α s - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Real.cantorDigit_lt hm₁ α s)⟩
  let q : ℕ → ℤ := fun s ↦
    if Real.cantorDigit m α s = 0 then
      (applyPermDigit m π s 1 : ℤ) - (applyPermDigit m π s 0 : ℤ)
    else
      (applyPermDigit m π s (Real.cantorDigit m α s) : ℤ) -
        (applyPermDigit m π s (Real.cantorDigit m α s - 1) : ℤ)
  have hq_ne : ∀ s : ℕ, q s ≠ 0 := by
    intro s
    dsimp only [q]
    split_ifs with h0
    · rw [applyPermDigit_of_lt π (hm s), applyPermDigit_of_lt π (hm₁ s), sub_ne_zero]
      intro heq
      have hfin := (π s).injective (Fin.ext (Int.ofNat.inj heq))
      simp at hfin
    · have ha_lt := Real.cantorDigit_lt hm₁ α s
      have hp_lt := Nat.lt_of_le_of_lt (Nat.sub_le (Real.cantorDigit m α s) 1) ha_lt
      rw [applyPermDigit_of_lt π ha_lt, applyPermDigit_of_lt π hp_lt, sub_ne_zero]
      intro heq
      have hval := congrArg Fin.val ((π s).injective (Fin.ext (Int.ofNat.inj heq)))
      dsimp only at hval; omega
  have hℓ_ne : ∀ s : ℕ, (ℓ₀ s).val ≠ Real.cantorDigit m α s := fun s ↦ by
    dsimp only [ℓ₀]; split_ifs with h0 <;> simp <;> omega
  have hsec_eq : ∀ s : ℕ,
      ((applyPermDigit m π s (Real.cantorDigit m α s) : ℝ) - ((π s (ℓ₀ s)).val : ℝ)) /
        ((Real.cantorDigit m α s : ℝ) - ((ℓ₀ s).val : ℝ)) = (q s : ℝ) := by
    intro s
    rw [← applyPermDigit_fin m π s (ℓ₀ s)]
    dsimp only [ℓ₀, q]
    split_ifs with h0
    · simp [h0]; ring
    · simp [Nat.cast_sub (Nat.pos_of_ne_zero h0)]
  have hq_tendsto : Filter.Tendsto (fun s : ℕ ↦ (q s : ℝ)) Filter.atTop (nhds L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [uniform_digit_secant_of_hasDerivWithinAt hm π hα hd hε] with s hs
    rw [Real.dist_eq, ← hsec_eq s]
    exact hs (ℓ₀ s) (hℓ_ne s)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (uniform_digit_secant_of_hasDerivWithinAt hm π hα hd (show (0 : ℝ) < 1 / 2 by norm_num))
  let z : ℤ := q N
  have hq_const : ∀ s ≥ N, q s = z := by
    intro s hs
    have hs_lt : |(q s : ℝ) - L| < 1 / 2 := by
      rw [← hsec_eq s]; exact hN s hs (ℓ₀ s) (hℓ_ne s)
    have hN_lt : |(z : ℝ) - L| < 1 / 2 := by
      dsimp only [z]; rw [← hsec_eq N]; exact hN N le_rfl (ℓ₀ N) (hℓ_ne N)
    have hdiff : |(q s : ℝ) - (z : ℝ)| < 1 :=
      calc |(q s : ℝ) - (z : ℝ)|
          = |((q s : ℝ) - L) - ((z : ℝ) - L)| := by ring_nf
        _ ≤ |(q s : ℝ) - L| + |(z : ℝ) - L| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hs_lt hN_lt
        _ = 1 := by norm_num
    have hint : |q s - z| < 1 := by exact_mod_cast hdiff
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hint)
  have hL_eq : L = (z : ℝ) :=
    tendsto_nhds_unique hq_tendsto (tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨N, fun s hs ↦ congrArg Int.cast (hq_const s hs).symm⟩))
  refine ⟨z, hq_ne N, hL_eq, Filter.eventually_atTop.mpr ⟨N, fun s hs ↦ ?_⟩⟩
  have hqs : z = q s := (hq_const s hs).symm
  exact ⟨fun hne ↦ by simpa [q, hne] using hqs, fun heq ↦ by simpa [q, heq] using hqs⟩

/-- Unrelativized `HasDerivAt` specialization of `hasDerivWithinAt_udPermMap_int_formula` for
`α ∈ [0, 1]`. -/
theorem hasDerivAt_udPermMap_int_formula {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (π : (j : ℕ) → Equiv.Perm (Fin (m j))) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {L : ℝ}
    (hd : HasDerivAt (udPermMap m π) L α) :
    ∃ z : ℤ, z ≠ 0 ∧ L = (z : ℝ) ∧ ∀ᶠ s in Filter.atTop,
      (Real.cantorDigit m α s ≠ 0 →
        z = (applyPermDigit m π s (Real.cantorDigit m α s) : ℤ) -
          (applyPermDigit m π s (Real.cantorDigit m α s - 1) : ℤ)) ∧
      (Real.cantorDigit m α s = 0 →
        z = (applyPermDigit m π s 1 : ℤ) - (applyPermDigit m π s 0 : ℤ)) :=
  hasDerivWithinAt_udPermMap_int_formula hm π hα hd.hasDerivWithinAt

/-- Under pairwise coprime radices `m` and full-length cyclic permutations `π i`
(`(π i).cycleType = {m i}`), every order-connected subinterval `I ⊆ [0, 1]` of positive length
contains a point where `udPermMap m π` is differentiable neither within `[0, 1]` nor
unconditionally on `ℝ`. -/
theorem exists_not_differentiable_udPermMap_on_subinterval {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (i : ℕ) → Equiv.Perm (Fin (m i))}
    (hπ : ∀ i, (π i).cycleType = {m i}) {I : Set ℝ} (hI_ord : I.OrdConnected)
    (hI_sub : I ⊆ Set.Icc (0 : ℝ) 1) (hI_len : ∃ x₁ ∈ I, ∃ x₂ ∈ I, x₁ < x₂) :
    ∃ x ∈ I, ¬ DifferentiableWithinAt ℝ (udPermMap m π) (Set.Icc (0 : ℝ) 1) x ∧
      ¬ DifferentiableAt ℝ (udPermMap m π) x := by
  have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
  obtain ⟨x₁, hx₁, x₂, hx₂, hlt⟩ := hI_len
  have hx₁_01 := hI_sub hx₁
  have hx₂_01 := hI_sub hx₂
  let u : ℝ := (2 * x₁ + x₂) / 3
  let v : ℝ := (x₁ + 2 * x₂) / 3
  have huv : u < v := by dsimp only [u, v]; linarith
  let J : Set ℝ := Set.Ioo u v
  have hJ_sub_I : J ⊆ I := fun x hx ↦ hI_ord.out hx₁ hx₂
    ⟨by have h1 : u < x := hx.1; dsimp only [u] at h1; linarith,
      by have h2 : x < v := hx.2; dsimp only [v] at h2; linarith⟩
  have hJ_sub_Ioo : J ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨by have h1 : u < x := hx.1; dsimp only [u] at h1; linarith [hx₁_01.1],
      by have h2 : x < v := hx.2; dsimp only [v] at h2; linarith [hx₂_01.2]⟩
  by_contra h_all
  push Not at h_all
  have hdiffAt : ∀ x ∈ J, DifferentiableAt ℝ (udPermMap m π) x := by
    intro x hx
    have hx_Ioo := hJ_sub_Ioo hx
    by_cases hdw : DifferentiableWithinAt ℝ (udPermMap m π) (Set.Icc (0 : ℝ) 1) x
    · exact hdw.differentiableAt (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)
    · exact h_all x (hJ_sub_I hx) hdw
  have hint_deriv : ∀ x ∈ J, ∃ z : ℤ, deriv (udPermMap m π) x = (z : ℝ) := by
    intro x hx
    have hx_Ioo := hJ_sub_Ioo hx
    obtain ⟨z, _, hz, _⟩ := hasDerivAt_udPermMap_int_formula hm π ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
      (hdiffAt x hx).hasDerivAt
    exact ⟨z, hz⟩
  have hdarboux : (deriv (udPermMap m π) '' J).OrdConnected :=
    Set.ordConnected_Ioo.image_deriv hdiffAt
  have hderiv_const : ∀ x ∈ J, ∀ y ∈ J,
      deriv (udPermMap m π) x = deriv (udPermMap m π) y := by
    intro x hx y hy
    by_contra hne
    wlog hxy_lt : deriv (udPermMap m π) x < deriv (udPermMap m π) y generalizing x y
    · exact this y hy x hx (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hxy_lt) (Ne.symm hne))
    obtain ⟨zx, hzx⟩ := hint_deriv x hx
    obtain ⟨zy, hzy⟩ := hint_deriv y hy
    have hzx_lt : zx < zy := by exact_mod_cast (hzx ▸ hzy ▸ hxy_lt : (zx : ℝ) < (zy : ℝ))
    have hle_zy : (zx : ℝ) + 1 / 2 ≤ deriv (udPermMap m π) y := by
      rw [hzy]
      have : (zx : ℝ) + 1 ≤ (zy : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hzx_lt
      linarith
    obtain ⟨w, hw, hw_eq⟩ := hdarboux.out (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
      ⟨by rw [hzx]; linarith, hle_zy⟩
    obtain ⟨zw, hzw⟩ := hint_deriv w hw
    have htwo : ((2 * zw : ℤ) : ℝ) = ((2 * zx + 1 : ℤ) : ℝ) := by
      push_cast; linarith [hzw.symm.trans hw_eq]
    have hint_eq : 2 * zw = 2 * zx + 1 := Int.cast_inj.mp htwo
    omega
  let x₀ : ℝ := (u + v) / 2
  have hx₀ : x₀ ∈ J := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
  let c : ℝ := deriv (udPermMap m π) x₀
  let g : ℝ → ℝ := udPermMap m π - fun x ↦ c * x
  have hg_hasDeriv : ∀ x ∈ J, HasDerivAt g 0 x := by
    intro x hx
    have hfx : HasDerivAt (udPermMap m π) c x := by
      rw [show c = deriv (udPermMap m π) x from (hderiv_const x hx x₀ hx₀).symm]
      exact (hdiffAt x hx).hasDerivAt
    simpa [g] using hfx.sub ((hasDerivAt_id x).const_mul c)
  have hg_const : ∀ x ∈ J, g x = g x₀ := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hg_hasDeriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hg_hasDeriv y hy).deriv) hx hx₀
  have haffine : ∀ x ∈ J, udPermMap m π x = c * x + g x₀ := by
    intro x hx
    have hgx : udPermMap m π x - c * x = g x₀ := hg_const x hx
    linarith
  have hJ_len : ∃ y₁ ∈ J, ∃ y₂ ∈ J, y₁ < y₂ :=
    ⟨(2 * u + v) / 3, ⟨by linarith, by linarith⟩,
      (u + 2 * v) / 3, ⟨by linarith, by linarith⟩, by linarith⟩
  have hnot_mono := (udPermMap_not_monotoneOn_and_not_antitoneOn hcop hπ
    Set.ordConnected_Ioo (hJ_sub_I.trans hI_sub) hJ_len).2
  rcases le_or_gt 0 c with hc | hc
  · refine hnot_mono.1 (fun a ha b hb hab ↦ ?_)
    rw [haffine a ha, haffine b hb]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hab hc) _
  · refine hnot_mono.2 (fun a ha b hb hab ↦ ?_)
    rw [haffine a ha, haffine b hb]
    exact add_le_add_left (mul_le_mul_of_nonpos_left hab hc.le) _

/-! ### Section 3.3: Nowhere-differentiability on `[0, 1]` and cyclic shift criteria -/

/-- If `π i` are full-length cyclic permutations (`(π i).cycleType = {m i}`) and an infinite
index set `S` satisfies the property that for every digit sequence `a` one can select
`ℓ s ≠ a s` on `S` whose discrete digit secants converge to `1` along `S`, then `udPermMap m π`
is nowhere differentiable on `[0, 1]`. -/
theorem not_differentiable_udPermMap_of_secant_tendsto_one {m : ℕ → ℕ}
    {π : (i : ℕ) → Equiv.Perm (Fin (m i))} (hπ : ∀ i, (π i).cycleType = {m i}) {S : Set ℕ}
    (hS : S.Infinite)
    (hsec : ∀ a : (s : ℕ) → Fin (m s), ∃ ℓ : (s : ℕ) → Fin (m s),
      (∀ s ∈ S, ℓ s ≠ a s) ∧
      Filter.Tendsto
        (fun s : ℕ ↦ (((π s (a s)).val : ℝ) - ((π s (ℓ s)).val : ℝ)) /
          (((a s).val : ℝ) - ((ℓ s).val : ℝ)))
        (Filter.atTop ⊓ Filter.principal S) (nhds 1))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ¬ DifferentiableWithinAt ℝ (udPermMap m π) (Set.Icc (0 : ℝ) 1) α ∧
      ¬ DifferentiableAt ℝ (udPermMap m π) α := by
  have hnot_within : ¬ DifferentiableWithinAt ℝ (udPermMap m π) (Set.Icc (0 : ℝ) 1) α := by
    intro hdiff
    have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
    have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
    let L : ℝ := derivWithin (udPermMap m π) (Set.Icc (0 : ℝ) 1) α
    have hd : HasDerivWithinAt (udPermMap m π) L (Set.Icc (0 : ℝ) 1) α := hdiff.hasDerivWithinAt
    let a : (s : ℕ) → Fin (m s) := fun s ↦
      ⟨Real.cantorDigit m α s, Real.cantorDigit_lt hm₁ α s⟩
    obtain ⟨ℓ₀, hℓ₀_ne, hℓ₀_tend⟩ := hsec a
    have hL_tend : Filter.Tendsto
        (fun s : ℕ ↦ (((π s (a s)).val : ℝ) - ((π s (ℓ₀ s)).val : ℝ)) /
          (((a s).val : ℝ) - ((ℓ₀ s).val : ℝ)))
        (Filter.atTop ⊓ Filter.principal S) (nhds L) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      refine Filter.eventually_inf_principal.mpr ?_
      filter_upwards [uniform_digit_secant_of_hasDerivWithinAt hm π hα hd hε] with s hs hsS
      rw [Real.dist_eq]
      simpa [a, applyPermDigit_of_lt π (Real.cantorDigit_lt hm₁ α s)] using
        hs (ℓ₀ s) (fun hval ↦ hℓ₀_ne s hsS (Fin.ext hval))
    have hneBot : (Filter.atTop ⊓ Filter.principal S).NeBot :=
      Filter.frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr hS)
    have hL_one : L = 1 := tendsto_nhds_unique hL_tend hℓ₀_tend
    rw [hL_one] at hd
    obtain ⟨s, hs⟩ := (uniform_digit_secant_of_hasDerivWithinAt hm π hα hd
      (show (0 : ℝ) < 1 / 2 by norm_num)).exists
    have hs_fin : ∀ ℓ : Fin (m s), ℓ.val ≠ (a s).val →
        |(((π s (a s)).val : ℝ) - ((π s ℓ).val : ℝ)) /
          (((a s).val : ℝ) - (ℓ.val : ℝ)) - 1| < 1 / 2 := fun ℓ hne ↦ by
      simpa [a, applyPermDigit_of_lt π (Real.cantorDigit_lt hm₁ α s)] using hs ℓ hne
    have hiff_lt : ∀ ℓ : Fin (m s), ℓ < a s ↔ π s ℓ < π s (a s) := by
      intro ℓ
      refine ⟨fun hlt ↦ ?_, fun hπ_lt ↦ ?_⟩
      · have hpos_q : 0 < (((π s (a s)).val : ℝ) - ((π s ℓ).val : ℝ)) /
            (((a s).val : ℝ) - (ℓ.val : ℝ)) := by
          have := (abs_lt.mp (hs_fin ℓ (ne_of_lt hlt))).1; linarith
        have hden_pos : 0 < ((a s).val : ℝ) - (ℓ.val : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
        exact_mod_cast sub_pos.mp ((div_pos_iff_of_pos_right hden_pos).mp hpos_q)
      · rcases lt_trichotomy ℓ (a s) with hlt | rfl | hgt
        · exact hlt
        · exact (lt_irrefl _ hπ_lt).elim
        · have hpos_q : 0 < (((π s (a s)).val : ℝ) - ((π s ℓ).val : ℝ)) /
              (((a s).val : ℝ) - (ℓ.val : ℝ)) := by
            have := (abs_lt.mp (hs_fin ℓ (ne_of_gt hgt))).1; linarith
          have hq_neg : (((π s (a s)).val : ℝ) - ((π s ℓ).val : ℝ)) /
              (((a s).val : ℝ) - (ℓ.val : ℝ)) < 0 :=
            div_neg_of_pos_of_neg (sub_pos.mpr (by exact_mod_cast hπ_lt))
              (sub_neg.mpr (by exact_mod_cast hgt))
          exact (not_lt_of_gt hpos_q hq_neg).elim
    have hmap : (Finset.Iio (a s)).map (π s).toEmbedding = Finset.Iio (π s (a s)) := by
      ext y
      simp only [Finset.mem_map, Finset.mem_Iio, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨ℓ, hℓ, hy⟩ ↦ hy ▸ (hiff_lt ℓ).mp hℓ,
        fun hy ↦ ⟨(π s).symm y, (hiff_lt _).mpr (by simpa using hy), (π s).apply_symm_apply y⟩⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, Fin.card_Iio, Fin.card_Iio] at hcard
    exact apply_ne_self_of_cycleType_eq_singleton (hπ s) (a s) (Fin.ext hcard.symm)
  exact ⟨hnot_within, fun h ↦ hnot_within h.differentiableWithinAt⟩

private lemma finRotate_secant_of_lt {k : ℕ} {a ℓ : Fin k}
    (ha : a.val < k - 1) (hℓ : ℓ.val < k - 1) (hne : ℓ.val ≠ a.val) :
    (((finRotate k a).val : ℝ) - ((finRotate k ℓ).val : ℝ)) /
      ((a.val : ℝ) - (ℓ.val : ℝ)) = 1 := by
  have hπa : (finRotate k a).val = a.val + 1 := Fin.coe_finRotate_of_add_one_lt (by omega)
  have hπℓ : (finRotate k ℓ).val = ℓ.val + 1 := Fin.coe_finRotate_of_add_one_lt (by omega)
  have hden : (a.val : ℝ) - (ℓ.val : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  rw [hπa, hπℓ]; push_cast
  rw [show (a.val : ℝ) + 1 - ((ℓ.val : ℝ) + 1) = (a.val : ℝ) - (ℓ.val : ℝ) by ring, div_self hden]

/-- For pairwise coprime radices `2 ≤ m i` and an infinite set `S` on which
`π s = finRotate (m s)`, every digit sequence `a` satisfying `(a s).val < m s - 1` on `S`
admits a perturbed digit sequence `ℓ` with `ℓ s ≠ a s` on `S` whose discrete digit secants
converge to `1` along `S`. -/
theorem finRotate_secant_tendsto_one_of_lt_pred {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (hcop : Pairwise (Nat.Coprime on m)) {π : (i : ℕ) → Equiv.Perm (Fin (m i))}
    {S : Set ℕ} (hS : S.Infinite) (hπS : ∀ s ∈ S, π s = finRotate (m s))
    (a : (s : ℕ) → Fin (m s)) (ha : ∀ s ∈ S, (a s).val < m s - 1) :
    ∃ ℓ : (s : ℕ) → Fin (m s), (∀ s ∈ S, ℓ s ≠ a s) ∧
      Filter.Tendsto
        (fun s : ℕ ↦ (((π s (a s)).val : ℝ) - ((π s (ℓ s)).val : ℝ)) /
          (((a s).val : ℝ) - ((ℓ s).val : ℝ)))
        (Filter.atTop ⊓ Filter.principal S) (nhds 1) := by
  let ℓ : (s : ℕ) → Fin (m s) := fun s ↦
    if (a s).val = 0 then ⟨1, hm s⟩
    else ⟨(a s).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a s).isLt⟩
  have hℓ_ne : ∀ s : ℕ, ℓ s ≠ a s := fun s heq ↦ by
    have hval := congrArg Fin.val heq
    dsimp only [ℓ] at hval; split_ifs at hval with h0 <;> simp at hval <;> omega
  refine ⟨ℓ, fun s _ ↦ hℓ_ne s, ?_⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (eventually_three_le_of_pairwise_coprime hm hcop)
  obtain ⟨N, _, hMN⟩ := hS.exists_gt M
  refine tendsto_const_nhds.congr' (Filter.eventually_inf_principal.mpr
    (Filter.eventually_atTop.mpr ⟨N, fun s hs hsS ↦ ?_⟩))
  have hs3 : 3 ≤ m s := hM s (le_trans hMN.le hs)
  have ha_lt : (a s).val < m s - 1 := ha s hsS
  have hℓ_lt : (ℓ s).val < m s - 1 := by dsimp only [ℓ]; split_ifs with h0 <;> simp <;> omega
  dsimp only; rw [hπS s hsS]
  exact (finRotate_secant_of_lt ha_lt hℓ_lt (fun h ↦ hℓ_ne s (Fin.ext h))).symm

/-- Under pairwise coprime radices `m` and full-length cyclic permutations `π i`
(`(π i).cycleType = {m i}`) satisfying `π s = finRotate (m s)` for infinitely many coordinates
`s`, `udPermMap m π` is nowhere differentiable on `[0, 1]` (neither within `[0, 1]` nor
unconditionally on `ℝ`). -/
theorem not_differentiable_udPermMap_of_frequently_finRotate {m : ℕ → ℕ}
    (hcop : Pairwise (Nat.Coprime on m)) {π : (i : ℕ) → Equiv.Perm (Fin (m i))}
    (hπ : ∀ i, (π i).cycleType = {m i})
    (hfreq : ∃ᶠ s in Filter.atTop, π s = finRotate (m s))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ¬ DifferentiableWithinAt ℝ (udPermMap m π) (Set.Icc (0 : ℝ) 1) α ∧
      ¬ DifferentiableAt ℝ (udPermMap m π) α := by
  have hnot_within : ¬ DifferentiableWithinAt ℝ (udPermMap m π) (Set.Icc (0 : ℝ) 1) α := by
    intro hdiff
    have hm : ∀ i, 2 ≤ m i := fun i ↦ two_le_of_cycleType_eq_singleton (hπ i)
    have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
    let L : ℝ := derivWithin (udPermMap m π) (Set.Icc (0 : ℝ) 1) α
    have hd : HasDerivWithinAt (udPermMap m π) L (Set.Icc (0 : ℝ) 1) α := hdiff.hasDerivWithinAt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((uniform_digit_secant_of_hasDerivWithinAt hm π
      hα hd (show (0 : ℝ) < 1 / 3 by norm_num)).and
      (eventually_three_le_of_pairwise_coprime hm hcop))
    obtain ⟨s, hsN, hπs⟩ := (Filter.frequently_atTop.mp hfreq) N
    obtain ⟨hs_close, hs3⟩ := hN s hsN
    let a : Fin (m s) := ⟨Real.cantorDigit m α s, Real.cantorDigit_lt hm₁ α s⟩
    have hpair_close : ∀ ℓ₁ ℓ₂ : Fin (m s), ℓ₁.val ≠ a.val → ℓ₂.val ≠ a.val →
        |(((π s a).val : ℝ) - ((π s ℓ₁).val : ℝ)) / ((a.val : ℝ) - (ℓ₁.val : ℝ)) -
          (((π s a).val : ℝ) - ((π s ℓ₂).val : ℝ)) / ((a.val : ℝ) - (ℓ₂.val : ℝ))| < 2 / 3 := by
      intro ℓ₁ ℓ₂ h1 h2
      have hc1 : |(((π s a).val : ℝ) - ((π s ℓ₁).val : ℝ)) / ((a.val : ℝ) - (ℓ₁.val : ℝ)) - L| <
          1 / 3 := by
        simpa [a, applyPermDigit_of_lt π (Real.cantorDigit_lt hm₁ α s)] using hs_close ℓ₁ h1
      have hc2 : |(((π s a).val : ℝ) - ((π s ℓ₂).val : ℝ)) / ((a.val : ℝ) - (ℓ₂.val : ℝ)) - L| <
          1 / 3 := by
        simpa [a, applyPermDigit_of_lt π (Real.cantorDigit_lt hm₁ α s)] using hs_close ℓ₂ h2
      have htri := abs_sub
        ((((π s a).val : ℝ) - ((π s ℓ₁).val : ℝ)) / ((a.val : ℝ) - (ℓ₁.val : ℝ)) - L)
        ((((π s a).val : ℝ) - ((π s ℓ₂).val : ℝ)) / ((a.val : ℝ) - (ℓ₂.val : ℝ)) - L)
      rw [sub_sub_sub_cancel_right] at htri
      linarith
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt a.isLt) with ha_lt | ha_eq
    · let ℓ₁ : Fin (m s) := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let ℓ₂ : Fin (m s) := ⟨m s - 1, by omega⟩
      have hℓ₁_ne : ℓ₁.val ≠ a.val := by dsimp only [ℓ₁]; split_ifs with h0 <;> simp <;> omega
      have hℓ₁_lt : ℓ₁.val < m s - 1 := by dsimp only [ℓ₁]; split_ifs with h0 <;> simp <;> omega
      have hℓ₂_ne : ℓ₂.val ≠ a.val := by dsimp only [ℓ₂]; omega
      have hq₁ : (((π s a).val : ℝ) - ((π s ℓ₁).val : ℝ)) / ((a.val : ℝ) - (ℓ₁.val : ℝ)) = 1 :=
        hπs ▸ finRotate_secant_of_lt ha_lt hℓ₁_lt hℓ₁_ne
      have hπa : (π s a).val = a.val + 1 := by
        rw [hπs]; exact Fin.coe_finRotate_of_add_one_lt (by omega)
      have hπℓ₂ : (π s ℓ₂).val = 0 := by
        rw [hπs, Fin.coe_finRotate_eq_ite]; dsimp only [ℓ₂]
        simp [show m s - 1 + 1 = m s by omega]
      have hq₂_neg :
          (((π s a).val : ℝ) - ((π s ℓ₂).val : ℝ)) / ((a.val : ℝ) - (ℓ₂.val : ℝ)) < 0 := by
        rw [hπa, hπℓ₂]; push_cast
        have hnum : (0 : ℝ) < (a.val : ℝ) + 1 - 0 := by
          linarith [show (0 : ℝ) ≤ (a.val : ℝ) from Nat.cast_nonneg _]
        exact div_neg_of_pos_of_neg hnum
          (sub_neg.mpr (by exact_mod_cast ha_lt : (a.val : ℝ) < ℓ₂.val))
      have hbound := hpair_close ℓ₁ ℓ₂ hℓ₁_ne hℓ₂_ne
      rw [hq₁] at hbound
      have habs_gt := lt_of_lt_of_le (by linarith) (le_abs_self
        (1 - (((π s a).val : ℝ) - ((π s ℓ₂).val : ℝ)) / ((a.val : ℝ) - (ℓ₂.val : ℝ))))
      linarith
    · let ℓ₁ : Fin (m s) := ⟨0, by omega⟩
      let ℓ₂ : Fin (m s) := ⟨m s - 2, by omega⟩
      have hℓ₁_ne : ℓ₁.val ≠ a.val := by dsimp only [ℓ₁]; omega
      have hℓ₂_ne : ℓ₂.val ≠ a.val := by dsimp only [ℓ₂]; omega
      have hπa : (π s a).val = 0 := by
        rw [hπs, Fin.coe_finRotate_eq_ite, ha_eq]; simp [show m s - 1 + 1 = m s by omega]
      have hπℓ₁ : (π s ℓ₁).val = 1 := by
        rw [hπs]; exact Fin.coe_finRotate_of_add_one_lt (by dsimp only [ℓ₁]; omega)
      have hπℓ₂ : (π s ℓ₂).val = m s - 1 := by
        rw [hπs, show m s - 1 = ℓ₂.val + 1 by dsimp only [ℓ₂]; omega]
        exact Fin.coe_finRotate_of_add_one_lt (by dsimp only [ℓ₂]; omega)
      have hq₁ : (((π s a).val : ℝ) - ((π s ℓ₁).val : ℝ)) / ((a.val : ℝ) - (ℓ₁.val : ℝ)) =
          -((1 : ℝ) / ((m s - 1 : ℕ) : ℝ)) := by
        rw [hπa, hπℓ₁, ha_eq]; dsimp only [ℓ₁]; push_cast; ring
      have hq₂ : (((π s a).val : ℝ) - ((π s ℓ₂).val : ℝ)) / ((a.val : ℝ) - (ℓ₂.val : ℝ)) =
          -((m s - 1 : ℕ) : ℝ) := by
        rw [hπa, hπℓ₂, ha_eq]; dsimp only [ℓ₂]
        have hsub1 : ((m s - 1 : ℕ) : ℝ) - ((m s - 2 : ℕ) : ℝ) = 1 := by
          rw [show m s - 1 = (m s - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
        rw [hsub1]; push_cast; ring
      have hbound := hpair_close ℓ₁ ℓ₂ hℓ₁_ne hℓ₂_ne
      rw [hq₁, hq₂] at hbound
      have hms_cast : (2 : ℝ) ≤ ((m s - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ m s - 1 by omega)
      have hinv_le : (1 : ℝ) / ((m s - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hms_cast
      have habs_ge : (3 / 2 : ℝ) ≤
          |-((1 : ℝ) / ((m s - 1 : ℕ) : ℝ)) - -((m s - 1 : ℕ) : ℝ)| :=
        (by linarith : (3 / 2 : ℝ) ≤
          -((1 : ℝ) / ((m s - 1 : ℕ) : ℝ)) - -((m s - 1 : ℕ) : ℝ)).trans (le_abs_self _)
      linarith
  exact ⟨hnot_within, fun h ↦ hnot_within h.differentiableWithinAt⟩

/-- Concrete intended-domain instantiation on the odd prime radices
`i ↦ Nat.nth Nat.Prime (i + 1)` (`3, 5, 7, 11, ...`) and standard cyclic rotations
`i ↦ finRotate (Nat.nth Nat.Prime (i + 1))`: the resulting Cantor digit-permutation mapping
is neither monotone nor antitone on any order-connected subinterval of `[0, 1]` of positive
length, and is nowhere differentiable on `[0, 1]`. -/
theorem udPermMap_prime_finRotate_not_monotone_and_not_differentiable :
    (∀ I : Set ℝ, I.OrdConnected → I ⊆ Set.Icc (0 : ℝ) 1 →
      (∃ x₁ ∈ I, ∃ x₂ ∈ I, x₁ < x₂) →
      ¬ MonotoneOn
          (udPermMap (fun i ↦ Nat.nth Nat.Prime (i + 1))
            (fun i ↦ finRotate (Nat.nth Nat.Prime (i + 1)))) I ∧
        ¬ AntitoneOn
          (udPermMap (fun i ↦ Nat.nth Nat.Prime (i + 1))
            (fun i ↦ finRotate (Nat.nth Nat.Prime (i + 1)))) I) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      ¬ DifferentiableWithinAt ℝ
          (udPermMap (fun i ↦ Nat.nth Nat.Prime (i + 1))
            (fun i ↦ finRotate (Nat.nth Nat.Prime (i + 1))))
          (Set.Icc (0 : ℝ) 1) α ∧
        ¬ DifferentiableAt ℝ
          (udPermMap (fun i ↦ Nat.nth Nat.Prime (i + 1))
            (fun i ↦ finRotate (Nat.nth Nat.Prime (i + 1)))) α) := by
  have hprime : ∀ i : ℕ, (Nat.nth Nat.Prime (i + 1)).Prime := fun i ↦
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
  have hcop : Pairwise (Nat.Coprime on fun i : ℕ ↦ Nat.nth Nat.Prime (i + 1)) := fun i j hij ↦
    (Nat.coprime_primes (hprime i) (hprime j)).mpr
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.ne (by omega))
  have hπ : ∀ i : ℕ, (finRotate (Nat.nth Nat.Prime (i + 1))).cycleType =
      {Nat.nth Nat.Prime (i + 1)} := fun i ↦ cycleType_finRotate_of_le (hprime i).two_le
  have hfreq : ∃ᶠ s in Filter.atTop,
      finRotate (Nat.nth Nat.Prime (s + 1)) = finRotate (Nat.nth Nat.Prime (s + 1)) :=
    (Filter.Eventually.of_forall fun _ ↦ rfl).frequently
  exact ⟨fun I hI_ord hI_sub hI_len ↦
      (udPermMap_not_monotoneOn_and_not_antitoneOn hcop hπ hI_ord hI_sub hI_len).2,
    fun α hα ↦
      not_differentiable_udPermMap_of_frequently_finRotate hcop hπ hfreq hα⟩

end Papers.arxiv_2603_18121
