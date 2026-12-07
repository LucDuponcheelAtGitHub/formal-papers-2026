module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Liangxun Li, "On a conjecture
   on Romanoff type sumsets", arXiv:2606.06118, https://arxiv.org/abs/2606.06118. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Romanoff-Type Sumsets, Representation Functions, and Conjectures

Core definitions, structural parity and permutation-invariance lemmas, upper and lower counting
bounds for the generalized power-of-two set $\mathcal{A}$, lower asymptotic density bridges, and
statements of Chen's conjecture, the weak uniform Hardy--Littlewood conjecture, and the open
section-3 problem from Yuchen Ding and Liangxun Li, *On a conjecture on Romanoff type sumsets*
(`arXiv:2606.06118v2`).

## Main declarations

- `Papers.arxiv_2606_06118.romanoffExpSet`: the generalized power-of-two set
  $\mathcal{A} = \{2^{\lfloor m_1^{r_1} \rfloor} + \cdots + 2^{\lfloor m_t^{r_t} \rfloor} :
  m_i \in \mathbb{N}_{\ge 1}\}$.
- `Papers.arxiv_2606_06118.romanoffExpCount`: counting function $\mathcal{A}(x)$.
- `Papers.arxiv_2606_06118.romanoffSumset`, `Papers.arxiv_2606_06118.romanoffTwinSet`:
  $\mathcal{R}_{\mathcal{A}} = \mathbb{P} + \mathcal{A}$ and
  $\mathcal{R}_{\mathcal{A}} \cap (\mathcal{R}_{\mathcal{A}} + 2)$.
- `Papers.arxiv_2606_06118.romanoffRepCount`: representation count
  $f_{\mathcal{A}}(n) = \#\{(p, a) \in \mathbb{P} \times \mathcal{A} : n = p + a\}$.
- `Papers.arxiv_2606_06118.ChenRomanoffConjecture`,
  `Papers.arxiv_2606_06118.WeakUniformHardyLittlewoodConjecture`,
  `Papers.arxiv_2606_06118.UnconditionalRomanoffTwinLogDivProblem`: formal statements of
  Conjecture 1.1, Conjecture 1.2, and Problem 1.
- `Papers.arxiv_2606_06118.romanoffExpCount_le_rpow_log`,
  `Papers.arxiv_2606_06118.romanoffExpCount_ge_rpow_log`: upper bound (Eq. (3.20)) and
  lower bound (Lemma 2.1) on $\mathcal{A}(x)$.
- `Papers.arxiv_2606_06118.not_romanoffExpCount_ge_rpow_log_of_zero`,
  `Papers.arxiv_2606_06118.not_romanoffExpCount_ge_rpow_log_half`: counterexamples showing
  that $t \ge 1$ and $r_i \ge 1$ are genuinely needed in Lemma 2.1.

## Source correspondence

- `Ding-Li.tex`:
  - Eq. (1.1) (`Ding-Li.tex:157`): `romanoffExpSet`, `romanoffExpCount`.
  - Eq. (1.2) (`Ding-Li.tex:161`): `romanoffSumset`, `romanoffTwinSet`.
  - Conjecture 1.1 (`Ding-Li.tex:166`): `ChenRomanoffConjecture`.
  - Conjecture 1.2 (`Ding-Li.tex:176`): `WeakUniformHardyLittlewoodConjecture`.
  - Section 2 (`Ding-Li.tex:227`): `romanoffRepCount`.
  - Lemma 2.1 (`Ding-Li.tex:252`): `romanoffExpCount_ge_rpow_log`.
  - Eq. (3.20) (`Ding-Li.tex:562`): `romanoffExpCount_le_rpow_log`.
  - Problem 1 (`Ding-Li.tex:688`): `UnconditionalRomanoffTwinLogDivProblem`.

## Formalization Notes

- **Lemma 2.1 (`Ding-Li.tex:252-258`)**: The source lemma states
  $\mathcal{A}(x) \gg (\log x)^{1/r_1 + \cdots + 1/r_t}$ for arbitrary positive $r_i$, omitting the
  Section 1 standing assumptions $t \ge 1$ and $r_i \ge 1$ (`Ding-Li.tex:156`). Without these
  assumptions the bound fails (witnessed at $t = 0$ by `not_romanoffExpCount_ge_rpow_log_of_zero`
  and at $t = 1, r_1 = 1/2$ by `not_romanoffExpCount_ge_rpow_log_half`). The formalized theorem
  `romanoffExpCount_ge_rpow_log` restores `1 ≤ t` and `∀ i, 1 ≤ r i`.
-/

public section

namespace Papers.arxiv_2606_06118

open Finset Filter
open scoped Topology

/-! ### 1. Core Sets, Counting Functions, and Conjectures -/

section CoreDefinitions

/-- The generalized power-of-two set
$$\mathcal{A} = \left\{2^{\lfloor m_1^{r_1} \rfloor} + \cdots + 2^{\lfloor m_t^{r_t} \rfloor} :
  m_i \in \mathbb{N}_{\ge 1},\ 1 \le i \le t\right\}$$
for a tuple $r = (r_1, \dots, r_t)$ of real exponents (Eq. (1.1)). -/
@[expose] def romanoffExpSet {t : ℕ} (r : Fin t → ℝ) : Set ℕ :=
  {a : ℕ | ∃ m : Fin t → ℕ, (∀ i, 1 ≤ m i) ∧ a = ∑ i, 2 ^ ⌊(m i : ℝ) ^ r i⌋₊}

/-- Definitional unfolding of `romanoffExpSet`. -/
lemma romanoffExpSet_def {t : ℕ} (r : Fin t → ℝ) :
    romanoffExpSet r =
      {a : ℕ | ∃ m : Fin t → ℕ, (∀ i, 1 ≤ m i) ∧ a = ∑ i, 2 ^ ⌊(m i : ℝ) ^ r i⌋₊} := rfl

/-- Membership characterization for `romanoffExpSet`. -/
@[simp] lemma mem_romanoffExpSet_iff {t : ℕ} {r : Fin t → ℝ} {a : ℕ} :
    a ∈ romanoffExpSet r ↔
      ∃ m : Fin t → ℕ, (∀ i, 1 ≤ m i) ∧ a = ∑ i, 2 ^ ⌊(m i : ℝ) ^ r i⌋₊ := Iff.rfl

/-- Counting function $\mathcal{A}(x) = \#\{a \in \mathcal{A} : 1 \le a \le x\}$. -/
@[expose] noncomputable def romanoffExpCount {t : ℕ} (r : Fin t → ℝ) (x : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r).card

/-- Definitional unfolding of `romanoffExpCount`. -/
lemma romanoffExpCount_def {t : ℕ} (r : Fin t → ℝ) (x : ℝ) :
    romanoffExpCount r x =
      (by classical exact ((Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r).card) := rfl

/-- The Romanoff-type sumset $\mathcal{R}_{\mathcal{A}} = \mathbb{P} + \mathcal{A}$
(Eq. (1.2)). -/
@[expose] def romanoffSumset {t : ℕ} (r : Fin t → ℝ) : Set ℕ :=
  {n : ℕ | ∃ p a, p.Prime ∧ a ∈ romanoffExpSet r ∧ p + a = n}

/-- Definitional unfolding of `romanoffSumset`. -/
lemma romanoffSumset_def {t : ℕ} (r : Fin t → ℝ) :
    romanoffSumset r = {n : ℕ | ∃ p a, p.Prime ∧ a ∈ romanoffExpSet r ∧ p + a = n} := rfl

/-- Membership characterization for `romanoffSumset`. -/
@[simp] lemma mem_romanoffSumset_iff {t : ℕ} {r : Fin t → ℝ} {n : ℕ} :
    n ∈ romanoffSumset r ↔ ∃ p a, p.Prime ∧ a ∈ romanoffExpSet r ∧ p + a = n := Iff.rfl

/-- The twin Romanoff-type intersection
$\mathcal{R}_{\mathcal{A}} \cap (\mathcal{R}_{\mathcal{A}} + 2)$. -/
@[expose] def romanoffTwinSet {t : ℕ} (r : Fin t → ℝ) : Set ℕ :=
  romanoffSumset r ∩ {m : ℕ | ∃ n ∈ romanoffSumset r, n + 2 = m}

/-- Definitional unfolding of `romanoffTwinSet`. -/
lemma romanoffTwinSet_def {t : ℕ} (r : Fin t → ℝ) :
    romanoffTwinSet r = romanoffSumset r ∩ {m : ℕ | ∃ n ∈ romanoffSumset r, n + 2 = m} := rfl

/-- Membership characterization for `romanoffTwinSet`. -/
@[simp] lemma mem_romanoffTwinSet_iff {t : ℕ} {r : Fin t → ℝ} {m : ℕ} :
    m ∈ romanoffTwinSet r ↔ m ∈ romanoffSumset r ∧ ∃ n ∈ romanoffSumset r, n + 2 = m := Iff.rfl

/-- Representation function $f_{\mathcal{A}}(n) = \#\{(p, a) \in \mathbb{P} \times \mathcal{A} :
n = p + a\}$. -/
@[expose] noncomputable def romanoffRepCount {t : ℕ} (r : Fin t → ℝ) (n : ℕ) : ℕ := by
  classical
  exact ((Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).card

/-- Definitional unfolding of `romanoffRepCount`. -/
lemma romanoffRepCount_def {t : ℕ} (r : Fin t → ℝ) (n : ℕ) :
    romanoffRepCount r n =
      (by classical exact ((Nat.primesLE n).filter fun p ↦ n - p ∈ romanoffExpSet r).card) := rfl

/-- Chen's conjecture (Ding–Li, Conjecture 1.1; Chen, Conjecture 1.7): if $r_1, \dots, r_t$ are
positive integers ($t \ge 1$) with $r_1^{-1} + \cdots + r_t^{-1} \ge 1$, then
$\mathcal{R}_{\mathcal{A}} \cap (\mathcal{R}_{\mathcal{A}} + 2)$ has positive lower asymptotic
density. -/
@[expose] def ChenRomanoffConjecture : Prop :=
  ∀ (t : ℕ) (r : Fin t → ℕ), 1 ≤ t → (∀ i, 1 ≤ r i) →
    (1 : ℝ) ≤ ∑ i, ((r i : ℝ))⁻¹ →
      0 < ProbabilityTheory.lowerAsymptoticDensity (romanoffTwinSet fun i ↦ (r i : ℝ))

/-- Weak uniform Hardy–Littlewood conjecture (Ding–Li, Conjecture 1.2): there exist $\delta > 0$,
$c > 0$, and $X_0 \ge 2$ such that $\#\{p \le x : p, p + h \in \mathbb{P}\} \ge c x / (\log x)^2$
uniformly for all $x \ge X_0$ and all even integers $2 \le h \le x^\delta$. -/
@[expose] def WeakUniformHardyLittlewoodConjecture : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧
    ∀ x : ℝ, X₀ ≤ x → ∀ h : ℕ, 2 ≤ h → Even h → (h : ℝ) ≤ x ^ δ →
      c * (x / (Real.log x) ^ 2) ≤
        (((Nat.primesLE ⌊x⌋₊).filter fun p ↦ (p + h).Prime).card : ℝ)

/-- Open problem posed at the end of Section 3 of Ding–Li (Problem 1): prove unconditionally
that $\#\{n \le x : n, n + 2 \in \mathbb{P} + \{2^m : m \ge 1\}\} / (x / \log x) \to \infty$ as
$x \to \infty$. -/
@[expose] noncomputable def UnconditionalRomanoffTwinLogDivProblem : Prop := by
  classical
  exact Tendsto
    (fun x : ℝ ↦
      (((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
          n ∈ romanoffSumset (fun _ : Fin 1 ↦ (1 : ℝ)) ∧
            n + 2 ∈ romanoffSumset (fun _ : Fin 1 ↦ (1 : ℝ))).card : ℝ) /
        (x / Real.log x))
    atTop atTop

end CoreDefinitions

/-! ### 2. Structural Properties of `romanoffExpSet` and `romanoffRepCount` -/

section StructuralProperties

/-- Every element of `romanoffExpSet r` is at least $2t$ when $r_i \ge 1$ for all $i$. -/
theorem two_mul_le_of_mem_romanoffExpSet {t : ℕ} {r : Fin t → ℝ} (hr : ∀ i, 1 ≤ r i)
    {a : ℕ} (ha : a ∈ romanoffExpSet r) : 2 * t ≤ a := by
  rcases ha with ⟨m, hm, rfl⟩
  have hterm : ∀ i : Fin t, 2 ≤ 2 ^ ⌊(m i : ℝ) ^ r i⌋₊ := fun i ↦ by
    have hm1 : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm i
    have hpow1 : ((1 : ℕ) : ℝ) ≤ (m i : ℝ) ^ r i := by
      simpa using Real.one_le_rpow hm1 (le_trans zero_le_one (hr i))
    have hfl1 : 1 ≤ ⌊(m i : ℝ) ^ r i⌋₊ := Nat.le_floor hpow1
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ ⌊(m i : ℝ) ^ r i⌋₊ := Nat.pow_le_pow_right (by decide) hfl1
  calc 2 * t = ∑ _i : Fin t, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin t, 2 ^ ⌊(m i : ℝ) ^ r i⌋₊ := Finset.sum_le_sum fun i _ ↦ hterm i

/-- Every element of `romanoffExpSet r` is positive when $t \ge 1$ and $r_i \ge 1$. -/
theorem pos_of_mem_romanoffExpSet {t : ℕ} (ht : 1 ≤ t) {r : Fin t → ℝ} (hr : ∀ i, 1 ≤ r i)
    {a : ℕ} (ha : a ∈ romanoffExpSet r) : 0 < a := by
  have := two_mul_le_of_mem_romanoffExpSet hr ha
  omega

/-- Every element of `romanoffExpSet r` is even when $r_i \ge 1$ for all $i$. -/
theorem even_of_mem_romanoffExpSet {t : ℕ} {r : Fin t → ℝ} (hr : ∀ i, 1 ≤ r i)
    {a : ℕ} (ha : a ∈ romanoffExpSet r) : Even a := by
  rcases ha with ⟨m, hm, rfl⟩
  refine Finset.sum_induction (fun i ↦ 2 ^ ⌊(m i : ℝ) ^ r i⌋₊) (fun n ↦ Even n)
    (fun _ _ ha hb ↦ ha.add hb) Even.zero fun i _ ↦ ?_
  have hm1 : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm i
  have hpow1 : ((1 : ℕ) : ℝ) ≤ (m i : ℝ) ^ r i := by
    simpa using Real.one_le_rpow hm1 (le_trans zero_le_one (hr i))
  have hfl1 : 1 ≤ ⌊(m i : ℝ) ^ r i⌋₊ := Nat.le_floor hpow1
  exact even_two.pow_of_ne_zero (by omega)

/-- Permutation invariance of `romanoffExpSet`. -/
theorem romanoffExpSet_comp_equiv {t : ℕ} (r : Fin t → ℝ) (e : Fin t ≃ Fin t) :
    romanoffExpSet (r ∘ e) = romanoffExpSet r := by
  ext a
  simp only [mem_romanoffExpSet_iff, Function.comp_apply]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m ∘ e.symm, fun i ↦ hm (e.symm i), ?_⟩
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m ∘ e, fun i ↦ hm (e i), ?_⟩
    exact (e.sum_comp fun i ↦ 2 ^ ⌊(m i : ℝ) ^ r i⌋₊).symm

/-- Permutation invariance of `romanoffRepCount`. -/
theorem romanoffRepCount_comp_equiv {t : ℕ} (r : Fin t → ℝ) (e : Fin t ≃ Fin t) (n : ℕ) :
    romanoffRepCount (r ∘ e) n = romanoffRepCount r n := by
  classical
  simp only [romanoffRepCount_def, romanoffExpSet_comp_equiv]

/-- Positive representation count implies membership in `romanoffSumset`. -/
theorem mem_romanoffSumset_of_pos_romanoffRepCount {t : ℕ} {r : Fin t → ℝ} {n : ℕ}
    (h : 0 < romanoffRepCount r n) : n ∈ romanoffSumset r := by
  classical
  rw [romanoffRepCount_def, Finset.card_pos] at h
  obtain ⟨p, hp⟩ := h
  rw [Finset.mem_filter, Nat.mem_primesLE] at hp
  exact ⟨p, n - p, hp.1.2, hp.2, Nat.add_sub_of_le hp.1.1⟩

/-- If $1 \le n \le x$ and $f_{\mathcal{A}}(n) f_{\mathcal{A}}(n + 2) \ge 1$, then
$n + 2 \in (\mathcal{R}_{\mathcal{A}} \cap (\mathcal{R}_{\mathcal{A}} + 2)) \cap
[1, \lfloor x + 2 \rfloor_+]$. -/
theorem twin_mem_Icc_of_mul_romanoffRepCount_pos {t : ℕ} {r : Fin t → ℝ} {x : ℝ}
    {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) [DecidablePred (· ∈ romanoffTwinSet r)]
    (hprod : 0 < romanoffRepCount r n * romanoffRepCount r (n + 2)) :
    n + 2 ∈ (Finset.Icc 1 ⌊x + 2⌋₊).filter fun m ↦ m ∈ romanoffTwinSet r := by
  have h1 : 0 < romanoffRepCount r n := Nat.pos_of_mul_pos_right hprod
  have h2 : 0 < romanoffRepCount r (n + 2) := Nat.pos_of_mul_pos_left hprod
  rw [Finset.mem_Icc] at hn
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, ?_⟩, mem_romanoffSumset_of_pos_romanoffRepCount h2,
    n, mem_romanoffSumset_of_pos_romanoffRepCount h1, rfl⟩
  have hx_nonneg : 0 ≤ x := by
    by_contra hx0
    push Not at hx0
    have hfl0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith : x < 1)
    omega
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_nonneg).mp hn.2
  exact Nat.le_floor (by push_cast; linarith)

/-- Lower asymptotic density positivity criterion for `romanoffTwinSet r` from a linear lower
bound on $\mathcal{R}_{\mathcal{A}, 2}(x)$ along real $x \ge X_0$. -/
theorem lowerAsymptoticDensity_romanoffTwinSet_pos_of_eventually {t : ℕ} {r : Fin t → ℝ}
    {c X₀ : ℝ} (hc : 0 < c) (hX₀ : 3 ≤ X₀)
    (hbound : ∀ x : ℝ, X₀ ≤ x →
      c * x ≤ (((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
        0 < romanoffRepCount r n * romanoffRepCount r (n + 2)).card : ℝ)) :
    0 < ProbabilityTheory.lowerAsymptoticDensity (romanoffTwinSet r) := by
  classical
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun l : ℕ ↦ ((Set.Iic l ∩ romanoffTwinSet r).ncard : ℝ) / (l : ℝ)) := by
    refine ⟨1, fun b hb ↦ ?_⟩
    obtain ⟨l, hbl, hl1⟩ :=
      ((Filter.eventually_map.mp hb).and (Filter.eventually_ge_atTop 1)).exists
    have hcard_le : ((Set.Iic l ∩ romanoffTwinSet r).ncard : ℝ) ≤ (l : ℝ) := by
      have hsub_Icc : Set.Iic l ∩ romanoffTwinSet r ⊆ ↑(Finset.Icc 1 l) := by
        intro m hm
        simp only [Finset.coe_Icc, Set.mem_Icc]
        refine ⟨?_, hm.1⟩
        by_contra hm0
        have hm_eq0 : m = 0 := by omega
        subst hm_eq0
        rcases hm.2 with ⟨⟨p, _, hp, _, hpa⟩, _⟩
        exact absurd hpa (by have := hp.pos; omega)
      have hnc := Set.ncard_le_ncard hsub_Icc (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Nat.card_Icc] at hnc
      have : l + 1 - 1 = l := by omega
      rw [this] at hnc
      exact_mod_cast hnc
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
    exact hbl.trans ((div_le_one hl_pos).mpr hcard_le)
  have hlim : c / 2 ≤ ProbabilityTheory.lowerAsymptoticDensity (romanoffTwinSet r) := by
    rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div]
    refine Filter.le_liminf_of_le hcobdd ?_
    rw [Filter.eventually_atTop]
    refine ⟨⌈X₀⌉₊ + 3, fun N hN ↦ ?_⟩
    have hN_ge : X₀ ≤ (N : ℝ) - 2 := by
      have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
      have h2 : ((⌈X₀⌉₊ + 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast at h2; linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hsub : (((Finset.Icc 1 ⌊(N : ℝ) - 2⌋₊).filter fun n ↦
        0 < romanoffRepCount r n * romanoffRepCount r (n + 2)).card : ℝ) ≤
        ((Set.Iic N ∩ romanoffTwinSet r).ncard : ℝ) := by
      have hinj : Finset.card ((Finset.Icc 1 ⌊(N : ℝ) - 2⌋₊).filter fun n ↦
          0 < romanoffRepCount r n * romanoffRepCount r (n + 2)) ≤
          ((Finset.Icc 1 N).filter fun m ↦ m ∈ romanoffTwinSet r).card := by
        refine Finset.card_le_card_of_injOn (fun n ↦ n + 2) (fun n hn ↦ ?_)
          (fun _ _ _ _ h ↦ add_right_cancel h)
        have hm := twin_mem_Icc_of_mul_romanoffRepCount_pos (Finset.mem_filter.mp hn).1
          (Finset.mem_filter.mp hn).2
        have hfl : ⌊(N : ℝ) - 2 + 2⌋₊ = N := by
          rw [sub_add_cancel, Nat.floor_natCast]
        rwa [hfl] at hm
      have hncard : ((Finset.Icc 1 N).filter fun m ↦ m ∈ romanoffTwinSet r).card ≤
          (Set.Iic N ∩ romanoffTwinSet r).ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun m hm ↦ ?_) ((Set.finite_Iic N).inter_of_left _)
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        exact ⟨hm.1.2, hm.2⟩
      exact_mod_cast hinj.trans hncard
    have hb := hbound ((N : ℝ) - 2) hN_ge
    have hN2 : (N : ℝ) / 2 ≤ (N : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (N : ℝ) := by linarith
      linarith
    calc c / 2 = c * ((N : ℝ) / 2) / (N : ℝ) := by field_simp [hN_pos.ne']
      _ ≤ c * ((N : ℝ) - 2) / (N : ℝ) := by gcongr
      _ ≤ ((Set.Iic N ∩ romanoffTwinSet r).ncard : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (hb.trans hsub) hN_pos.le
  linarith

end StructuralProperties

/-! ### 3. Upper and Lower Bounds on $\mathcal{A}(x)$ (Eq. (3.20) and Lemma 2.1) -/

section CountingBounds

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- Coordinate bound: if $2^{\lfloor m^r \rfloor} \le x$ with $x \ge 2$ and $r > 0$, then
$1 \le m \le (2 \log x / \log 2)^{1 / r}$. -/
theorem nat_le_rpow_two_mul_log_div_log_two {m : ℕ} (_hm : 1 ≤ m) {r x : ℝ}
    (hr : 0 < r) (hx : 2 ≤ x) (hpow : (2 ^ ⌊(m : ℝ) ^ r⌋₊ : ℝ) ≤ x) :
    (m : ℝ) ≤ (2 * Real.log x / Real.log 2) ^ r⁻¹ := by
  have hx_pos : 0 < x := by linarith
  have hlog2 := log_two_pos
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hlog_pow : ((⌊(m : ℝ) ^ r⌋₊ : ℝ)) * Real.log 2 ≤ Real.log x := by
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have hfl_le : (⌊(m : ℝ) ^ r⌋₊ : ℝ) ≤ Real.log x / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog_pow
  have hm_nonneg : 0 ≤ (m : ℝ) ^ r := Real.rpow_nonneg (Nat.cast_nonneg m) r
  have hmr_lt : (m : ℝ) ^ r < (⌊(m : ℝ) ^ r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmr_le : (m : ℝ) ^ r ≤ 2 * Real.log x / Real.log 2 := by
    have h1 : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
    have h2 : 2 * Real.log x / Real.log 2 = Real.log x / Real.log 2 + Real.log x / Real.log 2 := by
      ring
    linarith
  calc (m : ℝ) = ((m : ℝ) ^ r) ^ r⁻¹ := (Real.rpow_rpow_inv (Nat.cast_nonneg m) hr.ne').symm
    _ ≤ (2 * Real.log x / Real.log 2) ^ r⁻¹ :=
      Real.rpow_le_rpow hm_nonneg hmr_le (inv_nonneg.mpr hr.le)

/-- Upper bound Eq. (3.20) on $\mathcal{A}(x)$: for $t \ge 1$, $r_i > 0$, and $x \ge 2$,
$$\mathcal{A}(x) \le \left(\frac{2}{\log 2}\right)^{\sum_{i=1}^t r_i^{-1}}
  (\log x)^{\sum_{i=1}^t r_i^{-1}}.$$ -/
theorem romanoffExpCount_le_rpow_log {t : ℕ} {r : Fin t → ℝ}
    (hr : ∀ i, 0 < r i) {x : ℝ} (hx : 2 ≤ x) :
    (romanoffExpCount r x : ℝ) ≤
      (2 / Real.log 2) ^ (∑ i, (r i)⁻¹) * (Real.log x) ^ (∑ i, (r i)⁻¹) := by
  classical
  have hlog2 := log_two_pos
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hx)
  let B : Fin t → ℕ := fun i ↦ ⌊(2 * Real.log x / Real.log 2) ^ (r i)⁻¹⌋₊
  let box : Finset (Fin t → ℕ) := Fintype.piFinset fun i ↦ Finset.Icc 1 (B i)
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun a ↦ a ∈ romanoffExpSet r) ⊆
      box.image (fun m : Fin t → ℕ ↦ ∑ i, 2 ^ ⌊(m i : ℝ) ^ r i⌋₊) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rcases ha.2 with ⟨m, hm, rfl⟩
    refine Finset.mem_image.mpr
      ⟨m, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨hm i, ?_⟩, rfl⟩
    refine Nat.le_floor (nat_le_rpow_two_mul_log_div_log_two (hm i) (hr i) hx ?_)
    have hterm_le : 2 ^ ⌊(m i : ℝ) ^ r i⌋₊ ≤ ∑ j, 2 ^ ⌊(m j : ℝ) ^ r j⌋₊ :=
      Finset.single_le_sum (f := fun j ↦ 2 ^ ⌊(m j : ℝ) ^ r j⌋₊) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    have hle_fl : ((2 ^ ⌊(m i : ℝ) ^ r i⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) :=
      Nat.cast_le.mpr (hterm_le.trans ha.1.2)
    push_cast at hle_fl
    exact hle_fl.trans (Nat.floor_le (by linarith))
  have hcard : (romanoffExpCount r x : ℝ) ≤ ∏ i : Fin t, ((B i : ℝ)) := by
    rw [romanoffExpCount_def]
    have h1 : (((Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r).card : ℝ) ≤
        (box.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Fintype.card_piFinset, Nat.cast_prod] at h1
    simpa [Nat.card_Icc] using h1
  calc (romanoffExpCount r x : ℝ)
      ≤ ∏ i : Fin t, ((B i : ℝ)) := hcard
    _ ≤ ∏ i : Fin t, (2 * Real.log x / Real.log 2) ^ (r i)⁻¹ :=
      Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _)
        (fun i _ ↦ Nat.floor_le (Real.rpow_nonneg (by positivity) _))
    _ = (2 * Real.log x / Real.log 2) ^ (∑ i, (r i)⁻¹) := by
      rw [Real.rpow_sum_of_pos (by positivity)]
    _ = (2 / Real.log 2) ^ (∑ i, (r i)⁻¹) * (Real.log x) ^ (∑ i, (r i)⁻¹) := by
      rw [show 2 * Real.log x / Real.log 2 = (2 / Real.log 2) * Real.log x by ring,
        Real.mul_rpow (by positivity) hlogx_pos.le]

private lemma sum_range_two_pow : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ, mul_two]
    have ih := sum_range_two_pow n
    omega

/-- Distinct powers of $2$ determine their exponent tuple uniquely: if
$e_0 < e_1 < \dots < e_{t-1}$, then $m \mapsto \sum_{i : \text{Fin } t} 2^{e_i(m)}$ is injective
on the locus where $e(m)$ is strictly increasing. -/
private lemma sum_two_pow_injOn : ∀ {t : ℕ} {e₁ e₂ : Fin t → ℕ},
    StrictMono e₁ → StrictMono e₂ → (∑ i, 2 ^ e₁ i) = (∑ i, 2 ^ e₂ i) → e₁ = e₂
  | 0, _, _, _, _, _ => funext fun i ↦ Fin.elim0 i
  | t + 1, e₁, e₂, hm₁, hm₂, hsum => by
    have hbound : ∀ (e : Fin (t + 1) → ℕ), StrictMono e →
        ∑ i ∈ Finset.univ.erase (Fin.last t), 2 ^ e i < 2 ^ e (Fin.last t) := by
      intro e hm
      have hgeom : ∑ k ∈ Finset.range (e (Fin.last t)), 2 ^ k < 2 ^ e (Fin.last t) := by
        have := sum_range_two_pow (e (Fin.last t))
        omega
      refine lt_of_le_of_lt ?_ hgeom
      calc ∑ i ∈ Finset.univ.erase (Fin.last t), 2 ^ e i
          = ∑ k ∈ (Finset.univ.erase (Fin.last t)).image e, 2 ^ k :=
            (Finset.sum_image (fun a _ b _ h ↦ hm.injective h)).symm
        _ ≤ ∑ k ∈ Finset.range (e (Fin.last t)), 2 ^ k := by
          refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          rw [Finset.mem_range]
          exact hm (Fin.lt_last_iff_ne_last.mpr (Finset.mem_erase.mp hi).1)
    have hsplit₁ :=
      Finset.add_sum_erase Finset.univ (fun i ↦ 2 ^ e₁ i) (Finset.mem_univ (Fin.last t))
    have hsplit₂ :=
      Finset.add_sum_erase Finset.univ (fun i ↦ 2 ^ e₂ i) (Finset.mem_univ (Fin.last t))
    have hb₁ := hbound e₁ hm₁
    have hb₂ := hbound e₂ hm₂
    have hlast : e₁ (Fin.last t) = e₂ (Fin.last t) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 ^ (e₁ (Fin.last t) + 1) ≤ 2 ^ e₂ (Fin.last t) :=
          Nat.pow_le_pow_right (by decide) hlt
        rw [pow_succ, mul_two] at hpow
        omega
      · have hpow : 2 ^ (e₂ (Fin.last t) + 1) ≤ 2 ^ e₁ (Fin.last t) :=
          Nat.pow_le_pow_right (by decide) hgt
        rw [pow_succ, mul_two] at hpow
        omega
    have hrest : (∑ i ∈ Finset.univ.erase (Fin.last t), 2 ^ e₁ i) =
        (∑ i ∈ Finset.univ.erase (Fin.last t), 2 ^ e₂ i) := by
      rw [hlast] at hsplit₁
      omega
    have hcast : ∀ (e : Fin (t + 1) → ℕ),
        (∑ i ∈ Finset.univ.erase (Fin.last t), 2 ^ e i) = ∑ j : Fin t, 2 ^ e j.castSucc := by
      intro e
      have heq : ∑ i : Fin (t + 1), 2 ^ e i =
          (∑ j : Fin t, 2 ^ e j.castSucc) + 2 ^ e (Fin.last t) :=
        Fin.sum_univ_castSucc (fun i ↦ 2 ^ e i)
      have hsp := Finset.add_sum_erase Finset.univ (fun i ↦ 2 ^ e i) (Finset.mem_univ (Fin.last t))
      omega
    rw [hcast e₁, hcast e₂] at hrest
    have hcastMono : StrictMono (Fin.castSucc : Fin t → Fin (t + 1)) := fun _ _ h ↦ h
    have htail := sum_two_pow_injOn (hm₁.comp hcastMono) (hm₂.comp hcastMono) hrest
    funext i
    refine Fin.lastCases hlast (fun j ↦ congrFun htail j) i

private lemma rpow_add_one_ge_add_one {u r : ℝ} (hu : 1 ≤ u) (hr : 1 ≤ r) :
    u ^ r + 1 ≤ (u + 1) ^ r := by
  have hlt : u < u + 1 := by linarith
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ r) hlt
    (fun t ht ↦
      (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [ht.1]))).continuousWithinAt)
    (fun t ht ↦
      (Real.hasDerivAt_rpow_const
        (Or.inl (by linarith [ht.1]))).differentiableAt.differentiableWithinAt)
  have hξ_ge1 : 1 ≤ ξ := by linarith [hξ_mem.1]
  have hderiv : deriv (fun t : ℝ ↦ t ^ r) ξ = r * ξ ^ (r - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl (by linarith))).deriv
  rw [hderiv, show u + 1 - u = 1 by ring, div_one] at hξ_eq
  have hpow1 : 1 ≤ ξ ^ (r - 1) := Real.one_le_rpow hξ_ge1 (by linarith)
  nlinarith

/-- Lower bound (Ding–Li, Lemma 2.1) on $\mathcal{A}(x)$ under the standing
assumption $r_i \ge 1$ ($1 \le i \le t$): there exist $c > 0$ and $X_0 \ge 2$ such that
$$\mathcal{A}(x) \ge c (\log x)^{\sum_{i=1}^t r_i^{-1}}$$
for all $x \ge X_0$. -/
theorem romanoffExpCount_ge_rpow_log {t : ℕ} (ht : 1 ≤ t) {r : Fin t → ℝ}
    (hr : ∀ i, 1 ≤ r i) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → c * (Real.log x) ^ (∑ i, (r i)⁻¹) ≤ (romanoffExpCount r x : ℝ) := by
  classical
  have hr_pos : ∀ i, 0 < r i := fun i ↦ lt_of_lt_of_le zero_lt_one (hr i)
  have hlog2 := log_two_pos
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  let c_i : Fin t → ℝ := fun i ↦
    ((1 / r i) * (2 * (t : ℝ) + 1) ^ ((r i)⁻¹ - 1)) *
      (1 / (2 * ((t : ℝ) + 1) * Real.log 2)) ^ (r i)⁻¹ / 2
  let c : ℝ := ∏ i : Fin t, c_i i
  have hci_pos : ∀ i, 0 < c_i i := fun i ↦ by
    have hri := hr_pos i
    have hbase : 0 < 1 / (2 * ((t : ℝ) + 1) * Real.log 2) := by positivity
    exact div_pos (mul_pos (mul_pos (one_div_pos.mpr hri)
      (Real.rpow_pos_of_pos (by positivity) _)) (Real.rpow_pos_of_pos hbase _)) two_pos
  have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦ hci_pos i
  let M₀ : ℝ := Finset.univ.sup' ⟨⟨0, ht⟩, Finset.mem_univ _⟩ fun i ↦ (4 / c_i i) ^ r i
  let B₀ : ℝ := Real.exp (2 * ((t : ℝ) + 1) * Real.log 2 * max (max 2 (t : ℝ)) M₀)
  refine ⟨c, hc_pos, max 4 B₀, le_trans (by norm_num) (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx4 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have hxB₀ : B₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos (by linarith))
  have hlog_ge : 2 * ((t : ℝ) + 1) * Real.log 2 * max (max 2 (t : ℝ)) M₀ ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hxB₀
    rwa [Real.log_exp] at h1
  let Δ : ℝ := Real.log x / (2 * ((t : ℝ) + 1) * Real.log 2)
  have hΔ_ge2 : 2 ≤ Δ := by
    have h2 : 2 ≤ max (max 2 (t : ℝ)) M₀ := le_trans (le_max_left 2 _) (le_max_left _ _)
    have hden : 0 < 2 * ((t : ℝ) + 1) * Real.log 2 := by positivity
    rw [le_div_iff₀ hden]
    nlinarith
  have hΔ_pos : 0 < Δ := by linarith
  let S : Fin t → Finset ℕ := fun i ↦
    (Finset.Icc 1 ⌊(2 * Real.log x / Real.log 2) ^ (r i)⁻¹⌋₊).filter fun m ↦
      x ^ ((i.val : ℝ) / ((t : ℝ) + 1)) ≤ (2 ^ ⌊(m : ℝ) ^ r i⌋₊ : ℝ) ∧
        (2 ^ ⌊(m : ℝ) ^ r i⌋₊ : ℝ) < x ^ (((i.val : ℝ) + 1) / ((t : ℝ) + 1))
  have hS_card : ∀ i : Fin t, c_i i * (Real.log x) ^ (r i)⁻¹ ≤ ((S i).card : ℝ) := by
    intro i
    have hri := hr_pos i
    let A : ℝ := ((i.val : ℝ) / ((t : ℝ) + 1)) * (Real.log x / Real.log 2) + 1
    let B : ℝ := (((i.val : ℝ) + 1) / ((t : ℝ) + 1)) * (Real.log x / Real.log 2) - 1
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hBA : B - A = 2 * Δ - 2 := by
      dsimp [A, B, Δ]
      field_simp [ht1_pos.ne', hlog2.ne']
      ring
    have hBA_ge : Δ ≤ B - A := by linarith
    have hB_pos : 0 < B := by linarith
    have hB_le : B ≤ (2 * (t : ℝ) + 1) * Δ := by
      have hi_lt : (i.val : ℝ) + 1 ≤ (t : ℝ) := by
        have : i.val + 1 ≤ t := Nat.succ_le_of_lt i.isLt
        exact_mod_cast this
      have h1 : (((i.val : ℝ) + 1) / ((t : ℝ) + 1)) * (Real.log x / Real.log 2) =
          2 * ((i.val : ℝ) + 1) * Δ := by
        dsimp [Δ]; field_simp [ht1_pos.ne', hlog2.ne']
      have h2 : 2 * ((i.val : ℝ) + 1) * Δ ≤ 2 * (t : ℝ) * Δ := by
        nlinarith
      have hB_eq : B = 2 * ((i.val : ℝ) + 1) * Δ - 1 := by
        dsimp [B]; rw [h1]
      linarith
    let L : ℝ := A ^ (r i)⁻¹
    let U : ℝ := B ^ (r i)⁻¹
    have hL_nonneg : 0 ≤ L := Real.rpow_nonneg hA_pos.le _
    have hU_nonneg : 0 ≤ U := Real.rpow_nonneg hB_pos.le _
    have hIcc_sub : Finset.Icc (⌈L⌉₊ + 1) ⌊U⌋₊ ⊆ S i := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_ge1 : 1 ≤ m := by omega
      have hm_gt_L : L < (m : ℝ) := by
        have h1 : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
        have h2 : ((⌈L⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        push_cast at h2; linarith
      have hm_le_U : (m : ℝ) ≤ U := (Nat.le_floor_iff hU_nonneg).mp hm.2
      have hmr_gt : A < (m : ℝ) ^ r i := by
        have h1 := Real.rpow_lt_rpow hL_nonneg hm_gt_L hri
        rwa [Real.rpow_inv_rpow hA_pos.le hri.ne'] at h1
      have hmr_le : (m : ℝ) ^ r i ≤ B := by
        have h1 := Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_U hri.le
        rwa [Real.rpow_inv_rpow hB_pos.le hri.ne'] at h1
      have hfl_ge : ((i.val : ℝ) / ((t : ℝ) + 1)) * (Real.log x / Real.log 2) ≤
          (⌊(m : ℝ) ^ r i⌋₊ : ℝ) := by
        have : (m : ℝ) ^ r i < (⌊(m : ℝ) ^ r i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [A] at hmr_gt; linarith
      have hfl_lt : (⌊(m : ℝ) ^ r i⌋₊ : ℝ) <
          (((i.val : ℝ) + 1) / ((t : ℝ) + 1)) * (Real.log x / Real.log 2) := by
        have : (⌊(m : ℝ) ^ r i⌋₊ : ℝ) ≤ (m : ℝ) ^ r i :=
          Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) _)
        dsimp [B] at hmr_le; linarith
      have hpow_lo : x ^ ((i.val : ℝ) / ((t : ℝ) + 1)) ≤ (2 ^ ⌊(m : ℝ) ^ r i⌋₊ : ℝ) := by
        rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hx_pos _) (by positivity),
          Real.log_rpow hx_pos, Real.log_pow]
        have hmul : ((i.val : ℝ) / ((t : ℝ) + 1)) * (Real.log x / Real.log 2) * Real.log 2 ≤
            (⌊(m : ℝ) ^ r i⌋₊ : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hfl_ge hlog2.le
        linarith [show ((i.val : ℝ) / ((t : ℝ) + 1)) * (Real.log x / Real.log 2) * Real.log 2 =
          ((i.val : ℝ) / ((t : ℝ) + 1)) * Real.log x by field_simp [hlog2.ne']]
      have hpow_hi : (2 ^ ⌊(m : ℝ) ^ r i⌋₊ : ℝ) < x ^ (((i.val : ℝ) + 1) / ((t : ℝ) + 1)) := by
        rw [← Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hx_pos _),
          Real.log_rpow hx_pos, Real.log_pow]
        have hmul : (⌊(m : ℝ) ^ r i⌋₊ : ℝ) * Real.log 2 <
            (((i.val : ℝ) + 1) / ((t : ℝ) + 1)) * (Real.log x / Real.log 2) * Real.log 2 :=
          mul_lt_mul_of_pos_right hfl_lt hlog2
        have hcancel :
            (((i.val : ℝ) + 1) / ((t : ℝ) + 1)) * (Real.log x / Real.log 2) * Real.log 2 =
              (((i.val : ℝ) + 1) / ((t : ℝ) + 1)) * Real.log x := by
          field_simp [hlog2.ne']
        linarith
      have hi1_le1 : ((i.val : ℝ) + 1) / ((t : ℝ) + 1) ≤ 1 := by
        have hi_lt : i.val + 1 ≤ t + 1 := Nat.succ_le_succ (Nat.le_of_lt i.isLt)
        have : (i.val : ℝ) + 1 ≤ (t : ℝ) + 1 := by exact_mod_cast hi_lt
        exact (div_le_one ht1_pos).mpr this
      have hpow_le_x : (2 ^ ⌊(m : ℝ) ^ r i⌋₊ : ℝ) ≤ x :=
        le_trans hpow_hi.le (Real.rpow_le_self_of_one_le (by linarith) hi1_le1)
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hm_ge1,
        Nat.le_floor (nat_le_rpow_two_mul_log_div_log_two hm_ge1 hri (by linarith) hpow_le_x)⟩,
        hpow_lo, hpow_hi⟩
    have hUL_ge : 2 * c_i i * (Real.log x) ^ (r i)⁻¹ ≤ U - L := by
      have hΔ_rpow : Δ ^ (r i)⁻¹ =
          (1 / (2 * ((t : ℝ) + 1) * Real.log 2)) ^ (r i)⁻¹ * (Real.log x) ^ (r i)⁻¹ := by
        dsimp [Δ]
        rw [show Real.log x / (2 * ((t : ℝ) + 1) * Real.log 2) =
          (1 / (2 * ((t : ℝ) + 1) * Real.log 2)) * Real.log x by ring,
          Real.mul_rpow (by positivity) hlogx_pos.le]
      have hp_pos : 0 < (r i)⁻¹ := inv_pos.mpr hri
      have hAB_lt : A < B := by linarith
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun u : ℝ ↦ u ^ (r i)⁻¹) hAB_lt
        (fun u hu ↦
          (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hu.1]))).continuousWithinAt)
        (fun u hu ↦
          (Real.hasDerivAt_rpow_const
            (Or.inl (by linarith [hu.1]))).differentiableAt.differentiableWithinAt)
      have hξ_pos : 0 < ξ := by linarith [hξ_mem.1]
      have hderiv : deriv (fun u : ℝ ↦ u ^ (r i)⁻¹) ξ = (r i)⁻¹ * ξ ^ ((r i)⁻¹ - 1) :=
        (Real.hasDerivAt_rpow_const (Or.inl hξ_pos.ne')).deriv
      rw [hderiv, eq_div_iff (sub_ne_zero.mpr hAB_lt.ne')] at hξ_eq
      have hexp_nonpos : (r i)⁻¹ - 1 ≤ 0 := sub_nonpos.mpr ((inv_le_one₀ hri).mpr (hr i))
      have hξ_pow : ((2 * (t : ℝ) + 1) * Δ) ^ ((r i)⁻¹ - 1) ≤ ξ ^ ((r i)⁻¹ - 1) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos (le_trans hξ_mem.2.le hB_le) hexp_nonpos
      have hmul_eq : ((2 * (t : ℝ) + 1) * Δ) ^ ((r i)⁻¹ - 1) * Δ =
          (2 * (t : ℝ) + 1) ^ ((r i)⁻¹ - 1) * Δ ^ (r i)⁻¹ := by
        rw [Real.mul_rpow (by positivity) hΔ_pos.le, mul_assoc, ← Real.rpow_add_one hΔ_pos.ne']
        ring_nf
      have h2c : 2 * c_i i * (Real.log x) ^ (r i)⁻¹ =
          (r i)⁻¹ * ((2 * (t : ℝ) + 1) ^ ((r i)⁻¹ - 1) * Δ ^ (r i)⁻¹) := by
        dsimp [c_i]; rw [hΔ_rpow, one_div]; ring
      have hslope_ge : (r i)⁻¹ * ((2 * (t : ℝ) + 1) ^ ((r i)⁻¹ - 1) * Δ ^ (r i)⁻¹) ≤ U - L := by
        dsimp [U, L]
        rw [← hξ_eq, ← hmul_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hξ_pow hBA_ge hΔ_pos.le (Real.rpow_nonneg hξ_pos.le _)) hp_pos.le
      linarith
    have hUL_ge4 : 4 ≤ U - L := by
      have hsup : (4 / c_i i) ^ r i ≤ M₀ :=
        Finset.le_sup' (fun j ↦ (4 / c_i j) ^ r j) (Finset.mem_univ i)
      have hlog_ge' : (4 / c_i i) ^ r i ≤ Real.log x := by
        have hden : 0 < 2 * ((t : ℝ) + 1) * Real.log 2 := by positivity
        have hmax : (4 / c_i i) ^ r i ≤ max (max 2 (t : ℝ)) M₀ := le_trans hsup (le_max_right _ _)
        nlinarith [show 1 ≤ 2 * ((t : ℝ) + 1) * Real.log 2 by
          have : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith]
      have hpow4 : 4 / c_i i ≤ (Real.log x) ^ (r i)⁻¹ := by
        have h1 := Real.rpow_le_rpow (by positivity) hlog_ge' (inv_nonneg.mpr hri.le)
        have h2 : ((4 / c_i i) ^ r i) ^ (r i)⁻¹ = 4 / c_i i :=
          Real.rpow_rpow_inv (by positivity) hri.ne'
        rwa [h2] at h1
      have hci := hci_pos i
      have : 8 ≤ 2 * c_i i * (Real.log x) ^ (r i)⁻¹ := by
        calc (8 : ℝ) = 2 * c_i i * (4 / c_i i) := by field_simp [hci.ne']; ring
          _ ≤ 2 * c_i i * (Real.log x) ^ (r i)⁻¹ :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
      linarith
    have hcard_Icc : U - L - 2 ≤ ((Finset.Icc (⌈L⌉₊ + 1) ⌊U⌋₊).card : ℝ) := by
      rw [Nat.card_Icc]
      have hle : ⌈L⌉₊ + 1 ≤ ⌊U⌋₊ + 1 := by
        have h1 : (⌈L⌉₊ : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_nonneg
        have h2 : U - 1 < (⌊U⌋₊ : ℝ) := Nat.sub_one_lt_floor U
        have h3 : (⌈L⌉₊ : ℝ) < (⌊U⌋₊ : ℝ) := by linarith
        have h4 : ⌈L⌉₊ < ⌊U⌋₊ := by exact_mod_cast h3
        omega
      rw [Nat.cast_sub hle]
      push_cast
      have h1 : (⌈L⌉₊ : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL_nonneg).le
      have h2 : U - 1 ≤ (⌊U⌋₊ : ℝ) := (Nat.sub_one_lt_floor U).le
      linarith
    have hcard_le : ((Finset.Icc (⌈L⌉₊ + 1) ⌊U⌋₊).card : ℝ) ≤ ((S i).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hIcc_sub)
    linarith
  let box : Finset (Fin t → ℕ) := Fintype.piFinset S
  let F : (Fin t → ℕ) → ℕ := fun m ↦ ∑ i, 2 ^ ⌊(m i : ℝ) ^ r i⌋₊
  have hmaps : ∀ m ∈ box, F m ∈ (Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r := by
    intro m hm
    have hmS : ∀ i, m i ∈ S i := fun i ↦ Fintype.mem_piFinset.mp hm i
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, Nat.le_floor ?_⟩,
      ⟨m, fun i ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp (hmS i)).1).1, rfl⟩⟩
    · have h0 : ⟨0, ht⟩ ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ _
      have hpos : 1 ≤ 2 ^ ⌊(m ⟨0, ht⟩ : ℝ) ^ r ⟨0, ht⟩⌋₊ := Nat.one_le_two_pow
      exact le_trans hpos (Finset.single_le_sum (f := fun j ↦ 2 ^ ⌊(m j : ℝ) ^ r j⌋₊)
        (fun _ _ ↦ Nat.zero_le _) h0)
    · dsimp [F]; push_cast
      calc ∑ i : Fin t, (2 ^ ⌊(m i : ℝ) ^ r i⌋₊ : ℝ)
          ≤ ∑ i : Fin t, x ^ (((i.val : ℝ) + 1) / ((t : ℝ) + 1)) :=
            Finset.sum_le_sum fun i _ ↦ (Finset.mem_filter.mp (hmS i)).2.2.le
        _ ≤ ∑ _i : Fin t, x ^ ((t : ℝ) / ((t : ℝ) + 1)) :=
            Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow_of_exponent_le (by linarith)
              (div_le_div_of_nonneg_right (by exact_mod_cast i.isLt) ht1_pos.le)
        _ = (t : ℝ) * x ^ ((t : ℝ) / ((t : ℝ) + 1)) := by simp
        _ ≤ x := by
            have hxt : (t : ℝ) ^ (t + 1) ≤ x := by
              have ht_le : (t : ℝ) ≤ Real.exp (t : ℝ) :=
                le_trans (by linarith) (Real.add_one_le_exp _)
              have hpow : (t : ℝ) ^ (t + 1) ≤ Real.exp ((t : ℝ) * ((t : ℝ) + 1)) := by
                calc (t : ℝ) ^ (t + 1) ≤ (Real.exp (t : ℝ)) ^ (t + 1) :=
                      pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le _
                  _ = Real.exp (((t + 1 : ℕ) : ℝ) * (t : ℝ)) := (Real.exp_nat_mul _ _).symm
                  _ = Real.exp ((t : ℝ) * ((t : ℝ) + 1)) := by push_cast; ring_nf
              refine le_trans hpow (le_trans (Real.exp_le_exp.mpr ?_) hxB₀)
              have htmax : (t : ℝ) ≤ max (max 2 (t : ℝ)) M₀ :=
                le_trans (le_max_right 2 _) (le_max_left _ _)
              have hlog2_ge : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
              have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
              have h1 : (t : ℝ) * ((t : ℝ) + 1) ≤ (2 * Real.log 2) * (t : ℝ) * ((t : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
              have h2 : (2 * Real.log 2) * (t : ℝ) * ((t : ℝ) + 1) =
                  2 * ((t : ℝ) + 1) * Real.log 2 * (t : ℝ) := by ring
              nlinarith [mul_pos (mul_pos two_pos ht1_pos) hlog2]
            have h1 : ((t : ℝ) * x ^ ((t : ℝ) / ((t : ℝ) + 1))) ^ (t + 1) ≤ x ^ (t + 1) := by
              rw [mul_pow, ← Real.rpow_natCast (x ^ _) (t + 1), ← Real.rpow_mul hx_pos.le]
              have hexp : ((t : ℝ) / ((t : ℝ) + 1)) * ((t + 1 : ℕ) : ℝ) = (t : ℝ) := by
                push_cast; field_simp [ht1_pos.ne']
              rw [hexp, ← Real.rpow_natCast x (t + 1),
                show ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 by push_cast; ring,
                Real.rpow_add hx_pos, Real.rpow_one]
              have hmul' := mul_le_mul_of_nonneg_right hxt (Real.rpow_nonneg hx_pos.le (t : ℝ))
              linarith
            exact le_of_pow_le_pow_left₀ (by omega) hx_pos.le h1
  have hinj : Set.InjOn F (box : Set (Fin t → ℕ)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hsm : ∀ m ∈ box, StrictMono fun i : Fin t ↦ ⌊(m i : ℝ) ^ r i⌋₊ := by
      intro m hm i j hij
      have hmi := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hm i)
      have hmj := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hm j)
      have hlt_x : x ^ (((i.val : ℝ) + 1) / ((t : ℝ) + 1)) ≤ x ^ ((j.val : ℝ) / ((t : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (div_le_div_of_nonneg_right (by exact_mod_cast hij) ht1_pos.le)
      have hpow_lt : (2 ^ ⌊(m i : ℝ) ^ r i⌋₊ : ℝ) < (2 ^ ⌊(m j : ℝ) ^ r j⌋₊ : ℝ) :=
        lt_of_lt_of_le hmi.2.2 (le_trans hlt_x hmj.2.1)
      have hpow_lt' : 2 ^ ⌊(m i : ℝ) ^ r i⌋₊ < 2 ^ ⌊(m j : ℝ) ^ r j⌋₊ := by exact_mod_cast hpow_lt
      exact (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow_lt'
    have he_eq := sum_two_pow_injOn (hsm m₁ hm₁) (hsm m₂ hm₂) heq
    funext i
    have hi_eq : ⌊(m₁ i : ℝ) ^ r i⌋₊ = ⌊(m₂ i : ℝ) ^ r i⌋₊ := congrFun he_eq i
    have hm₁_ge1 : 1 ≤ m₁ i :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hm₁ i)).1).1
    have hm₂_ge1 : 1 ≤ m₂ i :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hm₂ i)).1).1
    have hmono_i : StrictMono fun n : ℕ ↦ ⌊((n + 1 : ℕ) : ℝ) ^ r i⌋₊ := by
      intro a b hab
      have ha1 : (1 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos a
      have hab_le : a + 1 + 1 ≤ b + 1 := Nat.succ_le_succ hab
      have hab1 : ((a + 1 : ℕ) : ℝ) + 1 ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast hab_le
      have hpow_ge : ((a + 1 : ℕ) : ℝ) ^ r i + 1 ≤ ((b + 1 : ℕ) : ℝ) ^ r i :=
        le_trans (rpow_add_one_ge_add_one ha1 (hr i))
          (Real.rpow_le_rpow (by positivity) hab1 (le_trans zero_le_one (hr i)))
      have hfl1 : (⌊((a + 1 : ℕ) : ℝ) ^ r i⌋₊ : ℝ) ≤ ((a + 1 : ℕ) : ℝ) ^ r i :=
        Nat.floor_le (Real.rpow_nonneg (by positivity) _)
      have hfl2 : ((b + 1 : ℕ) : ℝ) ^ r i < (⌊((b + 1 : ℕ) : ℝ) ^ r i⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      exact_mod_cast
        (by linarith : (⌊((a + 1 : ℕ) : ℝ) ^ r i⌋₊ : ℝ) < (⌊((b + 1 : ℕ) : ℝ) ^ r i⌋₊ : ℝ))
    have hi_eq' : ⌊(((m₁ i - 1) + 1 : ℕ) : ℝ) ^ r i⌋₊ = ⌊(((m₂ i - 1) + 1 : ℕ) : ℝ) ^ r i⌋₊ := by
      rwa [Nat.sub_add_cancel hm₁_ge1, Nat.sub_add_cancel hm₂_ge1]
    have h1 := hmono_i.injective hi_eq'
    omega
  have hprod_le : c * (Real.log x) ^ (∑ i, (r i)⁻¹) ≤ (box.card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod, Real.rpow_sum_of_pos hlogx_pos,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun i _ ↦ mul_nonneg (hci_pos i).le (Real.rpow_nonneg hlogx_pos.le _))
      (fun i _ ↦ hS_card i)
  have hbox_le_count : (box.card : ℝ) ≤ (romanoffExpCount r x : ℝ) := by
    rw [romanoffExpCount_def]
    exact_mod_cast Finset.card_le_card_of_injOn F hmaps hinj
  exact le_trans hprod_le hbox_le_count

/-- Counterexample showing $t \ge 1$ is required in Lemma 2.1 (`Ding-Li.tex:252-258`): at $t = 0$,
$\mathcal{A} = \{0\}$ so $\mathcal{A}(x) = 0$ for all $x$, whereas $(\log x)^0 = 1$. -/
theorem not_romanoffExpCount_ge_rpow_log_of_zero :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        c * (Real.log x) ^ (∑ i : Fin 0, (Fin.elim0 i : ℝ)⁻¹) ≤
          (romanoffExpCount (Fin.elim0 : Fin 0 → ℝ) x : ℝ) := by
  classical
  rintro ⟨c, hc, X₀, hX₀, hbound⟩
  have h0 : romanoffExpCount (Fin.elim0 : Fin 0 → ℝ) X₀ = 0 := by
    rw [romanoffExpCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hmem
    rw [Finset.mem_Icc] at ha
    rcases mem_romanoffExpSet_iff.mp hmem with ⟨m, _, hsum⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    omega
  have h1 := hbound X₀ le_rfl
  rw [h0, Nat.cast_zero, Finset.univ_eq_empty, Finset.sum_empty, Real.rpow_zero, mul_one] at h1
  linarith

/-- Counterexample showing $r_i \ge 1$ is required in Lemma 2.1 (`Ding-Li.tex:252-258`): for
$t = 1$ and $r_1 = 1/2 > 0$, $\mathcal{A} = \{2^e : e \ge 1\}$ has $\mathcal{A}(x) \le
\log x / \log 2 = o((\log x)^2)$ as $x \to \infty$. -/
theorem not_romanoffExpCount_ge_rpow_log_half :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        c * (Real.log x) ^ (∑ _i : Fin 1, ((1 / 2 : ℝ))⁻¹) ≤
          (romanoffExpCount (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) x : ℝ) := by
  classical
  rintro ⟨c, hc, X₀, _, hbound⟩
  let r : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hlog2 := log_two_pos
  let x : ℝ := max (max X₀ 2) (Real.exp (2 / (c * Real.log 2)))
  have hx_X₀ : X₀ ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx_2 : 2 ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx_exp : Real.exp (2 / (c * Real.log 2)) ≤ x := le_max_right _ _
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log two_pos hx_2)
  have hlogx_ge : 2 / (c * Real.log 2) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at h1
  have hcard_le : (romanoffExpCount r x : ℝ) ≤ Real.log x / Real.log 2 := by
    rw [romanoffExpCount_def]
    let E := Finset.Icc 1 ⌊Real.log x / Real.log 2⌋₊
    have hsub : ((Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r) ⊆
        E.image (fun e : ℕ ↦ 2 ^ e) := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rcases mem_romanoffExpSet_iff.mp ha.2 with ⟨m, hm1, ha_eq⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at ha_eq
      set e : ℕ := ⌊(m 0 : ℝ) ^ (1 / 2 : ℝ)⌋₊
      have hm_ge1 : (1 : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast hm1 0
      have he_ge1 : 1 ≤ e :=
        Nat.le_floor (by exact_mod_cast Real.one_le_rpow hm_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 2))
      have ha_le_x : (2 ^ e : ℝ) ≤ x := by
        have h1 : (a : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast ha.1.2
        have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
        have h3 : (a : ℝ) = (2 ^ e : ℝ) := by exact_mod_cast ha_eq
        linarith
      have he_le : e ≤ ⌊Real.log x / Real.log 2⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hlog2, ← Real.log_pow]
        exact Real.log_le_log (by positivity) ha_le_x
      exact Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ⟨he_ge1, he_le⟩, ha_eq.symm⟩
    have h1 : ((Finset.Icc 1 ⌊x⌋₊).filter fun a ↦ a ∈ romanoffExpSet r).card ≤ E.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : (E.card : ℝ) ≤ Real.log x / Real.log 2 := by
      have h3 : E.card = ⌊Real.log x / Real.log 2⌋₊ := by simp [E]
      rw [h3]
      exact Nat.floor_le (div_nonneg hlogx_pos.le hlog2.le)
    exact (Nat.cast_le.mpr h1).trans h2
  have hsum_eq : (∑ _i : Fin 1, ((1 / 2 : ℝ))⁻¹) = 2 := by norm_num
  have hbd := hbound x hx_X₀
  change c * (Real.log x) ^ (∑ _i : Fin 1, ((1 / 2 : ℝ))⁻¹) ≤ (romanoffExpCount r x : ℝ) at hbd
  rw [hsum_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hbd
  have hlt : Real.log x / Real.log 2 < c * (Real.log x) ^ 2 := by
    have hmul : 2 / Real.log 2 ≤ c * Real.log x := by
      rw [div_le_iff₀ hlog2]
      calc 2 = (2 / (c * Real.log 2)) * (c * Real.log 2) := by
            field_simp [hc.ne', hlog2.ne']
        _ ≤ Real.log x * (c * Real.log 2) :=
            mul_le_mul_of_nonneg_right hlogx_ge (by positivity)
        _ = c * Real.log x * Real.log 2 := by ring
    have hpos_div : 0 < Real.log x / Real.log 2 := div_pos hlogx_pos hlog2
    nlinarith [show (Real.log x) ^ 2 = Real.log x * Real.log x by ring,
      show (2 / Real.log 2) * Real.log x = 2 * (Real.log x / Real.log 2) by ring]
  linarith

end CountingBounds

end Papers.arxiv_2606_06118
