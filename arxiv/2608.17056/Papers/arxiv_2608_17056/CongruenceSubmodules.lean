module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trajano Pires da Nóbrega Neto, Antonio
   Aparecido de Andrade, Jéfferson Luiz Rocha Bastos, Robson Ricardo de Araujo, José Carmelo
   Interlando, "Algebraic Lattices Arising from Congruence Submodules in Subfields of $p$-th
   Cyclotomic Fields", arXiv:2608.17056 (v1), https://arxiv.org/abs/2608.17056v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_17056.VandermondeOrthogonality

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Trace-Form Divisibility and Center-Density Lower Bounds on Congruence Submodules

This module formalizes Subsection 5.1 of *Algebraic Lattices Arising
from Congruence Submodules in Subfields of $p$-th Cyclotomic Fields* (`arXiv:2608.17056v1`) and
the odd-quotient parity step from Subsection 5.3 under standard Lean axioms: mod-$p$ membership
in $W^\perp$, divisibility of `traceFormVec` modulo $p^2$ and $2 p^2$, resulting lower bounds on
`traceFormMin`, and the center-density bounds in Equation (11)
(`first-paper_versao_17_ago.tex:283`) on $\sigma(\mathcal{M}_p)$ and Equation (9)
(`first-paper_versao_17_ago.tex:272`, repaired on $\sigma(\tilde{\mathcal{M}}_p)$).

## Main declarations

- `Papers.arxiv_2608_17056.intCast_mem_orthCompMod_subspaceW_iff`,
  `Papers.arxiv_2608_17056.mem_orthCompMod_subspaceW_of_mem_vecSubmoduleMp`,
  `Papers.arxiv_2608_17056.dvd_sum_of_mem_vecSubmoduleMp`,
  `Papers.arxiv_2608_17056.sq_dvd_sq_sum_of_mem_vecSubmoduleMp`,
  `Papers.arxiv_2608_17056.dvd_sum_sq_of_mem_vecSubmoduleMp`,
  `Papers.arxiv_2608_17056.sq_dvd_traceFormVec_of_mem_vecSubmoduleMp`,
  `Papers.arxiv_2608_17056.even_sum_sq_iff_even_sum`,
  `Papers.arxiv_2608_17056.two_dvd_sum_sq_of_two_dvd_sum`,
  `Papers.arxiv_2608_17056.two_dvd_traceFormVec_of_two_dvd_sum`,
  `Papers.arxiv_2608_17056.two_mul_sq_dvd_traceFormVec_of_mem_vecSubmoduleMtilde`,
  `Papers.arxiv_2608_17056.two_dvd_traceFormVec_of_odd_quot`,
  `Papers.arxiv_2608_17056.two_mul_sq_dvd_traceFormVec_of_mem_vecSubmoduleMp_of_odd_quot`.
- `Papers.arxiv_2608_17056.sq_dvd_trace_mul_conj_of_mem_submoduleMp`,
  `Papers.arxiv_2608_17056.sq_le_traceFormMin_submoduleMp`,
  `Papers.arxiv_2608_17056.le_centerDensity_submoduleMp`,
  `Papers.arxiv_2608_17056.le_centerDensity_submoduleMp_even`,
  `Papers.arxiv_2608_17056.two_mul_sq_le_traceFormMin_submoduleMtilde`,
  `Papers.arxiv_2608_17056.le_centerDensity_submoduleMtilde`,
  `Papers.arxiv_2608_17056.le_centerDensity_submoduleMtilde_odd`,
  `Papers.arxiv_2608_17056.two_mul_sq_le_traceFormMin_submoduleMp_of_odd_quot`,
  `Papers.arxiv_2608_17056.le_centerDensity_submoduleMp_of_odd_quot`,
  `Papers.arxiv_2608_17056.centerDensity_submoduleMp_lt_two_mul_sq_bound_at_seven`,
  `Papers.arxiv_2608_17056.counterexample_eq_two_prime_two`.

## Source correspondence

Corresponds to Subsection 5.1 (`first-paper_versao_17_ago.tex:256-285`) and the odd-$(p-1)/s$
parity step (Subsection 5.3, `first-paper_versao_17_ago.tex:422-423`) of
`first-paper_versao_17_ago.tex` (`arXiv:2608.17056v1`).

## Formalization Notes

Equation (9) (`first-paper_versao_17_ago.tex:272`) writes $\delta(\sigma(\mathcal{M}_p))$ instead
of $\delta(\sigma(\tilde{\mathcal{M}}_p))$ after assuming $\sum_{i=0}^{s-1} a_i \equiv 0 \pmod{2}$,
and combines $p^2 \mid \mathrm{Tr}$ with $2 \mid \mathrm{Tr}$ into $2 p^2 \mid \mathrm{Tr}$
(which requires $p \ne 2$). `centerDensity_submoduleMp_lt_two_mul_sq_bound_at_seven` certifies
failure on $\mathcal{M}_7$ for $K = \mathbb{Q}(\zeta_7 + \zeta_7^{-1})$ ($s = 3$),
`counterexample_eq_two_prime_two` certifies failure on $\tilde{\mathcal{M}}_2$ at $p = 2, s = 1$,
and `le_centerDensity_submoduleMtilde` proves the repaired bound on $\tilde{\mathcal{M}}_p$ for odd
primes $p \ne 2$.
-/

public section

open Algebra IntermediateField IsCyclotomicExtension Module NumberField

namespace Papers.arxiv_2608_17056

section ModPOrthogonality

/-- Reduction modulo $p$ of $\mathbf{x} \in \mathbb{Z}^s$ belongs to $W^\perp$ if and only if
$\mathbf{x} \in \mathrm{vecSubmoduleMp}(p, s, \alpha)$. -/
theorem intCast_mem_orthCompMod_subspaceW_iff {p s : ℕ} {α : ℤ} {x : Fin s → ℤ} :
    (fun k ↦ (x k : ZMod p)) ∈ orthCompMod (subspaceW p s α) ↔ x ∈ vecSubmoduleMp p s α := by
  rw [mem_orthCompMod_subspaceW_iff, mem_vecSubmoduleMp_iff]
  exact forall₂_congr fun _ _ ↦ by
    rw [← mem_dotModSubmodule_iff, mem_dotModSubmodule_iff_zmod, intCast_muVec]

/-- Every $\mathbf{x} \in \mathrm{vecSubmoduleMp}(p, s, \alpha)$ reduces modulo $p$ into
$W^\perp$. -/
theorem mem_orthCompMod_subspaceW_of_mem_vecSubmoduleMp {p s : ℕ} {α : ℤ} {x : Fin s → ℤ}
    (hx : x ∈ vecSubmoduleMp p s α) :
    (fun k ↦ (x k : ZMod p)) ∈ orthCompMod (subspaceW p s α) :=
  intCast_mem_orthCompMod_subspaceW_iff.mpr hx

/-- When $0 < s$, $s \mid p - 1$, and $\overline{\alpha}$ is a primitive $s$-th root of unity in
$\mathbb{F}_p$, every $\mathbf{x} \in \mathrm{vecSubmoduleMp}(p, s, \alpha)$ reduces into $W$. -/
theorem mem_subspaceW_of_mem_vecSubmoduleMp {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s)
    (hs_dvd : s ∣ p - 1) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) {x : Fin s → ℤ}
    (hx : x ∈ vecSubmoduleMp p s α) : (fun k ↦ (x k : ZMod p)) ∈ subspaceW p s α :=
  orthCompMod_subspaceW_le_subspaceW hs_pos hs_dvd hα
    (mem_orthCompMod_subspaceW_of_mem_vecSubmoduleMp hx)

/-- For $0 < s$, every $\mathbf{x} \in \mathrm{vecSubmoduleMp}(p, s, \alpha)$ has coordinate sum
divisible by $p$. -/
theorem dvd_sum_of_mem_vecSubmoduleMp {p s : ℕ} (hs_pos : 0 < s) {α : ℤ} {x : Fin s → ℤ}
    (hx : x ∈ vecSubmoduleMp p s α) : (p : ℤ) ∣ ∑ k : Fin s, x k := by
  have h0 := (mem_vecSubmoduleMp_iff.mp hx) ⟨0, hs_pos⟩ (Nat.zero_le (s / 2))
  rw [muVec_zero_idx hs_pos α] at h0; simpa [dotProduct] using h0

/-- For $0 < s$ and $\mathbf{x} \in \mathrm{vecSubmoduleMp}(p, s, \alpha)$,
$p^2 \mid (\sum_{k=0}^{s-1} x_k)^2$. -/
theorem sq_dvd_sq_sum_of_mem_vecSubmoduleMp {p s : ℕ} (hs_pos : 0 < s) {α : ℤ} {x : Fin s → ℤ}
    (hx : x ∈ vecSubmoduleMp p s α) : (p : ℤ) ^ 2 ∣ (∑ k : Fin s, x k) ^ 2 :=
  pow_dvd_pow_of_dvd (dvd_sum_of_mem_vecSubmoduleMp hs_pos hx) 2

/-- Self-orthogonality of $W^\perp \le W$ gives $p \mid \sum_{k=0}^{s-1} x_k^2$ for
$\mathbf{x} \in \mathrm{vecSubmoduleMp}(p, s, \alpha)$. -/
theorem dvd_sum_sq_of_mem_vecSubmoduleMp {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s)
    (hs_dvd : s ∣ p - 1) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) {x : Fin s → ℤ}
    (hx : x ∈ vecSubmoduleMp p s α) : (p : ℤ) ∣ ∑ k : Fin s, x k ^ 2 := by
  have hself := dotProduct_self_eq_zero_of_mem_orthCompMod_subspaceW hs_pos hs_dvd hα
    (mem_orthCompMod_subspaceW_of_mem_vecSubmoduleMp hx)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((∑ k : Fin s, x k ^ 2 : ℤ) : ZMod p) =
      (fun k ↦ (x k : ZMod p)) ⬝ᵥ (fun k ↦ (x k : ZMod p)) := by simp [dotProduct, sq]
  rw [hcast, hself]

/-- For $\mathbf{x} \in \mathrm{vecSubmoduleMp}(p, s, \alpha)$,
$p^2 \mid p \sum_{k=0}^{s-1} x_k^2$. -/
theorem sq_dvd_mul_sum_sq_of_mem_vecSubmoduleMp {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s)
    (hs_dvd : s ∣ p - 1) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) {x : Fin s → ℤ}
    (hx : x ∈ vecSubmoduleMp p s α) : (p : ℤ) ^ 2 ∣ (p : ℤ) * ∑ k : Fin s, x k ^ 2 := by
  rw [sq]; exact mul_dvd_mul_left (p : ℤ) (dvd_sum_sq_of_mem_vecSubmoduleMp hs_pos hs_dvd hα hx)

end ModPOrthogonality

section TraceFormDivisibility

private lemma two_dvd_sq_sub_self (a : ℤ) : (2 : ℤ) ∣ a ^ 2 - a := by
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m ^ 2 - m, by ring⟩
  · exact ⟨2 * m ^ 2 + m, by ring⟩

private lemma two_dvd_sum_sq_sub_sum {s : ℕ} (x : Fin s → ℤ) :
    (2 : ℤ) ∣ (∑ k : Fin s, x k ^ 2) - ∑ k : Fin s, x k := by
  rw [← Finset.sum_sub_distrib]; exact Finset.dvd_sum fun k _ ↦ two_dvd_sq_sub_self (x k)

private lemma isCoprime_two_prime_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsCoprime (2 : ℤ) ((p : ℤ) ^ 2) := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact IsCoprime.pow_right ⟨-(m : ℤ), 1, by push_cast [hm]; ring⟩

/-- For $\mathbf{x} \in \mathrm{vecSubmoduleMp}(p, s, \alpha)$, $p^2 \mid \phi(\mathbf{x})$. -/
theorem sq_dvd_traceFormVec_of_mem_vecSubmoduleMp {p s : ℕ} [Fact p.Prime] (hs_pos : 0 < s)
    (hs_dvd : s ∣ p - 1) {α : ℤ} (hα : IsPrimitiveRoot (α : ZMod p) s) {x : Fin s → ℤ}
    (hx : x ∈ vecSubmoduleMp p s α) : (p : ℤ) ^ 2 ∣ traceFormVec p s x := by
  rw [traceFormVec_def]
  exact dvd_sub (sq_dvd_mul_sum_sq_of_mem_vecSubmoduleMp hs_pos hs_dvd hα hx)
    (dvd_mul_of_dvd_right (sq_dvd_sq_sum_of_mem_vecSubmoduleMp hs_pos hx) _)

/-- $\sum_{k=0}^{s-1} x_k^2$ is even if and only if $\sum_{k=0}^{s-1} x_k$ is even. -/
theorem even_sum_sq_iff_even_sum {s : ℕ} (x : Fin s → ℤ) :
    Even (∑ k : Fin s, x k ^ 2) ↔ Even (∑ k : Fin s, x k) := by
  rw [even_iff_two_dvd, even_iff_two_dvd]
  have hdvd := two_dvd_sum_sq_sub_sum x
  exact ⟨fun hsq ↦ by simpa using dvd_sub hsq hdvd, fun hsum ↦ by simpa using dvd_add hdvd hsum⟩

/-- If $2 \mid \sum_{k=0}^{s-1} x_k$, then $2 \mid \sum_{k=0}^{s-1} x_k^2$. -/
theorem two_dvd_sum_sq_of_two_dvd_sum {s : ℕ} {x : Fin s → ℤ}
    (h2 : (2 : ℤ) ∣ ∑ k : Fin s, x k) : (2 : ℤ) ∣ ∑ k : Fin s, x k ^ 2 := by
  rw [← even_iff_two_dvd] at h2 ⊢; exact (even_sum_sq_iff_even_sum x).mpr h2

/-- If $2 \mid \sum_{k=0}^{s-1} x_k$, then $2 \mid \phi(\mathbf{x})$ for `traceFormVec p s x`. -/
theorem two_dvd_traceFormVec_of_two_dvd_sum {p s : ℕ} {x : Fin s → ℤ}
    (h2 : (2 : ℤ) ∣ ∑ k : Fin s, x k) : (2 : ℤ) ∣ traceFormVec p s x := by
  rw [traceFormVec_def]
  exact dvd_sub (dvd_mul_of_dvd_right (two_dvd_sum_sq_of_two_dvd_sum h2) _)
    (dvd_mul_of_dvd_right (dvd_pow h2 (by decide)) _)

/-- For $p \ne 2$ and $\mathbf{x} \in \mathrm{vecSubmoduleMtilde}(p, s, \alpha)$,
$2 p^2 \mid \phi(\mathbf{x})$. -/
theorem two_mul_sq_dvd_traceFormVec_of_mem_vecSubmoduleMtilde {p s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hs_pos : 0 < s) (hs_dvd : s ∣ p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) s) {x : Fin s → ℤ}
    (hx : x ∈ vecSubmoduleMtilde p s α) : 2 * (p : ℤ) ^ 2 ∣ traceFormVec p s x := by
  obtain ⟨hxM, h2⟩ := mem_vecSubmoduleMtilde_iff.mp hx
  exact (isCoprime_two_prime_sq hp2).mul_dvd (two_dvd_traceFormVec_of_two_dvd_sum h2)
    (sq_dvd_traceFormVec_of_mem_vecSubmoduleMp hs_pos hs_dvd hα hxM)

/-- For $p \ne 2$ with $(p - 1) / s$ odd, $2 \mid \phi(\mathbf{x})$ for every
$\mathbf{x} \in \mathbb{Z}^s$. -/
theorem two_dvd_traceFormVec_of_odd_quot {p s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hodd : Odd ((p - 1) / s)) (x : Fin s → ℤ) : (2 : ℤ) ∣ traceFormVec p s x := by
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨q, hq⟩ := hodd
  obtain ⟨d, hd⟩ : (2 : ℤ) ∣ (∑ k : Fin s, x k ^ 2) - (∑ k : Fin s, x k) ^ 2 := by
    simpa [sub_sub_sub_cancel_right] using
      dvd_sub (two_dvd_sum_sq_sub_sum x) (two_dvd_sq_sub_self (∑ k : Fin s, x k))
  rw [traceFormVec_def]
  refine ⟨(m : ℤ) * (∑ i : Fin s, x i ^ 2) - (q : ℤ) * (∑ i : Fin s, x i) ^ 2 + d, ?_⟩
  have hpZ : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  have hqZ : (((p - 1) / s : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by exact_mod_cast hq
  rw [hpZ, hqZ]; linarith

/-- When $p \ne 2$, $(p - 1) / s$ is odd, and
$\mathbf{x} \in \mathrm{vecSubmoduleMp}(p, s, \alpha)$, $2 p^2 \mid \phi(\mathbf{x})$. -/
theorem two_mul_sq_dvd_traceFormVec_of_mem_vecSubmoduleMp_of_odd_quot {p s : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hs_pos : 0 < s) (hs_dvd : s ∣ p - 1) (hodd : Odd ((p - 1) / s)) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) s) {x : Fin s → ℤ}
    (hx : x ∈ vecSubmoduleMp p s α) : 2 * (p : ℤ) ^ 2 ∣ traceFormVec p s x :=
  (isCoprime_two_prime_sq hp2).mul_dvd (two_dvd_traceFormVec_of_odd_quot hp2 hodd x)
    (sq_dvd_traceFormVec_of_mem_vecSubmoduleMp hs_pos hs_dvd hα hx)

end TraceFormDivisibility

private lemma isPrimitiveRoot_two_zmod_seven : IsPrimitiveRoot ((2 : ℤ) : ZMod 7) 3 := by
  refine IsPrimitiveRoot.mk_of_lt ((2 : ℤ) : ZMod 7) (by decide) (by decide) fun l hl0 hl3 ↦ ?_
  interval_cases l <;> decide

private lemma finrank_subfield_pos {L : Type*} [Field L] [NumberField L]
    (K : IntermediateField ℚ L) : 0 < Module.finrank ℚ K := by
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  exact Module.finrank_pos

section SubmoduleTraceAndDensityBounds

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

include hL

private lemma dvd_trace_mul_conj_of_dvd_traceFormVec (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {m : ℤ} {x : 𝓞 K}
    (hdvd : m ∣ traceFormVec p (Module.finrank ℚ K) ((coordIso K hζ u hu).symm x)) :
    ∃ k : ℤ, Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) = ((k * m : ℤ) : ℚ) := by
  obtain ⟨k, hk⟩ := hdvd
  have htr := traceFormVec_eq_trace_mul_conj K hζ u hu ((coordIso K hζ u hu).symm x)
  rw [(coordIso K hζ u hu).apply_symm_apply x] at htr
  exact ⟨k, by rw [← htr, hk, mul_comm]⟩

private lemma intCast_le_traceFormMin_of_dvd (K : IntermediateField ℚ L)
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {m : ℤ} (hm : 0 < m)
    (hdvd : ∀ x ∈ M, m ∣ traceFormVec p (Module.finrank ℚ K) ((coordIso K hζ u hu).symm x)) :
    (m : ℝ) ≤ traceFormMin p K M := by
  rw [le_traceFormMin_iff p K M]
  intro x hxM hx0
  let a := (coordIso K hζ u hu).symm x
  have ha0 : a ≠ 0 := fun h0 ↦ hx0 <| by
    rw [← (coordIso K hζ u hu).apply_symm_apply x]; change coordIso K hζ u hu a = 0
    rw [h0, map_zero]
  have hpos : 0 < traceFormVec p (Module.finrank ℚ K) a := traceFormVec_pos (p := p) K ha0
  obtain ⟨k, hk⟩ := hdvd x hxM
  have hk_pos : 0 < k := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hm.le hle]
  have hm_le : m ≤ traceFormVec p (Module.finrank ℚ K) a := by rw [hk]; nlinarith
  have htr := traceFormVec_eq_trace_mul_conj K hζ u hu a
  dsimp only [a] at htr; rw [(coordIso K hζ u hu).apply_symm_apply x] at htr
  have htrR : (Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) : ℝ) =
      (traceFormVec p (Module.finrank ℚ K) a : ℝ) := by exact_mod_cast htr.symm
  rw [htrR]; exact_mod_cast hm_le

/-- For $x \in \mathcal{M}_p$, $\mathrm{Tr}_{K/\mathbb{Q}}(x \overline{x})$ is an integer
multiple of $p^2$. -/
theorem sq_dvd_trace_mul_conj_of_mem_submoduleMp (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) {x : 𝓞 K}
    (hx : x ∈ submoduleMp K hζ u hu α) :
    ∃ k : ℤ, Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) =
      ((k * (p : ℤ) ^ 2 : ℤ) : ℚ) :=
  dvd_trace_mul_conj_of_dvd_traceFormVec K hζ u hu <|
    sq_dvd_traceFormVec_of_mem_vecSubmoduleMp (finrank_subfield_pos K) (finrank_subfield_dvd K)
      hα ((mem_submoduleMp_iff K hζ u hu α).mp hx)

/-- Lower bound $p^2 \le \mathrm{traceFormMin}(p, K, \mathcal{M}_p)$ over $\mathcal{M}_p$. -/
theorem sq_le_traceFormMin_submoduleMp (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    (p : ℝ) ^ 2 ≤ traceFormMin p K (submoduleMp K hζ u hu α) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) 2
  simpa using intCast_le_traceFormMin_of_dvd K (submoduleMp K hζ u hu α) hζ u hu hp_pos
    fun x hx ↦ sq_dvd_traceFormVec_of_mem_vecSubmoduleMp (finrank_subfield_pos K)
      (finrank_subfield_dvd K) hα ((mem_submoduleMp_iff K hζ u hu α).mp hx)

/-- Lower bound on the center density of $\sigma(\mathcal{M}_p)$ in terms of
$[\mathcal{O}_K : \mathcal{M}_p]$. -/
theorem le_centerDensity_submoduleMp (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    ((p : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
          ((submoduleMp K hζ u hu α).cardQuot : ℝ)) ≤
      ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ u hu α)) :=
  le_centerDensity_canonicalLattice p K (submoduleMp K hζ u hu α) (sq_nonneg _)
    ((le_traceFormMin_iff p K (submoduleMp K hζ u hu α)).mp
      (sq_le_traceFormMin_submoduleMp K hζ u hu hα))

/-- Even-degree specialization of the center-density lower bound on $\sigma(\mathcal{M}_p)$. -/
theorem le_centerDensity_submoduleMp_even (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K))
    (_heven : Even (Module.finrank ℚ K)) :
    ((p : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
          ((submoduleMp K hζ u hu α).cardQuot : ℝ)) ≤
      ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ u hu α)) :=
  le_centerDensity_submoduleMp K hζ u hu hα

/-- For $p \ne 2$ and $x \in \tilde{\mathcal{M}}_p$, $\mathrm{Tr}_{K/\mathbb{Q}}(x \overline{x})$
is an integer multiple of $2 p^2$. -/
theorem two_mul_sq_dvd_trace_mul_conj_of_mem_submoduleMtilde (K : IntermediateField ℚ L)
    (hp2 : p ≠ 2) {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) {x : 𝓞 K}
    (hx : x ∈ submoduleMtilde K hζ u hu α) :
    ∃ k : ℤ, Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) =
      ((k * (2 * (p : ℤ) ^ 2) : ℤ) : ℚ) := by
  obtain ⟨hxMp, h2⟩ := (mem_submoduleMtilde_iff K hζ u hu α).mp hx
  exact dvd_trace_mul_conj_of_dvd_traceFormVec K hζ u hu
    (two_mul_sq_dvd_traceFormVec_of_mem_vecSubmoduleMtilde hp2 (finrank_subfield_pos K)
      (finrank_subfield_dvd K) hα
      (mem_vecSubmoduleMtilde_iff.mpr ⟨(mem_submoduleMp_iff K hζ u hu α).mp hxMp, h2⟩))

/-- For $p \ne 2$, $2 p^2 \le \mathrm{traceFormMin}(p, K, \tilde{\mathcal{M}}_p)$. -/
theorem two_mul_sq_le_traceFormMin_submoduleMtilde (K : IntermediateField ℚ L) (hp2 : p ≠ 2)
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    2 * (p : ℝ) ^ 2 ≤ traceFormMin p K (submoduleMtilde K hζ u hu α) := by
  have hp_pos : (0 : ℤ) < 2 * (p : ℤ) ^ 2 := by
    have : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos; positivity
  simpa using intCast_le_traceFormMin_of_dvd K (submoduleMtilde K hζ u hu α) hζ u hu hp_pos
    fun x hx ↦ by
      obtain ⟨hxMp, h2⟩ := (mem_submoduleMtilde_iff K hζ u hu α).mp hx
      exact two_mul_sq_dvd_traceFormVec_of_mem_vecSubmoduleMtilde hp2 (finrank_subfield_pos K)
        (finrank_subfield_dvd K) hα
        (mem_vecSubmoduleMtilde_iff.mpr ⟨(mem_submoduleMp_iff K hζ u hu α).mp hxMp, h2⟩)

/-- For $p \ne 2$, lower bound on the center density of $\sigma(\tilde{\mathcal{M}}_p)$ in terms
of $[\mathcal{O}_K : \tilde{\mathcal{M}}_p]$. -/
theorem le_centerDensity_submoduleMtilde (K : IntermediateField ℚ L) (hp2 : p ≠ 2) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    (2 * (p : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
          ((submoduleMtilde K hζ u hu α).cardQuot : ℝ)) ≤
      ZLattice.centerDensity (canonicalLattice K (submoduleMtilde K hζ u hu α)) :=
  le_centerDensity_canonicalLattice p K (submoduleMtilde K hζ u hu α) (by positivity)
    ((le_traceFormMin_iff p K (submoduleMtilde K hζ u hu α)).mp
      (two_mul_sq_le_traceFormMin_submoduleMtilde K hp2 hζ u hu hα))

/-- Odd-degree specialization of the center-density lower bound on
$\sigma(\tilde{\mathcal{M}}_p)$ for $p \ne 2$. -/
theorem le_centerDensity_submoduleMtilde_odd (K : IntermediateField ℚ L) (hp2 : p ≠ 2) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K))
    (_hodd : Odd (Module.finrank ℚ K)) :
    (2 * (p : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
          ((submoduleMtilde K hζ u hu α).cardQuot : ℝ)) ≤
      ZLattice.centerDensity (canonicalLattice K (submoduleMtilde K hζ u hu α)) :=
  le_centerDensity_submoduleMtilde K hp2 hζ u hu hα

/-- When $p \ne 2$ and $(p - 1) / [K : \mathbb{Q}]$ is odd,
$2 p^2 \le \mathrm{traceFormMin}(p, K, \mathcal{M}_p)$. -/
theorem two_mul_sq_le_traceFormMin_submoduleMp_of_odd_quot (K : IntermediateField ℚ L)
    (hp2 : p ≠ 2) (hodd : Odd ((p - 1) / Module.finrank ℚ K)) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    2 * (p : ℝ) ^ 2 ≤ traceFormMin p K (submoduleMp K hζ u hu α) := by
  have hp_pos : (0 : ℤ) < 2 * (p : ℤ) ^ 2 := by
    have : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos; positivity
  simpa using intCast_le_traceFormMin_of_dvd K (submoduleMp K hζ u hu α) hζ u hu hp_pos
    fun x hx ↦ two_mul_sq_dvd_traceFormVec_of_mem_vecSubmoduleMp_of_odd_quot hp2
      (finrank_subfield_pos K) (finrank_subfield_dvd K) hodd hα
      ((mem_submoduleMp_iff K hζ u hu α).mp hx)

/-- When $p \ne 2$ and $(p - 1) / [K : \mathbb{Q}]$ is odd, the center density of
$\sigma(\mathcal{M}_p)$ is bounded below using the $2 p^2$ trace-form minimum. -/
theorem le_centerDensity_submoduleMp_of_odd_quot (K : IntermediateField ℚ L) (hp2 : p ≠ 2)
    (hodd : Odd ((p - 1) / Module.finrank ℚ K)) {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    (2 * (p : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
          ((submoduleMp K hζ u hu α).cardQuot : ℝ)) ≤
      ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ u hu α)) :=
  le_centerDensity_canonicalLattice p K (submoduleMp K hζ u hu α) (by positivity)
    ((le_traceFormMin_iff p K (submoduleMp K hζ u hu α)).mp
      (two_mul_sq_le_traceFormMin_submoduleMp_of_odd_quot K hp2 hodd hζ u hu hα))

/-- Genuine-carrier counterexample at $p = 7$, $s = 3$ (instantiated by
$K = \mathbb{Q}(\zeta_7 + \zeta_7^{-1}) \subseteq \mathbb{Q}(\zeta_7)$ via
`finrank_maxRealCyclotomicSubfield`): on $\mathcal{M}_7$ without the even-coordinate-sum
condition, `traceFormMin` equals $49 = 7^2 < 2 \cdot 7^2$, so the $2 p^2$ center-density bound
fails on $\sigma(\mathcal{M}_7)$ and requires passing to $\tilde{\mathcal{M}}_7$. -/
theorem centerDensity_submoduleMp_lt_two_mul_sq_bound_at_seven (hp7 : p = 7)
    (K : IntermediateField ℚ L) (hs3 : Module.finrank ℚ K = 3) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1) :
    Odd (Module.finrank ℚ K) ∧
      IsPrimitiveRoot ((2 : ℤ) : ZMod p) (Module.finrank ℚ K) ∧
      traceFormMin p K (submoduleMp K hζ u hu 2) = 49 ∧
      ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ u hu 2)) <
        (2 * (p : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
          ((2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
            ((submoduleMp K hζ u hu 2).cardQuot : ℝ)) := by
  subst hp7
  have hodd : Odd (Module.finrank ℚ K) := hs3 ▸ ⟨1, rfl⟩
  have hα : IsPrimitiveRoot ((2 : ℤ) : ZMod 7) (Module.finrank ℚ K) :=
    hs3 ▸ isPrimitiveRoot_two_zmod_seven
  let e : Fin (Module.finrank ℚ K) ≃ Fin 3 := finCongr hs3
  let a : Fin (Module.finrank ℚ K) → ℤ := fun k ↦ ![1, 2, 4] (e k)
  have hsum1 : (∑ k, a k) = 7 := by
    rw [Fintype.sum_equiv e a ![1, 2, 4] (fun _ ↦ rfl), Fin.sum_univ_three]; norm_num
  have hsum2 : (∑ k, a k ^ 2) = 21 := by
    rw [Fintype.sum_equiv e (fun k ↦ a k ^ 2) (fun k ↦ (![1, 2, 4] k) ^ 2) (fun _ ↦ rfl),
      Fin.sum_univ_three]; norm_num
  have ha_ne : a ≠ 0 := fun h0 ↦ by have := congrFun h0 (e.symm 0); simp [a] at this
  have ha_mem : a ∈ vecSubmoduleMp 7 (Module.finrank ℚ K) 2 := by
    rw [mem_vecSubmoduleMp_iff]; intro i hi
    have hdot : a ⬝ᵥ muVec (Module.finrank ℚ K) 2 i =
        ∑ j : Fin 3, ![1, 2, 4] j * (2 : ℤ) ^ ((j : ℕ) * (i : ℕ)) := by
      rw [dotProduct]
      exact Fintype.sum_equiv e _ _ fun k ↦ by rw [muVec_apply, finCongr_apply_coe]
    rw [hdot]
    rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with hi0 | hi1
    · rw [hi0, Fin.sum_univ_three]; norm_num
    · rw [hi1, Fin.sum_univ_three]; norm_num
  have ha_tr : traceFormVec 7 (Module.finrank ℚ K) a = 49 := by
    rw [traceFormVec_def, hsum1, hsum2, hs3]; norm_num
  let x : 𝓞 K := coordIso K hζ u hu a
  have hx_mem : x ∈ submoduleMp K hζ u hu 2 :=
    (mem_submoduleMp_iff K hζ u hu 2).mpr (by simpa [x] using ha_mem)
  have hx_ne : x ≠ 0 := fun h0 ↦ ha_ne (by simpa [x] using congrArg (coordIso K hζ u hu).symm h0)
  have hmin_eq : traceFormMin 7 K (submoduleMp K hζ u hu 2) = 49 := by
    refine le_antisymm ?_ ?_
    · have hle := (le_traceFormMin_iff 7 K (submoduleMp K hζ u hu 2)).mp le_rfl x hx_mem hx_ne
      have htr := traceFormVec_eq_trace_mul_conj K hζ u hu a; rw [ha_tr] at htr
      have htrR : (Algebra.trace ℚ K ((x : K) * conjSubfield 7 K (x : K)) : ℝ) = 49 := by
        exact_mod_cast htr.symm
      linarith
    · linarith [sq_le_traceFormMin_submoduleMp K hζ u hu hα,
        show ((7 : ℕ) : ℝ) ^ 2 = 49 by norm_num]
  refine ⟨hodd, hα, hmin_eq, ?_⟩
  rw [centerDensity_canonicalLattice_eq_of_isCyclotomic 7 K (submoduleMp K hζ u hu 2),
    hmin_eq, hs3]
  have hcard_pos : (0 : ℝ) < ((submoduleMp K hζ u hu 2).cardQuot : ℝ) := by
    rw [Submodule.cardQuot_apply]; exact Nat.cast_pos.mpr Nat.card_pos
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num))
    (by positivity)

end SubmoduleTraceAndDensityBounds

/-- Genuine-carrier counterexample at $p = 2$, $L = \mathbb{Q}$, $K = \top$ ($s = 1$), $\zeta = -1$,
$u = 1$, $\alpha = 1$: on $\tilde{\mathcal{M}}_2 = 2\mathbb{Z}$, $x = 2 \in \tilde{\mathcal{M}}_2$
has $\mathrm{Tr}_{K/\mathbb{Q}}(x \overline{x}) = 4$ not divisible by $2 \cdot 2^2 = 8$,
`traceFormMin` equals $4 < 8$, and $\delta(\sigma(\tilde{\mathcal{M}}_2)) = 1 / 2$ is strictly less
than the $(2 p^2)^{s/2}$ bound $\sqrt{2} / 2$, certifying that $p \ne 2$ is required in
`two_mul_sq_dvd_trace_mul_conj_of_mem_submoduleMtilde`,
`two_mul_sq_le_traceFormMin_submoduleMtilde`, and `le_centerDensity_submoduleMtilde`. -/
theorem counterexample_eq_two_prime_two :
    ∃ (hL : IsCyclotomicExtension {2} ℚ ℚ)
      (hζ : IsPrimitiveRoot (-1 : ℚ) 2)
      (hu : orderOf ((1 : ℕ) : ZMod 2) = 2 - 1),
      let K : IntermediateField ℚ ℚ := ⊤
      let M := submoduleMtilde (p := 2) (hL := hL) K hζ 1 hu 1
      Odd (Module.finrank ℚ K) ∧
      IsPrimitiveRoot ((1 : ℤ) : ZMod 2) (Module.finrank ℚ K) ∧
      (∃ x ∈ M, x ≠ 0 ∧ ¬ ∃ k : ℤ,
        Algebra.trace ℚ K ((x : K) * conjSubfield 2 K (x : K)) =
          ((k * (2 * (2 : ℤ) ^ 2) : ℤ) : ℚ)) ∧
      traceFormMin (hL := hL) 2 K M = 4 ∧
      ZLattice.centerDensity (canonicalLattice K M) <
        (2 * (2 : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
          ((2 : ℝ) ^ Module.finrank ℚ K * (2 : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
            (M.cardQuot : ℝ)) := by
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · exfalso; linarith [show (-1 : ℚ) ^ (2 * k + 1) = -1 from Odd.neg_one_pow ⟨k, rfl⟩]
  have hL : IsCyclotomicExtension {2} ℚ ℚ :=
    (IsCyclotomicExtension.iff_singleton 2 ℚ ℚ).mpr ⟨⟨-1, hζ⟩, Subalgebra.algebraMap_mem _⟩
  have hu : orderOf ((1 : ℕ) : ZMod 2) = 2 - 1 := by simp
  let K : IntermediateField ℚ ℚ := ⊤
  let M := submoduleMtilde (p := 2) (hL := hL) K hζ 1 hu 1
  have hfin : Module.finrank ℚ K = 1 :=
    Nat.dvd_one.mp (finrank_subfield_dvd (p := 2) (hL := hL) K)
  have hodd : Odd (Module.finrank ℚ K) := hfin ▸ odd_one
  have hα : IsPrimitiveRoot ((1 : ℤ) : ZMod 2) (Module.finrank ℚ K) :=
    hfin ▸ IsPrimitiveRoot.one
  let a : Fin (Module.finrank ℚ K) → ℤ := fun _ ↦ 2
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨0, by omega⟩
    simp [a] at this
  have ha_mem : a ∈ vecSubmoduleMtilde 2 (Module.finrank ℚ K) 1 := by
    rw [mem_vecSubmoduleMtilde_iff, mem_vecSubmoduleMp_iff]
    refine ⟨fun i _ ↦ ⟨1, ?_⟩, ⟨1, ?_⟩⟩
    · simp [dotProduct, muVec_apply, a, hfin]
    · simp [a, hfin]
  have ha_tr : traceFormVec 2 (Module.finrank ℚ K) a = 4 := by
    rw [traceFormVec_def]
    simp [a, hfin]
  let x : 𝓞 K := coordIso (p := 2) (hL := hL) K hζ 1 hu a
  have hx_mem : x ∈ M := by
    dsimp only [M]
    rw [submoduleMtilde_def, Submodule.mem_map]
    exact ⟨a, ha_mem, rfl⟩
  have hx_ne : x ≠ 0 := fun h0 ↦
    ha_ne (by simpa [x] using congrArg (coordIso (p := 2) (hL := hL) K hζ 1 hu).symm h0)
  have htr_x : Algebra.trace ℚ K ((x : K) * conjSubfield (hL := hL) 2 K (x : K)) = 4 := by
    have htr := traceFormVec_eq_trace_mul_conj (p := 2) (hL := hL) K hζ 1 hu a
    rw [ha_tr] at htr
    exact_mod_cast htr.symm
  have hnot_dvd : ¬ ∃ k : ℤ,
      Algebra.trace ℚ K ((x : K) * conjSubfield (hL := hL) 2 K (x : K)) =
        ((k * (2 * (2 : ℤ) ^ 2) : ℤ) : ℚ) := by
    rintro ⟨k, hk⟩
    rw [htr_x] at hk
    have hkZ : (4 : ℤ) = k * 8 := by exact_mod_cast hk
    omega
  have hmin_eq : traceFormMin (hL := hL) 2 K M = 4 := by
    refine le_antisymm ?_ ?_
    · have hle := (le_traceFormMin_iff (hL := hL) 2 K M).mp le_rfl x hx_mem hx_ne
      have htrR : (Algebra.trace ℚ K ((x : K) * conjSubfield (hL := hL) 2 K (x : K)) : ℝ) = 4 := by
        exact_mod_cast htr_x
      linarith
    · rw [le_traceFormMin_iff (hL := hL) 2 K M]
      intro y hyM hy0
      have hyMp : y ∈ submoduleMp (p := 2) (hL := hL) K hζ 1 hu 1 :=
        ((mem_submoduleMtilde_iff (p := 2) (hL := hL) K hζ 1 hu 1).mp hyM).1
      obtain ⟨k, hk⟩ := sq_dvd_trace_mul_conj_of_mem_submoduleMp (p := 2) (hL := hL) K hζ 1 hu hα
        hyMp
      have hpos : 0 < Algebra.trace ℚ K ((y : K) * conjSubfield (hL := hL) 2 K (y : K)) :=
        trace_mul_conjSubfield_pos (p := 2) (hL := hL) K hy0
      rw [hk] at hpos ⊢
      have hk_pos : 0 < k * 4 := by exact_mod_cast hpos
      have hk_ge : (4 : ℤ) ≤ k * (2 : ℤ) ^ 2 := by omega
      exact_mod_cast hk_ge
  refine ⟨hL, hζ, hu, hodd, hα, ⟨x, hx_mem, hx_ne, hnot_dvd⟩, hmin_eq, ?_⟩
  rw [centerDensity_canonicalLattice_eq_of_isCyclotomic (hL := hL) 2 K M, hmin_eq, hfin]
  have hcard_pos : (0 : ℝ) < (M.cardQuot : ℝ) := by
    rw [Submodule.cardQuot_apply]; exact Nat.cast_pos.mpr Nat.card_pos
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num))
    (by positivity)

end Papers.arxiv_2608_17056
