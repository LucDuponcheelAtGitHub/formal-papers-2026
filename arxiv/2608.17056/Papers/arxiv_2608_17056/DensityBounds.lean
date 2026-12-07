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

public import Papers.arxiv_2608_17056.CongruenceSubmodules
public import Papers.arxiv_2608_17056.SubmoduleIndex

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Center-Density Bounds, Infinite Dirichlet Families, and Low-Dimensional Optimality

This module formalizes the general center-density bounds, infinite Dirichlet parametric families,
low-dimensional exact density equalities and sphere-packing optimality, and the concrete
counterexample to the un-tilde'd odd-degree bound in Subsection 5.3 of *Algebraic Lattices Arising
from Congruence Submodules in Subfields of $p$-th Cyclotomic Fields* (`arXiv:2608.17056v1`) under
standard Lean axioms:

- **Odd-degree center-density bound**: for any odd-degree subfield
  $K \subseteq L$ of a $p$-th cyclotomic extension,
  $\delta(\sigma(\tilde{\mathcal{M}}_p)) \ge 1 / 2^{(s+2)/2}$;
- **Infinite Dirichlet families in every odd dimension**: for every odd $s$, infinitely many odd
  primes satisfy $p \equiv 1 \pmod{s}$, and each such prime determines a unique degree-$s$ cyclic
  subfield $K \subseteq \mathbb{Q}(\zeta_p)$ whose lattice $\sigma(\tilde{\mathcal{M}}_p)$ has
  index $2 p^{(s+1)/2}$ and center density at least $1 / 2^{(s+2)/2}$;
- **Even-degree center-density bounds**: $\delta(\sigma(\mathcal{M}_p)) \ge 1 / (2^s \sqrt{p})$
  for even $s = [K : \mathbb{Q}]$, strengthened to $\delta(\sigma(\mathcal{M}_p)) \ge
  1 / (2^{s/2} \sqrt{p})$ when $(p - 1) / s$ is odd;
- **Coordinate-reindexed canonical lattices and low-dimensional optimality ($s = 2, 3, 5$)**:
  isometric reindexing `reindexCanonicalLattice` along $[K : \mathbb{Q}] = d$, proving exact
  center-density attainment and `ZLattice.IsDensestLattice` optimality for $s = 3$
  ($\delta = 1 / (4 \sqrt{2})$) and $p = 3, s = 2$ ($\delta = 1 / (2 \sqrt{3})$), plus the
  universal five-dimensional packing bound $\delta(\Lambda) < 1 / 2$ yielding
  $\mathrm{traceFormMin} = 2 p^2$ and exact center density
  $\delta(\sigma(\tilde{\mathcal{M}}_p)) = 1 / (8 \sqrt{2})$ whenever $s = 5$;
- **Concrete counterexample to un-tilde'd Equation (9)**: parameter-free instantiation on
  $K = \mathbb{Q}(\zeta_7 + \zeta_7^{-1}) \subseteq \mathbb{Q}(\zeta_7)$ ($p = 7, s = 3, u = 5,
  \alpha = 9$) with exact $\delta(\sigma(\mathcal{M}_7)) = 1 / 8$.

## Main declarations

- `Papers.arxiv_2608_17056.one_div_two_rpow_le_centerDensity_submoduleMtilde`.
- `Papers.arxiv_2608_17056.infinite_odd_primes_modEq_one`,
  `Papers.arxiv_2608_17056.existsUnique_subfield_and_density_of_odd_prime_modEq_one`,
  `Papers.arxiv_2608_17056.infinite_odd_primes_exists_lattice_of_odd`.
- `Papers.arxiv_2608_17056.one_div_two_pow_mul_sqrt_le_centerDensity_submoduleMp`,
  `Papers.arxiv_2608_17056.one_div_two_rpow_mul_sqrt_le_centerDensity_submoduleMp`.
- `Papers.arxiv_2608_17056.euclidFinCongr`,
  `Papers.arxiv_2608_17056.reindexCanonicalLattice`,
  `Papers.arxiv_2608_17056.centerDensity_submoduleMtilde_eq_of_finrank_three`,
  `Papers.arxiv_2608_17056.traceFormMin_submoduleMtilde_eq_of_finrank_three`,
  `Papers.arxiv_2608_17056.isDensestLattice_submoduleMtilde_of_finrank_three`,
  `Papers.arxiv_2608_17056.centerDensity_submoduleMp_eq_of_prime_three_finrank_two`,
  `Papers.arxiv_2608_17056.isDensestLattice_submoduleMp_of_prime_three_finrank_two`.
- `Papers.arxiv_2608_17056.centerDensity_lt_half_fin_five`,
  `Papers.arxiv_2608_17056.traceFormMin_submoduleMtilde_eq_of_finrank_five`,
  `Papers.arxiv_2608_17056.centerDensity_submoduleMtilde_eq_of_finrank_five`.
- `Papers.arxiv_2608_17056.orderOf_five_zmod_seven`,
  `Papers.arxiv_2608_17056.counterexample_eq_two_untilded`.

## Source correspondence

Corresponds to Subsection 5.3 (Equation (15), `first-paper_versao_17_ago.tex:354`; general
$s = 3$, $s = 5$, and $p = 3, s = 2$ density equalities; Dirichlet family discussion; and
even-$s$ bounds via Equation (11) at `first-paper_versao_17_ago.tex:283` and Corollary 18 at
`first-paper_versao_17_ago.tex:347`) of `first-paper_versao_17_ago.tex` (`arXiv:2608.17056v1`).
Concrete generator matrices for Examples 19–21 are formalized in `ExplicitLattices`.

## Formalization Notes

In Subsection 5.1, Equation (9) (`first-paper_versao_17_ago.tex:272`) writes
$\delta(\sigma(\mathcal{M}_p))$ instead of $\delta(\sigma(\tilde{\mathcal{M}}_p))$;
`counterexample_eq_two_untilded` instantiates the concrete maximal real subfield
$\mathbb{Q}(\zeta_7 + \zeta_7^{-1}) \subseteq \mathbb{Q}(\zeta_7)$ ($p = 7, s = 3, u = 5,
\alpha = 9 = 3^2$), proving $\delta(\sigma(\mathcal{M}_7)) = 1 / 8$, strictly below the
$(2 \cdot 7^2)^{3/2}$ expression on $\mathcal{M}_7$.
-/

public section

open Algebra IntermediateField IsCyclotomicExtension MeasureTheory Module NumberField
open scoped Cyclotomic Nat

namespace Papers.arxiv_2608_17056

private lemma mul_sq_rpow_half {a : ℝ} (ha : 0 ≤ a) (p s : ℕ) :
    (a * (p : ℝ) ^ 2) ^ ((s : ℝ) / 2) = a ^ ((s : ℝ) / 2) * (p : ℝ) ^ s := by
  rw [Real.mul_rpow ha (sq_nonneg _), ← Real.rpow_two (p : ℝ),
    ← Real.rpow_mul (Nat.cast_nonneg p), show (2 : ℝ) * ((s : ℝ) / 2) = (s : ℝ) by ring,
    Real.rpow_natCast]

private lemma odd_denom_rpow_eq {p s : ℕ} (hodd : Odd s) :
    (p : ℝ) ^ (((s : ℝ) - 1) / 2) * (((2 * p ^ ((s + 1) / 2) : ℕ) : ℝ)) = 2 * (p : ℝ) ^ s := by
  obtain ⟨k, rfl⟩ := hodd
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hexp : (((2 * k + 1 : ℕ) : ℝ) - 1) / 2 = (k : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast, hdiv]
  push_cast
  ring

section OddDegreeBounds

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

private lemma finrank_subfield_pos' (K : IntermediateField ℚ L) : 0 < Module.finrank ℚ K := by
  have : FiniteDimensional ℚ K := Module.Finite.left ℚ K L
  exact Module.finrank_pos

private lemma submoduleMtilde_eq_submoduleMp_of_prime_two (hp2 : p = 2)
    (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) (α : ℤ) :
    submoduleMtilde K hζ u hu α = submoduleMp K hζ u hu α := by
  subst hp2
  refine le_antisymm (submoduleMtilde_le_submoduleMp K hζ u hu α) fun x hx ↦ ?_
  rw [mem_submoduleMtilde_iff]
  exact ⟨hx, by simpa using (dvd_sum_of_mem_vecSubmoduleMp (finrank_subfield_pos' K)
    ((mem_submoduleMp_iff K hζ u hu α).mp hx))⟩

/-- For any subfield $K \subseteq L$ of odd degree $s = [K : \mathbb{Q}]$ in a $p$-th cyclotomic
extension and any integer $\alpha$ whose residue modulo $p$ is a primitive $s$-th root of unity,
the algebraic lattice $\sigma(\tilde{\mathcal{M}}_p)$ has center density at least
$1 / 2^{(s + 2) / 2}$. -/
theorem one_div_two_rpow_le_centerDensity_submoduleMtilde (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (hodd : Odd (Module.finrank ℚ K)) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    1 / (2 : ℝ) ^ (((Module.finrank ℚ K : ℝ) + 2) / 2) ≤
      ZLattice.centerDensity (canonicalLattice K (submoduleMtilde K hζ u hu α)) := by
  by_cases hp2 : p = 2
  · have hs_dvd : Module.finrank ℚ K ∣ 2 - 1 := hp2 ▸ finrank_subfield_dvd (p := p) K
    have hs1 : Module.finrank ℚ K = 1 := Nat.dvd_one.mp hs_dvd
    rw [submoduleMtilde_eq_submoduleMp_of_prime_two hp2 K hζ u hu α]
    refine le_trans ?_ (le_centerDensity_submoduleMp K hζ u hu hα)
    rw [cardQuot_submoduleMp_odd K hζ u hu hα hodd, hs1, hp2]
    norm_num
    have hlt : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 : ℝ) ≤ 3 / 2)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · refine (le_of_eq ?_).trans (le_centerDensity_submoduleMtilde K hp2 hζ u hu hα)
    rw [cardQuot_submoduleMtilde_odd K hζ u hu hα hp2 hodd]
    set s := Module.finrank ℚ K
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    rw [mul_sq_rpow_half zero_le_two p s, mul_assoc ((2 : ℝ) ^ s), odd_denom_rpow_eq hodd,
      div_eq_div_iff (by positivity) (by positivity), one_mul]
    have h2_prod : (2 : ℝ) ^ (((s : ℝ) + 2) / 2) * (2 : ℝ) ^ ((s : ℝ) / 2) =
        (2 : ℝ) ^ s * 2 := by
      rw [← Real.rpow_add two_pos,
        show ((s : ℝ) + 2) / 2 + (s : ℝ) / 2 = ((s + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_succ]
    calc (2 : ℝ) ^ s * (2 * (p : ℝ) ^ s)
        = ((2 : ℝ) ^ s * 2) * (p : ℝ) ^ s := by ring
      _ = ((2 : ℝ) ^ (((s : ℝ) + 2) / 2) * (2 : ℝ) ^ ((s : ℝ) / 2)) * (p : ℝ) ^ s := by
          rw [h2_prod]
      _ = (2 : ℝ) ^ ((s : ℝ) / 2) * (p : ℝ) ^ s * (2 : ℝ) ^ (((s : ℝ) + 2) / 2) := by ring

end OddDegreeBounds

section DirichletFamilies

/-- Dirichlet's theorem specialized to odd dimensions: for every odd natural number $s$, there are
infinitely many odd primes $p \ne 2$ satisfying $p \equiv 1 \pmod{s}$. -/
theorem infinite_odd_primes_modEq_one {s : ℕ} (hs : Odd s) :
    {p : ℕ | p.Prime ∧ p ≠ 2 ∧ p ≡ 1 [MOD s]}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨p, hgt, hp_prime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max n 2)
    (by omega : 2 * (2 * k + 1) ≠ 0) (Nat.coprime_one_left _)
  exact ⟨p, ⟨hp_prime, by omega, hmod.of_mul_left 2⟩, lt_of_le_of_lt (le_max_left n 2) hgt⟩

/-- For any odd integer $s$ and any odd prime $p \ne 2$ with $p \equiv 1 \pmod{s}$, there exists a
unique subfield $K \subseteq \mathbb{Q}(\zeta_p)$ of degree $[K : \mathbb{Q}] = s$; moreover
$\mathrm{Gal}(K / \mathbb{Q})$ is cyclic, and for any primitive $p$-th root $\zeta$, primitive
root $u$ modulo $p$, and integer primitive root $\beta$ modulo $p$, setting
$\alpha = \beta^{(p - 1) / s}$ produces the congruence submodule $\tilde{\mathcal{M}}_p \le
\mathcal{O}_K$ of index $2 p^{(s + 1) / 2}$ whose canonical lattice satisfies
$\delta(\sigma(\tilde{\mathcal{M}}_p)) \ge 1 / 2^{(s + 2) / 2}$. -/
theorem existsUnique_subfield_and_density_of_odd_prime_modEq_one {s p : ℕ} [Fact p.Prime]
    (hs : Odd s) (hp2 : p ≠ 2) (hmod : p ≡ 1 [MOD s]) :
    have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
      CyclotomicField.isCyclotomicExtension p ℚ
    (∃! K : IntermediateField ℚ (CyclotomicField p ℚ), Module.finrank ℚ K = s) ∧
      ∀ K : IntermediateField ℚ (CyclotomicField p ℚ), Module.finrank ℚ K = s →
        IsCyclic (K ≃ₐ[ℚ] K) ∧
          ∀ {ζ : CyclotomicField p ℚ} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
            (hu : orderOf (u : ZMod p) = p - 1) {β : ℤ},
            orderOf (β : ZMod p) = p - 1 →
            (submoduleMtilde K hζ u hu (β ^ ((p - 1) / s))).cardQuot =
                2 * p ^ ((s + 1) / 2) ∧
              1 / (2 : ℝ) ^ (((s : ℝ) + 2) / 2) ≤
                ZLattice.centerDensity
                  (canonicalLattice K (submoduleMtilde K hζ u hu (β ^ ((p - 1) / s)))) := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hs_dvd : s ∣ p - 1 := (Nat.modEq_iff_dvd' (Fact.out : p.Prime).one_lt.le).mp hmod.symm
  refine ⟨existsUnique_subfield_finrank_eq (p := p) (L := CyclotomicField p ℚ) hs_dvd,
    fun K hK ↦ ⟨isCyclic_aut_subfield (p := p) K, fun hζ u hu β hβ ↦ ?_⟩⟩
  have hα : IsPrimitiveRoot (((β ^ ((p - 1) / s) : ℤ) : ZMod p)) (Module.finrank ℚ K) :=
    hK ▸ isPrimitiveRoot_pow_div hs_dvd hβ
  have hoddK : Odd (Module.finrank ℚ K) := hK ▸ hs
  exact ⟨by simpa [hK] using cardQuot_submoduleMtilde_odd K hζ u hu hα hp2 hoddK,
    by simpa [hK] using one_div_two_rpow_le_centerDensity_submoduleMtilde K hζ u hu hoddK hα⟩

/-- Parametric Dirichlet existence theorem: for every odd dimension $s$, there exist infinitely
many odd primes $p$ admitting a cyclic degree-$s$ subfield $K \subseteq \mathbb{Q}(\zeta_p)$ and a
congruence submodule $\tilde{\mathcal{M}}_p \le \mathcal{O}_K$ of index $2 p^{(s + 1) / 2}$ whose
canonical lattice achieves $\delta(\sigma(\tilde{\mathcal{M}}_p)) \ge 1 / 2^{(s + 2) / 2}$. -/
theorem infinite_odd_primes_exists_lattice_of_odd {s : ℕ} (hs : Odd s) :
    {p : ℕ | ∃ (_ : Fact p.Prime), p ≠ 2 ∧ p ≡ 1 [MOD s] ∧
      ∃ (K : IntermediateField ℚ (CyclotomicField p ℚ)) (M : Submodule ℤ (𝓞 K))
        (_ : Finite (𝓞 K ⧸ M)),
        Module.finrank ℚ K = s ∧
        IsCyclic (K ≃ₐ[ℚ] K) ∧
        M.cardQuot = 2 * p ^ ((s + 1) / 2) ∧
        1 / (2 : ℝ) ^ (((s : ℝ) + 2) / 2) ≤
          ZLattice.centerDensity (canonicalLattice K M)}.Infinite := by
  refine (infinite_odd_primes_modEq_one hs).mono fun p hp ↦ ?_
  rcases hp with ⟨hp_prime, hp2, hmod⟩
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨⟨K, hK, _⟩, hprop⟩ :=
    existsUnique_subfield_and_density_of_odd_prime_modEq_one hs hp2 hmod
  obtain ⟨hcyc, hlat⟩ := hprop K hK
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  obtain ⟨β, hβ_ord, -, -⟩ := exists_int_primitiveRoot_mod (p := p)
  have hu : orderOf (((β : ZMod p).val : ℕ) : ZMod p) = p - 1 := by
    rwa [ZMod.natCast_zmod_val]
  obtain ⟨hcard, hdens⟩ := hlat hζ (β : ZMod p).val hu hβ_ord
  exact ⟨⟨hp_prime⟩, hp2, hmod, K, submoduleMtilde K hζ (β : ZMod p).val hu (β ^ ((p - 1) / s)),
    inferInstance, hK, hcyc, hcard, hdens⟩

end DirichletFamilies

section EvenDegreeBounds

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

private lemma prime_ne_two_of_even_finrank (K : IntermediateField ℚ L)
    (heven : Even (Module.finrank ℚ K)) : p ≠ 2 := by
  rintro rfl
  have hs1 : Module.finrank ℚ K = 1 := Nat.dvd_one.mp (finrank_subfield_dvd (p := 2) K)
  obtain ⟨k, hk⟩ := heven
  omega

private lemma even_denom_rpow_eq {p s : ℕ} (hp_pos : 0 < (p : ℝ)) (heven : Even s) :
    (p : ℝ) ^ (((s : ℝ) - 1) / 2) * (((p ^ ((s + 2) / 2) : ℕ) : ℝ)) =
      (p : ℝ) ^ s * Real.sqrt p := by
  obtain ⟨k, rfl⟩ := heven
  have hdiv : (k + k + 2) / 2 = k + 1 := by omega
  rw [hdiv, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (k + 1), ← Real.rpow_add hp_pos,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) (k + k), ← Real.rpow_add hp_pos]
  congr 1; push_cast; ring

/-- For any even-degree subfield $K \subseteq L$ of degree $s = [K : \mathbb{Q}]$ in a $p$-th
cyclotomic extension and any integer $\alpha$ whose residue modulo $p$ is a primitive $s$-th root
of unity, the algebraic lattice $\sigma(\mathcal{M}_p)$ satisfies
$\delta(\sigma(\mathcal{M}_p)) \ge 1 / (2^s \sqrt{p})$. -/
theorem one_div_two_pow_mul_sqrt_le_centerDensity_submoduleMp (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (heven : Even (Module.finrank ℚ K)) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    1 / ((2 : ℝ) ^ Module.finrank ℚ K * Real.sqrt p) ≤
      ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ u hu α)) := by
  refine (le_of_eq ?_).trans (le_centerDensity_submoduleMp_even K hζ u hu hα heven)
  rw [cardQuot_submoduleMp_even K hζ u hu hα heven]
  set s := Module.finrank ℚ K
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hnum : ((p : ℝ) ^ 2) ^ ((s : ℝ) / 2) = (p : ℝ) ^ s := by
    simpa using mul_sq_rpow_half zero_le_one p s
  rw [hnum, mul_assoc ((2 : ℝ) ^ s), even_denom_rpow_eq hp_pos heven]
  have hp_pow_ne : (p : ℝ) ^ s ≠ 0 := pow_ne_zero s hp_pos.ne'
  have hsqrt_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  field_simp [hp_pow_ne, hsqrt_ne]

/-- When $s = [K : \mathbb{Q}]$ is even and $(p - 1) / s$ is odd, the trace form on
$\mathcal{M}_p$ is automatically even, improving the center-density lower bound on
$\sigma(\mathcal{M}_p)$ to $1 / (2^{s / 2} \sqrt{p})$. -/
theorem one_div_two_rpow_mul_sqrt_le_centerDensity_submoduleMp (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (heven : Even (Module.finrank ℚ K)) (hquot : Odd ((p - 1) / Module.finrank ℚ K)) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    1 / ((2 : ℝ) ^ ((Module.finrank ℚ K : ℝ) / 2) * Real.sqrt p) ≤
      ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ u hu α)) := by
  have hp2 : p ≠ 2 := prime_ne_two_of_even_finrank K heven
  refine (le_of_eq ?_).trans (le_centerDensity_submoduleMp_of_odd_quot K hp2 hquot hζ u hu hα)
  rw [cardQuot_submoduleMp_even K hζ u hu hα heven]
  set s := Module.finrank ℚ K
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h2_split : (2 : ℝ) ^ s = (2 : ℝ) ^ ((s : ℝ) / 2) * (2 : ℝ) ^ ((s : ℝ) / 2) := by
    rw [← Real.rpow_add two_pos, add_halves, Real.rpow_natCast]
  rw [mul_sq_rpow_half zero_le_two p s, mul_assoc ((2 : ℝ) ^ s), even_denom_rpow_eq hp_pos heven,
    h2_split]
  have hp_pow_ne : (p : ℝ) ^ s ≠ 0 := pow_ne_zero s hp_pos.ne'
  have hsqrt_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have h2_ne : (2 : ℝ) ^ ((s : ℝ) / 2) ≠ 0 := by positivity
  field_simp [hp_pow_ne, hsqrt_ne, h2_ne]

end EvenDegreeBounds

section ReindexCanonicalLattice

/-- Coordinate linear isometry equivalence $\mathbb{R}^n \simeq_{\ell_2} \mathbb{R}^d$ induced by
an index equality $n = d$. -/
def euclidFinCongr {n d : ℕ} (h : n = d) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 (fun i ↦ v.ofLp ((finCongr h).symm i))
  invFun w := WithLp.toLp 2 (fun j ↦ w.ofLp (finCongr h j))
  left_inv v := by ext j; simp
  right_inv w := by ext i; simp
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' v := by subst h; rfl

@[simp]
theorem euclidFinCongr_apply {n d : ℕ} (h : n = d) (v : EuclideanSpace ℝ (Fin n)) (i : Fin d) :
    (euclidFinCongr h v).ofLp i = v.ofLp ((finCongr h).symm i) := by rfl

@[simp]
theorem euclidFinCongr_symm_apply {n d : ℕ} (h : n = d) (w : EuclideanSpace ℝ (Fin d))
    (j : Fin n) :
    ((euclidFinCongr h).symm w).ofLp j = w.ofLp (finCongr h j) := by rfl

private lemma euclidFinCongr_rfl_linearMap (n : ℕ) :
    (euclidFinCongr (rfl : n = n)).toLinearEquiv.toLinearMap.restrictScalars ℤ =
      LinearMap.id := by
  ext v i; rfl

/-- Transport of `canonicalLattice K M` along a degree equality $[K : \mathbb{Q}] = d$ into
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def reindexCanonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {d : ℕ} (hdeg : Module.finrank ℚ K = d) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  (canonicalLattice K M).map
    ((euclidFinCongr hdeg).toLinearEquiv.toLinearMap.restrictScalars ℤ)

/-- Unfolding identity for `reindexCanonicalLattice`. -/
theorem reindexCanonicalLattice_def (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {d : ℕ} (hdeg : Module.finrank ℚ K = d) :
    reindexCanonicalLattice K M hdeg =
      (canonicalLattice K M).map
        ((euclidFinCongr hdeg).toLinearEquiv.toLinearMap.restrictScalars ℤ) := by rfl

@[simp]
theorem mem_reindexCanonicalLattice_iff {K : Type*} [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {d : ℕ} (hdeg : Module.finrank ℚ K = d)
    {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ reindexCanonicalLattice K M hdeg ↔
      (euclidFinCongr hdeg).symm w ∈ canonicalLattice K M := by
  rw [reindexCanonicalLattice_def, Submodule.mem_map]
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ by simpa [← hvw] using hv,
    fun hw ↦ ⟨(euclidFinCongr hdeg).symm w, hw, (euclidFinCongr hdeg).apply_symm_apply w⟩⟩

private lemma reindexCanonicalLattice_rfl (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) :
    reindexCanonicalLattice K M rfl = canonicalLattice K M := by
  rw [reindexCanonicalLattice_def, euclidFinCongr_rfl_linearMap, Submodule.map_id]

/-- `reindexCanonicalLattice` preserves discreteness. -/
instance discreteTopology_reindexCanonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {d : ℕ} (hdeg : Module.finrank ℚ K = d) :
    DiscreteTopology (reindexCanonicalLattice K M hdeg) := by
  subst hdeg; rw [reindexCanonicalLattice_rfl]; infer_instance

/-- `reindexCanonicalLattice` preserves the full-rank $\mathbb{Z}$-lattice property. -/
instance isZLattice_reindexCanonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) [Finite (𝓞 K ⧸ M)] {d : ℕ} (hdeg : Module.finrank ℚ K = d) :
    IsZLattice ℝ (reindexCanonicalLattice K M hdeg) := by
  subst hdeg; refine ⟨?_⟩; rw [reindexCanonicalLattice_rfl]
  exact IsZLattice.span_top (K := ℝ) (L := canonicalLattice K M)

@[simp]
theorem minNorm_reindexCanonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {d : ℕ} (hdeg : Module.finrank ℚ K = d) :
    ZLattice.minNorm (reindexCanonicalLattice K M hdeg) =
      ZLattice.minNorm (canonicalLattice K M) := by
  subst hdeg; rw [reindexCanonicalLattice_rfl]

@[simp]
theorem covolume_reindexCanonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {d : ℕ} (hdeg : Module.finrank ℚ K = d) :
    ZLattice.covolume (reindexCanonicalLattice K M hdeg) =
      ZLattice.covolume (canonicalLattice K M) := by
  subst hdeg; rw [reindexCanonicalLattice_rfl]

@[simp]
theorem centerDensity_reindexCanonicalLattice (K : Type*) [Field K] [NumberField K]
    (M : Submodule ℤ (𝓞 K)) {d : ℕ} (hdeg : Module.finrank ℚ K = d) :
    ZLattice.centerDensity (reindexCanonicalLattice K M hdeg) =
      ZLattice.centerDensity (canonicalLattice K M) := by
  subst hdeg; rw [reindexCanonicalLattice_rfl]

end ReindexCanonicalLattice

section LowDimensionalOptimality

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

/-- Whenever $[K : \mathbb{Q}] = 3$ (so $p \equiv 1 \pmod{3}$) and $\overline{\alpha}$ is a
primitive cube root of unity modulo $p$, the congruence lattice $\sigma(\tilde{\mathcal{M}}_p)$
attains the exact optimal three-dimensional center density $1 / (4 \sqrt{2})$. -/
theorem centerDensity_submoduleMtilde_eq_of_finrank_three (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (hdeg : Module.finrank ℚ K = 3) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    ZLattice.centerDensity (canonicalLattice K (submoduleMtilde K hζ u hu α)) =
      1 / (4 * Real.sqrt 2) := by
  have hodd : Odd (Module.finrank ℚ K) := hdeg ▸ ⟨1, rfl⟩
  have hlow := one_div_two_rpow_le_centerDensity_submoduleMtilde K hζ u hu hodd hα
  have hup : ZLattice.centerDensity (canonicalLattice K (submoduleMtilde K hζ u hu α)) ≤
      1 / (4 * Real.sqrt 2) := by
    rw [← centerDensity_reindexCanonicalLattice K (submoduleMtilde K hζ u hu α) hdeg]
    exact ZLattice.centerDensity_le_fin_three _
  refine le_antisymm hup (le_trans (le_of_eq ?_) hlow)
  rw [hdeg, Nat.cast_ofNat, show ((3 : ℝ) + 2) / 2 = (2 : ℝ) + 1 / 2 by ring,
    Real.rpow_add two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, ← Real.sqrt_eq_rpow]

/-- Whenever $[K : \mathbb{Q}] = 3$ and $\overline{\alpha}$ is a primitive cube root of unity
modulo $p$, the minimum of the trace form on $\tilde{\mathcal{M}}_p$ equals $2 p^2$. -/
theorem traceFormMin_submoduleMtilde_eq_of_finrank_three (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (hdeg : Module.finrank ℚ K = 3) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    traceFormMin p K (submoduleMtilde K hζ u hu α) = 2 * (p : ℝ) ^ 2 := by
  have hp2 : p ≠ 2 := fun h ↦ by have := hdeg ▸ finrank_subfield_dvd (p := p) K; omega
  have hodd : Odd (Module.finrank ℚ K) := hdeg ▸ ⟨1, rfl⟩
  have hcd := centerDensity_submoduleMtilde_eq_of_finrank_three K hζ u hu hdeg hα
  rw [centerDensity_canonicalLattice_eq_of_isCyclotomic p K (submoduleMtilde K hζ u hu α),
    cardQuot_submoduleMtilde_odd K hζ u hu hα hp2 hodd,
    mul_assoc ((2 : ℝ) ^ Module.finrank ℚ K), odd_denom_rpow_eq hodd, hdeg, Nat.cast_ofNat,
    show (2 : ℝ) ^ 3 * (2 * (p : ℝ) ^ 3) = 16 * (p : ℝ) ^ 3 by ring] at hcd
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hmin_pos : 0 < traceFormMin p K (submoduleMtilde K hζ u hu α) :=
    traceFormMin_pos p K (submoduleMtilde K hζ u hu α)
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hrpow : (traceFormMin p K (submoduleMtilde K hζ u hu α)) ^ ((3 : ℝ) / 2) =
      (2 * (p : ℝ) ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [div_eq_iff (by positivity)] at hcd
    have h2 : (2 * (p : ℝ) ^ 2) ^ ((3 : ℝ) / 2) = 1 / (4 * Real.sqrt 2) * (16 * (p : ℝ) ^ 3) := by
      have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
        rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by ring, Real.rpow_add two_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hmul := mul_sq_rpow_half zero_le_two p 3
      norm_num at hmul
      rw [hmul, h23, one_div_mul_eq_div, eq_div_iff (by positivity)]
      calc 2 * Real.sqrt 2 * (p : ℝ) ^ 3 * (4 * Real.sqrt 2)
          = 8 * (Real.sqrt 2 * Real.sqrt 2) * (p : ℝ) ^ 3 := by ring
        _ = 16 * (p : ℝ) ^ 3 := by rw [Real.mul_self_sqrt zero_le_two]; ring
    exact hcd.trans h2.symm
  have hinv := congrArg (fun y : ℝ ↦ y ^ ((2 : ℝ) / 3)) hrpow
  rwa [← Real.rpow_mul hmin_pos.le, ← Real.rpow_mul (by positivity),
    show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by ring, Real.rpow_one, Real.rpow_one] at hinv

/-- Whenever $[K : \mathbb{Q}] = 3$ and $\overline{\alpha}$ is a primitive cube root of unity
modulo $p$, the reindexed algebraic lattice $\sigma(\tilde{\mathcal{M}}_p) \le \mathbb{R}^3$ is a
densest lattice sphere packing in dimension $3$. -/
theorem isDensestLattice_submoduleMtilde_of_finrank_three (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (hdeg : Module.finrank ℚ K = 3) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    ZLattice.IsDensestLattice
      (reindexCanonicalLattice K (submoduleMtilde K hζ u hu α) hdeg) := by
  rw [ZLattice.isDensestLattice_fin_three_iff, centerDensity_reindexCanonicalLattice]
  exact centerDensity_submoduleMtilde_eq_of_finrank_three K hζ u hu hdeg hα

/-- When $p = 3$ and $[K : \mathbb{Q}] = 2$, the congruence lattice $\sigma(\mathcal{M}_3)$
attains the exact optimal planar center density $1 / (2 \sqrt{3})$. -/
theorem centerDensity_submoduleMp_eq_of_prime_three_finrank_two (hp3 : p = 3)
    (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) (hdeg : Module.finrank ℚ K = 2) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ u hu α)) =
      1 / (2 * Real.sqrt 3) := by
  have heven : Even (Module.finrank ℚ K) := hdeg ▸ ⟨1, rfl⟩
  have hquot : Odd ((p - 1) / Module.finrank ℚ K) := by rw [hp3, hdeg]; exact odd_one
  have hlow := one_div_two_rpow_mul_sqrt_le_centerDensity_submoduleMp K hζ u hu heven hquot hα
  have hup : ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ u hu α)) ≤
      1 / (2 * Real.sqrt 3) := by
    rw [← centerDensity_reindexCanonicalLattice K (submoduleMp K hζ u hu α) hdeg]
    exact ZLattice.centerDensity_le_fin_two _
  refine le_antisymm hup (le_trans (le_of_eq ?_) hlow)
  rw [hp3, hdeg]; norm_num

/-- When $p = 3$ and $[K : \mathbb{Q}] = 2$, the reindexed congruence lattice
$\sigma(\mathcal{M}_3) \le \mathbb{R}^2$ is a densest planar lattice. -/
theorem isDensestLattice_submoduleMp_of_prime_three_finrank_two (hp3 : p = 3)
    (K : IntermediateField ℚ L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) (u : ℕ)
    (hu : orderOf (u : ZMod p) = p - 1) (hdeg : Module.finrank ℚ K = 2) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    ZLattice.IsDensestLattice
      (reindexCanonicalLattice K (submoduleMp K hζ u hu α) hdeg) := by
  rw [ZLattice.isDensestLattice_fin_two_iff, centerDensity_reindexCanonicalLattice]
  exact centerDensity_submoduleMp_eq_of_prime_three_finrank_two hp3 K hζ u hu hdeg hα

end LowDimensionalOptimality

section DimensionFiveEquality

private lemma volume_real_unitBall_fin_five :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1) = 8 / 15 * Real.pi ^ 2 := by
  rw [MeasureTheory.measureReal_def,
    InnerProductSpace.volume_ball_of_dim_odd (k := 2) (by simp) (0 : EuclideanSpace ℝ (Fin 5)) 1]
  have hdf : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) : ℕ)‼ : ℝ) = 15 := by
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5 by simp]
    norm_num [Nat.doubleFactorial]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, hdf]
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

/-- Every discrete full-rank $\mathbb{Z}$-lattice $\Lambda \le \mathbb{R}^5$ satisfies
$\delta(\Lambda) < 1 / 2$, since the five-dimensional unit ball has volume
$\frac{8}{15} \pi^2 > 2$ while the canonical sphere-packing density is at most $1$. -/
theorem centerDensity_lt_half_fin_five (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 5)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ZLattice.centerDensity Λ < 1 / 2 := by
  have hpack_le := ZLattice.canonicalPackingDensity_le_one (by decide : 0 < 5) Λ
  rw [ZLattice.canonicalPackingDensity_eq_centerDensity_mul (by decide : 0 < 5) Λ,
    volume_real_unitBall_fin_five] at hpack_le
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith [ZLattice.centerDensity_nonneg Λ]

section SubfieldFinFive

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [NumberField L]
  [hL : IsCyclotomicExtension {p} ℚ L]

/-- Whenever $[K : \mathbb{Q}] = 5$ (so $p \equiv 1 \pmod{5}$) and $\overline{\alpha}$ is a
primitive fifth root of unity modulo $p$, the minimum of the trace form on $\tilde{\mathcal{M}}_p$
equals $2 p^2$. -/
theorem traceFormMin_submoduleMtilde_eq_of_finrank_five (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (hdeg : Module.finrank ℚ K = 5) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    traceFormMin p K (submoduleMtilde K hζ u hu α) = 2 * (p : ℝ) ^ 2 := by
  have hp2 : p ≠ 2 := fun h ↦ by have := hdeg ▸ finrank_subfield_dvd (p := p) K; omega
  refine le_antisymm ?_ (two_mul_sq_le_traceFormMin_submoduleMtilde K hp2 hζ u hu hα)
  by_contra hlt; push Not at hlt
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h4le : 4 * (p : ℝ) ^ 2 ≤ traceFormMin p K (submoduleMtilde K hζ u hu α) := by
    rw [le_traceFormMin_iff p K (submoduleMtilde K hζ u hu α)]
    intro x hxM hx0
    obtain ⟨k, hk⟩ := two_mul_sq_dvd_trace_mul_conj_of_mem_submoduleMtilde K hp2 hζ u hu hα hxM
    have htr_ge := (le_traceFormMin_iff p K (submoduleMtilde K hζ u hu α)).mp le_rfl x hxM hx0
    have htrR : (Algebra.trace ℚ K ((x : K) * conjSubfield p K (x : K)) : ℝ) =
        (k : ℝ) * (2 * (p : ℝ) ^ 2) := by
      rw [congrArg Rat.cast hk]; push_cast; ring
    have hk1 : (1 : ℝ) < (k : ℝ) := by rw [htrR] at htr_ge; nlinarith [sq_pos_of_pos hp_pos]
    have hk_int : (1 : ℤ) < k := by exact_mod_cast hk1
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ k by omega)
    rw [htrR]; nlinarith [sq_pos_of_pos hp_pos]
  have hcd_ge := le_centerDensity_canonicalLattice p K (submoduleMtilde K hζ u hu α)
    (by positivity : (0 : ℝ) ≤ 4 * (p : ℝ) ^ 2)
    ((le_traceFormMin_iff p K (submoduleMtilde K hζ u hu α)).mp h4le)
  have hodd : Odd (Module.finrank ℚ K) := hdeg ▸ ⟨2, rfl⟩
  have hlhs : (4 * (p : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
      ((2 : ℝ) ^ Module.finrank ℚ K * (p : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
        ((submoduleMtilde K hζ u hu α).cardQuot : ℝ)) = 1 / 2 := by
    rw [cardQuot_submoduleMtilde_odd K hζ u hu hα hp2 hodd,
      mul_sq_rpow_half (by norm_num) p (Module.finrank ℚ K),
      mul_assoc ((2 : ℝ) ^ Module.finrank ℚ K), odd_denom_rpow_eq hodd, hdeg, Nat.cast_ofNat,
      show (4 : ℝ) ^ ((5 : ℝ) / 2) = 32 from by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num]
    have hp5_ne : (p : ℝ) ^ 5 ≠ 0 := pow_ne_zero 5 hp_pos.ne'
    field_simp [hp5_ne]; norm_num
  rw [hlhs, ← centerDensity_reindexCanonicalLattice K (submoduleMtilde K hζ u hu α) hdeg] at hcd_ge
  linarith [centerDensity_lt_half_fin_five
    (reindexCanonicalLattice K (submoduleMtilde K hζ u hu α) hdeg)]

/-- Whenever $[K : \mathbb{Q}] = 5$ (so $p \equiv 1 \pmod{5}$) and $\overline{\alpha}$ is a
primitive fifth root of unity modulo $p$, the congruence lattice $\sigma(\tilde{\mathcal{M}}_p)$
attains the exact center density $1 / (8 \sqrt{2})$ (matching the $D_5$ root lattice). -/
theorem centerDensity_submoduleMtilde_eq_of_finrank_five (K : IntermediateField ℚ L) {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (u : ℕ) (hu : orderOf (u : ZMod p) = p - 1)
    (hdeg : Module.finrank ℚ K = 5) {α : ℤ}
    (hα : IsPrimitiveRoot (α : ZMod p) (Module.finrank ℚ K)) :
    ZLattice.centerDensity (canonicalLattice K (submoduleMtilde K hζ u hu α)) =
      1 / (8 * Real.sqrt 2) := by
  have hp2 : p ≠ 2 := fun h ↦ by have := hdeg ▸ finrank_subfield_dvd (p := p) K; omega
  have hodd : Odd (Module.finrank ℚ K) := hdeg ▸ ⟨2, rfl⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [centerDensity_canonicalLattice_eq_of_isCyclotomic p K (submoduleMtilde K hζ u hu α),
    traceFormMin_submoduleMtilde_eq_of_finrank_five K hζ u hu hdeg hα,
    cardQuot_submoduleMtilde_odd K hζ u hu hα hp2 hodd,
    mul_sq_rpow_half zero_le_two p (Module.finrank ℚ K),
    mul_assoc ((2 : ℝ) ^ Module.finrank ℚ K), odd_denom_rpow_eq hodd, hdeg, Nat.cast_ofNat,
    show (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * Real.sqrt 2 from by
      rw [show (5 : ℝ) / 2 = (2 : ℝ) + 1 / 2 by ring, Real.rpow_add two_pos,
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, ← Real.sqrt_eq_rpow],
    div_eq_div_iff (by positivity) (by positivity), one_mul]
  calc 4 * Real.sqrt 2 * (p : ℝ) ^ 5 * (8 * Real.sqrt 2)
      = 32 * (Real.sqrt 2 * Real.sqrt 2) * (p : ℝ) ^ 5 := by ring
    _ = (2 : ℝ) ^ 5 * (2 * (p : ℝ) ^ 5) := by rw [Real.mul_self_sqrt zero_le_two]; ring

end SubfieldFinFive

end DimensionFiveEquality

section ConcreteCounterexampleAtSeven

private lemma isPrimitiveRoot_nine_zmod_seven : IsPrimitiveRoot ((9 : ℤ) : ZMod 7) 3 := by
  refine IsPrimitiveRoot.mk_of_lt ((9 : ℤ) : ZMod 7) (by decide) (by decide) fun l hl0 hl3 ↦ ?_
  interval_cases l <;> decide

/-- The residue of $5$ has multiplicative order $6 = 7 - 1$ in $(\mathbb{Z}/7\mathbb{Z})^\times$. -/
theorem orderOf_five_zmod_seven : orderOf ((5 : ℕ) : ZMod 7) = 7 - 1 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm6 hm0 ↦ ?_⟩
  interval_cases m <;> decide

/-- Concrete, parameter-free counterexample at $p = 7$, $s = 3$, $u = 5$, $\alpha = 9 = 3^2$ on
the maximal real subfield $K = \mathbb{Q}(\zeta_7 + \zeta_7^{-1}) \subseteq \mathbb{Q}(\zeta_7)$:
without the even-coordinate-sum condition defining $\tilde{\mathcal{M}}_7$, the congruence
submodule $\mathcal{M}_7$ attains `traceFormMin` equal to $49 = 7^2$ (realized at coordinate
vector $(1, 2, 4)$) and exact center density $\delta(\sigma(\mathcal{M}_7)) = 1 / 8$, which is
strictly smaller than the $(2 \cdot 7^2)^{3/2}$ expression written on $\mathcal{M}_p$. -/
theorem counterexample_eq_two_untilded :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
      CyclotomicField.isCyclotomicExtension 7 ℚ
    let ζ : CyclotomicField 7 ℚ := IsCyclotomicExtension.zeta 7 ℚ (CyclotomicField 7 ℚ)
    let hζ : IsPrimitiveRoot ζ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ (CyclotomicField 7 ℚ)
    let K : IntermediateField ℚ (CyclotomicField 7 ℚ) := maxRealCyclotomicSubfield ζ
    let hu : orderOf ((5 : ℕ) : ZMod 7) = 7 - 1 := orderOf_five_zmod_seven
    Module.finrank ℚ K = 3 ∧
      Odd (Module.finrank ℚ K) ∧
      IsPrimitiveRoot ((9 : ℤ) : ZMod 7) (Module.finrank ℚ K) ∧
      traceFormMin 7 K (submoduleMp K hζ 5 hu 9) = 49 ∧
      ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ 5 hu 9)) = 1 / 8 ∧
      ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ 5 hu 9)) <
        (2 * (7 : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
          ((2 : ℝ) ^ Module.finrank ℚ K * (7 : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
            ((submoduleMp K hζ 5 hu 9).cardQuot : ℝ)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let _ : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  let ζ : CyclotomicField 7 ℚ := IsCyclotomicExtension.zeta 7 ℚ (CyclotomicField 7 ℚ)
  let hζ : IsPrimitiveRoot ζ 7 := IsCyclotomicExtension.zeta_spec 7 ℚ (CyclotomicField 7 ℚ)
  let K : IntermediateField ℚ (CyclotomicField 7 ℚ) := maxRealCyclotomicSubfield ζ
  let hu : orderOf ((5 : ℕ) : ZMod 7) = 7 - 1 := orderOf_five_zmod_seven
  have hs3 : Module.finrank ℚ K = 3 := by
    have hf := finrank_maxRealCyclotomicSubfield (p := 7) hζ (by decide)
    norm_num at hf; exact hf
  have hodd : Odd (Module.finrank ℚ K) := hs3 ▸ ⟨1, rfl⟩
  have hα : IsPrimitiveRoot ((9 : ℤ) : ZMod 7) (Module.finrank ℚ K) :=
    hs3 ▸ isPrimitiveRoot_nine_zmod_seven
  let e : Fin (Module.finrank ℚ K) ≃ Fin 3 := finCongr hs3
  let a : Fin (Module.finrank ℚ K) → ℤ := fun k ↦ ![1, 2, 4] (e k)
  have hsum1 : (∑ k, a k) = 7 := by
    rw [Fintype.sum_equiv e a ![1, 2, 4] (fun _ ↦ rfl), Fin.sum_univ_three]; norm_num
  have hsum2 : (∑ k, a k ^ 2) = 21 := by
    rw [Fintype.sum_equiv e (fun k ↦ a k ^ 2) (fun k ↦ (![1, 2, 4] k) ^ 2) (fun _ ↦ rfl),
      Fin.sum_univ_three]; norm_num
  have ha_ne : a ≠ 0 := fun h0 ↦ by have := congrFun h0 (e.symm 0); simp [a] at this
  have ha_mem : a ∈ vecSubmoduleMp 7 (Module.finrank ℚ K) 9 := by
    rw [mem_vecSubmoduleMp_iff]; intro i hi
    have hdot : a ⬝ᵥ muVec (Module.finrank ℚ K) 9 i =
        ∑ j : Fin 3, ![1, 2, 4] j * (9 : ℤ) ^ ((j : ℕ) * (i : ℕ)) := by
      rw [dotProduct]
      exact Fintype.sum_equiv e _ _ fun k ↦ by rw [muVec_apply, finCongr_apply_coe]
    rw [hdot]
    rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with hi0 | hi1
    · rw [hi0, Fin.sum_univ_three]; norm_num
    · rw [hi1, Fin.sum_univ_three]; norm_num
  have ha_tr : traceFormVec 7 (Module.finrank ℚ K) a = 49 := by
    rw [traceFormVec_def, hsum1, hsum2, hs3]; norm_num
  let x : 𝓞 K := coordIso K hζ 5 hu a
  have hx_mem : x ∈ submoduleMp K hζ 5 hu 9 :=
    (mem_submoduleMp_iff K hζ 5 hu 9).mpr (by simpa [x] using ha_mem)
  have hx_ne : x ≠ 0 := fun h0 ↦ ha_ne (by simpa [x] using congrArg (coordIso K hζ 5 hu).symm h0)
  have hmin_eq : traceFormMin 7 K (submoduleMp K hζ 5 hu 9) = 49 := by
    refine le_antisymm ?_ ?_
    · have hle := (le_traceFormMin_iff 7 K (submoduleMp K hζ 5 hu 9)).mp le_rfl x hx_mem hx_ne
      have htr := traceFormVec_eq_trace_mul_conj K hζ 5 hu a; rw [ha_tr] at htr
      have htrR : (Algebra.trace ℚ K ((x : K) * conjSubfield 7 K (x : K)) : ℝ) = 49 := by
        exact_mod_cast htr.symm
      linarith
    · linarith [sq_le_traceFormMin_submoduleMp K hζ 5 hu hα,
        show ((7 : ℕ) : ℝ) ^ 2 = 49 by norm_num]
  have hcard : (submoduleMp K hζ 5 hu 9).cardQuot = 49 := by
    rw [cardQuot_submoduleMp_odd K hζ 5 hu hα hodd, hs3]; norm_num
  have hcd_eq : ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ 5 hu 9)) = 1 / 8 := by
    rw [centerDensity_canonicalLattice_eq_of_isCyclotomic 7 K (submoduleMp K hζ 5 hu 9),
      hmin_eq, hcard, hs3, Nat.cast_ofNat]
    have h49 : (49 : ℝ) ^ ((3 : ℝ) / 2) = 343 := by
      rw [show (49 : ℝ) = (7 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h49, show ((3 : ℝ) - 1) / 2 = (1 : ℝ) by ring, Real.rpow_one]; norm_num
  have hcd_lt : ZLattice.centerDensity (canonicalLattice K (submoduleMp K hζ 5 hu 9)) <
      (2 * (7 : ℝ) ^ 2) ^ ((Module.finrank ℚ K : ℝ) / 2) /
        ((2 : ℝ) ^ Module.finrank ℚ K * (7 : ℝ) ^ (((Module.finrank ℚ K : ℝ) - 1) / 2) *
          ((submoduleMp K hζ 5 hu 9).cardQuot : ℝ)) := by
    rw [centerDensity_canonicalLattice_eq_of_isCyclotomic 7 K (submoduleMp K hζ 5 hu 9),
      hmin_eq, hcard, hs3]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num))
      (by positivity)
  exact ⟨hs3, hodd, hα, hmin_eq, hcd_eq, hcd_lt⟩

end ConcreteCounterexampleAtSeven

end Papers.arxiv_2608_17056
