module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.IntegralLattice.ReedSolomonLattice.Basic
public import Papers.arxiv_2610_14380.ExplicitCraigPolyTime
public import Papers.arxiv_2610_14380.LpLattice

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.NumberTheory.IntegralLattice.ReedSolomonLattice.WanDensity
import Papers.arxiv_2610_14380.BinomialAsymptotics

/-!
# Constructions of Exact Locally Dense Lattices and Large Kissing Numbers from Craig Lattices

This file formalizes Section 2.4, Section 4.1, Section 4.2, Appendix C, and Theorem 1.1(1) of
Bennett, Hhan, Li, and Stephens-Davidowitz, "Lattices with Large Kissing Number from Local
Density", arXiv:2610.14380 (2026-10-09):

- **Section 2.4 (`def:craig`, `thm:minimum bound`, `def:RS`)**: rank and $\ell_p$ minimum-distance
  lower bounds $\lambda_1^{(p)}(A_{q-1}^{(m)}) \ge (2 m)^{1/p}$ and
  $\lambda_1^{(p)}(\mathcal{L}_{q, k}) \ge (2 k)^{1/p}$ for Craig and Reed–Solomon lattices.
- **Section 4.1 (`thm:craig`, `cor:craig kn`, `rmk:padding`, `thm:kn-lower-bounds-main` item 1)**:
  pigeonhole construction of a boolean target $\vec{t} \in \{0, 1\}^q$ making
  $(A_{q-1}^{(m)}, \vec{t})$ simultaneously $(p, q - 1, \Omega(e^{\sqrt{q}} q^{3/4}))$-exact
  locally dense for all $p \ge 1$, the resulting rank-$q$ lattice
  $A_{q-1}^{(m)} + \mathbb{Z}\vec{t}$ with $\kappa_p \ge \Omega(e^{\sqrt{q}} q^{3/4})$, and the
  Prime-Number-Theorem padded rank-$n$ construction in $\mathbb{R}^n$ achieving
  $\kappa_p(\mathcal{L}) \ge e^{\sqrt{n} - o(\sqrt{n})}$ for all $p \ge 1$.
- **Section 4.2 & Appendix C (`thm:locally dense construction`, `cor:refinement of wan`,
  `thm: Wan locally dense to Craig`, `cor:explicit-construction`, Remark 4.8)**: Wan's
  Reed–Solomon binary-coset bound, its $k = \lfloor \alpha q^{1/4} / 2 \rfloor$ endpoint refinement,
  and the resulting deterministic $\mathrm{poly}(q)$-time / $\mathrm{poly}(n)$-time explicit
  Craig-lattice family achieving
  $\kappa_p(A_{q-1}^{(k)} + \mathbb{Z}\vec{y}) \ge 2^{\Omega(q^{1/4} \log q)}$
  and $\kappa_p(n) \ge 2^{\Omega(n^{1/4} \log n)}$ simultaneously for all $p \ge 1$ under the
  explicit Wan preprint `Prop` hypotheses (`WanBinaryCosetEventuallyGeHypothesis` and
  `WanBinaryCosetTwoMulBoundHypothesis`).

## Main declarations

- `isRankLattice_rsLattice`, `isRankLattice_craigLattice`, `minDist_rsLattice_ge`,
  `minDist_craigLattice_ge`.
- `exists_craig_target_simultaneous_exact`, `exists_const_craig_isExactLocallyDense`,
  `exists_craig_kissingNumber_ge`, `exists_subexponential_kissingNumber_lattice`,
  `exists_simultaneous_subexponential_kissingNumber_lattice`.
- `wan_rsLattice_local_density`, `wan_rsLattice_endpoint_refinement`,
  `wan_craigLattice_isExactLocallyDense`, `wan_explicit_craigLattice_kissingNumber_ge`,
  `wan_explicit_craigLattice_kissingNumber_ge_polyTime`,
  `wan_explicit_maxKissingNumber_eventually_ge`,
  `wan_explicit_maxKissingNumber_eventually_ge_polyTime`.

## Source correspondence

- Definition 2.7, Theorem 2.8:
  `isRankLattice_craigLattice`, `isRankLattice_rsLattice`, `minDist_craigLattice_ge`.
- Theorem 4.1: `exists_craig_target_simultaneous_exact`,
  `exists_const_craig_isExactLocallyDense`.
- Corollary 4.2: `exists_craig_kissingNumber_ge`.
- Remark 4.3, Theorem 1.1 (item 1):
  `exists_subexponential_kissingNumber_lattice`,
  `exists_simultaneous_subexponential_kissingNumber_lattice`.
- Theorem 4.4: `wan_rsLattice_local_density`.
- Theorem 4.5: `wan_rsLattice_endpoint_refinement`.
- Theorem 4.6: `wan_craigLattice_isExactLocallyDense`.
- Corollary 4.7: `wan_explicit_craigLattice_kissingNumber_ge`,
  `wan_explicit_craigLattice_kissingNumber_ge_polyTime`,
  `wan_explicit_maxKissingNumber_eventually_ge`,
  `wan_explicit_maxKissingNumber_eventually_ge_polyTime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14380

open Filter Asymptotics PaperLib.ReedSolomonLattice
open scoped Topology BigOperators Matrix

/-! ### Section 2.4: Rank and Minimum Distance of Reed–Solomon and Craig Lattices -/

section MinimumBounds

/-- The Reed–Solomon lattice $\mathcal{L}_{q, m} \subseteq \mathbb{R}^q$ has rank $q$. -/
theorem isRankLattice_rsLattice (q m : ℕ) : IsRankLattice q (rsLattice q m) := by
  rw [isRankLattice_def]
  exact ⟨discreteTopology_rsLattice q m, finrank_rsLattice q m⟩

/-- The Craig lattice $A_{q-1}^{(m)} \subseteq \mathbb{R}^q$ has rank $q - 1$. -/
theorem isRankLattice_craigLattice (q m : ℕ) : IsRankLattice (q - 1) (craigLattice q m) := by
  rw [isRankLattice_def]
  exact ⟨discreteTopology_craigLattice q m, finrank_craigLattice q m⟩

/-- Minimum distance of the Reed–Solomon lattice (Theorem 4.4, item 1):
for any prime $q$, $1 \le p$, and $1 \le k$ with $2 k \le q$,
$\lambda_1^{(p)}(\mathcal{L}_{q, k}) \ge (2 k)^{1/p}$. -/
theorem minDist_rsLattice_ge {q k : ℕ} (hq : q.Prime) {p : ℝ} (hp : 1 ≤ p)
    (hk : 1 ≤ k) (hkq : 2 * k ≤ q) :
    (2 * (k : ℝ)) ^ (1 / p) ≤ minDist p (rsLattice q k) := by
  have hp0 : 0 < p := by linarith
  have hrank : IsRankLattice q (rsLattice q k) := isRankLattice_rsLattice q k
  have hne : rsLattice q k ≠ ⊥ := hrank.ne_bot (by omega)
  obtain ⟨v, hvL, hv0, hveq⟩ := exists_mem_lpNorm_eq_minDist hp0 hrank.isLattice hne
  rw [← hveq, lpNorm_def]
  exact rpow_sum_abs_rpow_ge_of_mem_rsLattice hq hk hkq hp hvL hv0

/-- Minimum distance of the Craig lattice:
for any prime $q$, $1 \le p$, and $1 \le m$ with $2 m \le q$,
$\lambda_1^{(p)}(A_{q-1}^{(m)}) \ge (2 m)^{1/p}$. -/
theorem minDist_craigLattice_ge {q m : ℕ} (hq : q.Prime) {p : ℝ} (hp : 1 ≤ p)
    (hm : 1 ≤ m) (hmq : 2 * m ≤ q) :
    (2 * (m : ℝ)) ^ (1 / p) ≤ minDist p (craigLattice q m) := by
  have hp0 : 0 < p := by linarith
  have hrank : IsRankLattice (q - 1) (craigLattice q m) := isRankLattice_craigLattice q m
  have hq2 : 2 ≤ q := by omega
  have hne : craigLattice q m ≠ ⊥ := hrank.ne_bot (by omega)
  obtain ⟨v, hvL, hv0, hveq⟩ := exists_mem_lpNorm_eq_minDist hp0 hrank.isLattice hne
  rw [← hveq, lpNorm_def]
  exact rpow_sum_abs_rpow_ge_of_mem_craigLattice hq hm hmq hp hvL hv0

end MinimumBounds

/-! ### Helper: Exact Local Density of Craig Lattice with Equal-Weight Boolean Coset Peers -/

section BooleanTargetCore

private lemma lpNorm_binary_of_sum_eq {q h : ℕ} {p : ℝ} (hp : 0 < p) {s : Fin q → ℝ}
    (hs01 : ∀ i, s i = 0 ∨ s i = 1) (hsum : ∑ i : Fin q, s i = (h : ℝ)) :
    lpNorm p s = (h : ℝ) ^ (1 / p) := by
  rw [lpNorm_def]
  congr 1
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hs01 i with hi | hi
  · rw [hi, abs_zero, Real.zero_rpow hp.ne']
  · rw [hi, abs_one, Real.one_rpow]

private lemma craigLattice_dist_zsmul_ge_of_sum_eq {q m h : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hh : 1 ≤ h) {t : Fin q → ℝ} (ht_int : ∃ tv : Fin q → ℤ, ∀ i, t i = (tv i : ℝ))
    (ht_sum : ∑ i : Fin q, t i = (h : ℝ)) {z : ℤ} (hz : z ≠ 0) :
    (h : ℝ) ^ (1 / p) ≤ distToLattice p (z • t) (craigLattice q m) := by
  have hp0 : 0 < p := by linarith
  have hL : IsLattice (craigLattice q m) := (isRankLattice_craigLattice q m).isLattice
  obtain ⟨w, hwL, hweq⟩ := exists_mem_lpNorm_sub_eq_distToLattice hp (z • t) hL
  rw [← hweq]
  obtain ⟨wv, hwv, _, _⟩ := mem_craigLattice_iff.mp hwL
  obtain ⟨tv, htv⟩ := ht_int
  let u : Fin q → ℤ := fun i ↦ wv i - z * tv i
  have hsub : ∀ i : Fin q, (w - z • t) i = (u i : ℝ) := fun i ↦ by
    simp [u, hwv i, htv i, zsmul_eq_mul]
  have hsum_w : ∑ i : Fin q, w i = 0 := sum_eq_zero_of_mem_craigLattice hwL
  have hsum_sub : ∑ i : Fin q, (w - z • t) i = -(z : ℝ) * (h : ℝ) := by
    have hzt : ∀ i : Fin q, (w - z • t) i = w i - (z : ℝ) * t i := fun i ↦ by
      simp [zsmul_eq_mul]
    simp_rw [hzt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_w, ht_sum, zero_sub, neg_mul]
  have habs_sum : (h : ℝ) ≤ |∑ i : Fin q, (w - z • t) i| := by
    rw [hsum_sub, neg_mul, abs_neg, abs_mul, abs_of_nonneg (a := (h : ℝ)) (Nat.cast_nonneg h)]
    have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have hh0 : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    nlinarith
  have hl1_le_lp : ∑ i : Fin q, |(w - z • t) i| ≤ ∑ i : Fin q, |(w - z • t) i| ^ p := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_ne (u i) 0 with hui | hui
    · rw [hsub i, hui, Int.cast_zero, abs_zero, Real.zero_rpow hp0.ne']
    · have hu1 : (1 : ℝ) ≤ |(w - z • t) i| := by
        rw [hsub i]
        exact_mod_cast Int.one_le_abs hui
      calc |(w - z • t) i|
          = |(w - z • t) i| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |(w - z • t) i| ^ p := Real.rpow_le_rpow_of_exponent_le hu1 hp
  have hpow_ge : (h : ℝ) ≤ (lpNorm p (w - z • t)) ^ p := by
    rw [lpNorm_rpow hp0]
    exact habs_sum.trans ((Finset.abs_sum_le_sum_abs _ _).trans hl1_le_lp)
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg h) hpow_ge (one_div_pos.mpr hp0).le
  rwa [← Real.rpow_mul (lpNorm_nonneg p _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow

/-- Core criterion turning a set `P` of weight-`2m` boolean vectors in `A_{q-1}^{(m)} + t` into a
simultaneous `(p, q - 1, |P|)`-exact locally dense lattice for all `p ≥ 1`. -/
private theorem isExactLocallyDense_craigLattice_of_booleanPeers {q m : ℕ}
    (hq : q.Prime) (hq2 : 2 ≤ q) (hm1 : 1 ≤ m) (hmq : 2 * m ≤ q)
    {t : Fin q → ℝ} (ht01 : ∀ i, t i = 0 ∨ t i = 1) (ht_sum : ∑ i : Fin q, t i = (2 * m : ℝ))
    {P : Set (Fin q → ℝ)}
    (hP : ∀ s ∈ P, t - s ∈ craigLattice q m ∧ (∀ i, s i = 0 ∨ s i = 1) ∧
      ∑ i : Fin q, s i = (2 * m : ℝ))
    {p : ℝ} (hp : 1 ≤ p) :
    IsExactLocallyDense p (q - 1) P.ncard (craigLattice q m) t := by
  have hp0 : 0 < p := by linarith
  have hrank : IsRankLattice (q - 1) (craigLattice q m) := isRankLattice_craigLattice q m
  have ht_int : ∃ tv : Fin q → ℤ, ∀ i, t i = (tv i : ℝ) := by
    refine ⟨fun i ↦ if t i = 1 then 1 else 0, fun i ↦ ?_⟩
    rcases ht01 i with hi | hi <;> simp [hi]
  have ht_not_mem : t ∉ craigLattice q m := fun htL ↦ by
    have h0 := sum_eq_zero_of_mem_craigLattice htL
    rw [ht_sum] at h0
    have hm_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
    linarith
  have hdist_ge : ((2 * m : ℕ) : ℝ) ^ (1 / p) ≤ distToLattice p t (craigLattice q m) := by
    simpa only [one_smul, Nat.cast_mul, Nat.cast_ofNat] using
      craigLattice_dist_zsmul_ge_of_sum_eq (m := m) (h := 2 * m) hp (by omega) ht_int
        (by simpa using ht_sum) one_ne_zero
  have hdist_le : distToLattice p t (craigLattice q m) ≤ ((2 * m : ℕ) : ℝ) ^ (1 / p) := by
    have h0 : (0 : Fin q → ℝ) ∈ craigLattice q m := (craigLattice q m).zero_mem
    have hle := distToLattice_le_lpNorm_sub p t h0
    rw [zero_sub, lpNorm_neg] at hle
    have htnorm : lpNorm p t = ((2 * m : ℕ) : ℝ) ^ (1 / p) :=
      lpNorm_binary_of_sum_eq hp0 ht01 (by simpa using ht_sum)
    rwa [htnorm] at hle
  have hdist_eq : distToLattice p t (craigLattice q m) = ((2 * m : ℕ) : ℝ) ^ (1 / p) :=
    le_antisymm hdist_le hdist_ge
  have hsub_inj : Function.Injective (fun s : Fin q → ℝ ↦ t - s) := fun s₁ s₂ h ↦ by
    funext i
    have hi := congr_fun h i
    simp only [Pi.sub_apply] at hi
    linarith
  have himg_sub : (fun s ↦ t - s) '' P ⊆ cvpSet p t (craigLattice q m) := by
    rintro _ ⟨s, hsP, rfl⟩
    obtain ⟨htsL, hs01, hssum⟩ := hP s hsP
    rw [cvpSet_def]
    refine ⟨htsL, ?_⟩
    have hdiff : t - s - t = -s := by abel
    rw [hdiff, lpNorm_neg, hdist_eq]
    exact lpNorm_binary_of_sum_eq hp0 hs01 (by simpa using hssum)
  have hcvp_card : P.ncard ≤ (cvpSet p t (craigLattice q m)).ncard := by
    calc P.ncard
        = ((fun s ↦ t - s) '' P).ncard := (Set.ncard_image_of_injective P hsub_inj).symm
      _ ≤ (cvpSet p t (craigLattice q m)).ncard :=
          Set.ncard_le_ncard himg_sub (cvpSet_finite hp t hrank.isLattice)
  have hdist_le_min : distToLattice p t (craigLattice q m) ≤ minDist p (craigLattice q m) := by
    rw [hdist_eq]
    simpa using minDist_craigLattice_ge hq hp hm1 hmq
  have hmult : ∀ k : ℤ, k • t ∈ craigLattice q m ∨
      distToLattice p t (craigLattice q m) ≤ distToLattice p (k • t) (craigLattice q m) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Or.inl (by simp)
    · right
      rw [hdist_eq]
      exact craigLattice_dist_zsmul_ge_of_sum_eq (m := m) (h := 2 * m) hp (by omega) ht_int
        (by simpa using ht_sum) hk0
  rw [isExactLocallyDense_def]
  exact ⟨hp, by omega, hrank, ht_not_mem, hcvp_card, hdist_le_min, hmult⟩

/-- Adding a vector `t` of nonzero coordinate sum to `craigLattice q m` yields a rank-`q` lattice
in `ℝ^q`. -/
private theorem isRankLattice_craigLattice_sup_zspan {q m N : ℕ} {p : ℝ} {t : Fin q → ℝ}
    (h : IsExactLocallyDense p (q - 1) N (craigLattice q m) t)
    (ht_sum_ne : ∑ i : Fin q, t i ≠ 0) :
    IsRankLattice q (craigLattice q m ⊔ Submodule.span ℤ {t}) := by
  have hL : IsLattice (craigLattice q m ⊔ Submodule.span ℤ {t}) :=
    isLattice_sup_zspan_of_isExactLocallyDense h
  have hbounds := finrank_sup_zspan_bounds h
  rw [isExactLocallyDense_def] at h
  have hq1 : 1 ≤ q - 1 := h.2.1
  let M : Submodule ℤ (Fin q → ℝ) := craigLattice q m ⊔ Submodule.span ℤ {t}
  have hdiscM : DiscreteTopology M := isLattice_def M |>.mp hL
  have hdiscC : DiscreteTopology (craigLattice q m) := discreteTopology_craigLattice q m
  have hnot_span : t ∉ Submodule.span ℝ (craigLattice q m : Set (Fin q → ℝ)) := by
    intro ht_sp
    let H : Submodule ℝ (Fin q → ℝ) :=
      { carrier := {x : Fin q → ℝ | ∑ i : Fin q, x i = 0}
        zero_mem' := by simp
        add_mem' := fun {x y} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) ↦ by
          change ∑ i, (x + y) i = 0
          simp [Finset.sum_add_distrib, hx, hy]
        smul_mem' := fun c {x} (hx : ∑ i, x i = 0) ↦ by
          change ∑ i, (c • x) i = 0
          simp [← Finset.mul_sum, hx] }
    have hle : Submodule.span ℝ (craigLattice q m : Set (Fin q → ℝ)) ≤ H := by
      rw [Submodule.span_le]
      intro x hx
      exact sum_eq_zero_of_mem_craigLattice hx
    exact ht_sum_ne (hle ht_sp)
  have hstrict : Submodule.span ℝ (craigLattice q m : Set (Fin q → ℝ)) <
      Submodule.span ℝ (M : Set (Fin q → ℝ)) := by
    refine lt_of_le_of_ne (Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)) ?_
    intro heq
    apply hnot_span
    rw [heq]
    exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.subset_span rfl))
  have hlt_real :
      Module.finrank ℝ (Submodule.span ℝ (craigLattice q m : Set (Fin q → ℝ))) <
        Module.finrank ℝ (Submodule.span ℝ (M : Set (Fin q → ℝ))) :=
    Submodule.finrank_lt_finrank_of_lt hstrict
  have hspC : Submodule.span ℤ (craigLattice q m : Set (Fin q → ℝ)) = craigLattice q m :=
    Submodule.span_eq _
  have hspM : Submodule.span ℤ (M : Set (Fin q → ℝ)) = M := Submodule.span_eq _
  have hdiscC' : DiscreteTopology (Submodule.span ℤ (craigLattice q m : Set (Fin q → ℝ))) := by
    rwa [hspC]
  have hdiscM' : DiscreteTopology (Submodule.span ℤ (M : Set (Fin q → ℝ))) := by
    rwa [hspM]
  have eqC := Real.finrank_eq_int_finrank_of_discrete
    (s := (craigLattice q m : Set (Fin q → ℝ))) hdiscC'
  rw [Set.finrank, Set.finrank, (LinearEquiv.ofEq _ _ hspC).finrank_eq,
    finrank_craigLattice q m] at eqC
  have eqM := Real.finrank_eq_int_finrank_of_discrete (s := (M : Set (Fin q → ℝ))) hdiscM'
  rw [Set.finrank, Set.finrank, (LinearEquiv.ofEq _ _ hspM).finrank_eq] at eqM
  have hboundsM : q - 1 ≤ Module.finrank ℤ M ∧ Module.finrank ℤ M ≤ q - 1 + 1 := hbounds
  have hrankM : Module.finrank ℤ M = q := by omega
  rw [isRankLattice_def]
  exact ⟨hdiscM, hrankM⟩

end BooleanTargetCore

/-! ### Section 4.1: Subexponential Kissing Number for All $p \ge 1$ from Craig Lattices -/

section CraigPigeonhole

private lemma m_bounds_of_five_le {q : ℕ} (hq5 : 5 ≤ q) :
    1 ≤ Nat.floor (Real.sqrt q / 2) ∧ 2 * Nat.floor (Real.sqrt q / 2) ≤ q := by
  have hm1 : 1 ≤ Nat.floor (Real.sqrt q / 2) := by
    rw [Nat.le_floor_iff (by positivity)]
    have h4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
    have h2 : (2 : ℝ) ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have h2m : 2 * Nat.floor (Real.sqrt q / 2) ≤ q := by
    have hfl : (Nat.floor (Real.sqrt q / 2) : ℝ) ≤ Real.sqrt q / 2 :=
      Nat.floor_le (by positivity)
    have hsq : Real.sqrt q ≤ (q : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg q)]
    have hle : ((2 * Nat.floor (Real.sqrt q / 2) : ℕ) : ℝ) ≤ (q : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hle
  exact ⟨hm1, h2m⟩

/-- Exact binomial-pigeonhole form of Theorem 4.1:
for every prime $q \ge 5$, setting $m = \lfloor \sqrt{q} / 2 \rfloor$, there exists a boolean
target $\vec{t} \in \{0, 1\}^q$ (of Hamming weight $2m$) and $N \ge \binom{q}{2m} / q^{m - 1}$
such that $(A_{q-1}^{(m)}, \vec{t})$ is $(p, q - 1, N)$-exact locally dense simultaneously for
every $p \ge 1$. -/
theorem exists_craig_target_simultaneous_exact {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    let m : ℕ := Nat.floor (Real.sqrt q / 2)
    ∃ (t : Fin q → ℝ) (N : ℕ),
      (∀ i, t i = 0 ∨ t i = 1) ∧
      ∑ i : Fin q, t i = (2 * m : ℝ) ∧
      (Nat.choose q (2 * m) : ℝ) / ((q : ℝ) ^ (m - 1)) ≤ (N : ℝ) ∧
      ∀ p : ℝ, 1 ≤ p → IsExactLocallyDense p (q - 1) N (craigLattice q m) t := by
  classical
  intro m
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hm1, h2mq⟩ := m_bounds_of_five_le hq5
  let W : Finset (Finset (Fin q)) := (Finset.univ : Finset (Fin q)).powersetCard (2 * m)
  let syn : Finset (Fin q) → (Fin (m - 1) → ZMod q) := fun S j ↦
    ∑ i ∈ S, (((i.1 + 1 : ℕ) : ZMod q) ^ (j.1 + 1))
  let cod : Finset (Fin (m - 1) → ZMod q) := Finset.univ
  have hcod_ne : cod.Nonempty := Finset.univ_nonempty
  have hcod_card : cod.card = q ^ (m - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hW_card : W.card = Nat.choose q (2 * m) := by
    simp [W, Finset.card_powersetCard]
  have hpart : W.card = ∑ y ∈ cod, (W.filter fun S ↦ syn S = y).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  obtain ⟨y, _, hy_max⟩ :=
    Finset.exists_max_image cod (fun y ↦ (W.filter fun S ↦ syn S = y).card) hcod_ne
  let F : Finset (Finset (Fin q)) := W.filter fun S ↦ syn S = y
  have hF_mul : Nat.choose q (2 * m) ≤ F.card * q ^ (m - 1) := by
    calc Nat.choose q (2 * m)
        = ∑ y' ∈ cod, (W.filter fun S ↦ syn S = y').card := by rw [← hW_card, hpart]
      _ ≤ ∑ _y' ∈ cod, F.card := Finset.sum_le_sum fun y' hy' ↦ hy_max y' hy'
      _ = cod.card * F.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = F.card * q ^ (m - 1) := by rw [hcod_card, mul_comm]
  have hchoose_pos : 0 < Nat.choose q (2 * m) := Nat.choose_pos h2mq
  have hF_pos : 0 < F.card := by
    by_contra h0
    have hF0 : F.card = 0 := by omega
    rw [hF0, zero_mul] at hF_mul
    omega
  obtain ⟨S₀, hS₀F⟩ := Finset.card_pos.mp hF_pos
  let ind : Finset (Fin q) → (Fin q → ℝ) := fun S i ↦ if i ∈ S then 1 else 0
  have hind_inj : Function.Injective ind := fun S₁ S₂ h ↦ by
    ext i
    have hi := congr_fun h i
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [ind, h1, h2] at hi ⊢
  have hind_01 : ∀ S i, ind S i = 0 ∨ ind S i = 1 := fun S i ↦ by
    by_cases hi : i ∈ S <;> simp [ind, hi]
  have hind_sum : ∀ S ∈ W, ∑ i : Fin q, ind S i = (2 * m : ℝ) := fun S hSW ↦ by
    have hcardS : S.card = 2 * m := (Finset.mem_powersetCard.mp hSW).2
    simp only [ind, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, hcardS, Nat.cast_mul, Nat.cast_ofNat]
  let P : Set (Fin q → ℝ) := ind '' (F : Set (Finset (Fin q)))
  have hP_card : P.ncard = F.card := by
    rw [Set.ncard_image_of_injective _ hind_inj, Set.ncard_coe_finset]
  have hdiv_le : (Nat.choose q (2 * m) : ℝ) / ((q : ℝ) ^ (m - 1)) ≤ (P.ncard : ℝ) := by
    have hqp : 0 < (q : ℝ) ^ (m - 1) := by positivity
    rw [div_le_iff₀ hqp, hP_card]
    exact_mod_cast hF_mul
  have hS₀W : S₀ ∈ W := (Finset.mem_filter.mp hS₀F).1
  have hS₀syn : syn S₀ = y := (Finset.mem_filter.mp hS₀F).2
  refine ⟨ind S₀, P.ncard, hind_01 S₀, hind_sum S₀ hS₀W, hdiv_le, fun p hp ↦ ?_⟩
  refine isExactLocallyDense_craigLattice_of_booleanPeers hq (by omega) hm1 h2mq
    (hind_01 S₀) (hind_sum S₀ hS₀W) ?_ hp
  rintro _ ⟨S, hSF, rfl⟩
  have hSW : S ∈ W := (Finset.mem_filter.mp hSF).1
  have hSsyn : syn S = y := (Finset.mem_filter.mp hSF).2
  refine ⟨?_, hind_01 S, hind_sum S hSW⟩
  rw [mem_craigLattice_iff]
  let v : Fin q → ℤ := fun i ↦ (if i ∈ S₀ then 1 else 0) - (if i ∈ S then 1 else 0)
  have hv_cast : ∀ i : Fin q, (ind S₀ - ind S) i = (v i : ℝ) := fun i ↦ by
    by_cases h0 : i ∈ S₀ <;> by_cases h1 : i ∈ S <;> simp [ind, v, h0, h1]
  have hv_sum : ∑ i : Fin q, v i = 0 := by
    have hreal : ((∑ i : Fin q, v i : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sum]
      calc ∑ i : Fin q, (v i : ℝ)
          = ∑ i : Fin q, (ind S₀ i - ind S i) :=
            Finset.sum_congr rfl fun i _ ↦ (hv_cast i).symm
        _ = ∑ i : Fin q, ind S₀ i - ∑ i : Fin q, ind S i := Finset.sum_sub_distrib _ _
        _ = (2 * m : ℝ) - (2 * m : ℝ) := by rw [hind_sum S₀ hS₀W, hind_sum S hSW]
        _ = 0 := sub_self _
    exact Int.cast_injective (hreal.trans Int.cast_zero.symm)
  refine ⟨v, hv_cast, hv_sum, fun j hj1 ↦ ?_⟩
  have hj_lt : j.1 - 1 < m - 1 := by omega
  let j' : Fin (m - 1) := ⟨j.1 - 1, hj_lt⟩
  have hj_eq : j'.1 + 1 = j.1 := by dsimp [j']; omega
  have hsyn_eq : syn S₀ j' = syn S j' := by rw [hS₀syn, hSsyn]
  have hterm : ∀ T : Finset (Fin q),
      ∑ i : Fin q, (((i.1 + 1 : ℕ) : ZMod q) ^ j.1) *
        ((if i ∈ T then (1 : ℤ) else 0) : ZMod q) = syn T j' := fun T ↦ by
    dsimp only [syn]
    rw [hj_eq]
    have h1 : ∀ i : Fin q,
        (((i.1 + 1 : ℕ) : ZMod q) ^ j.1) * ((if i ∈ T then (1 : ℤ) else 0) : ZMod q) =
          if i ∈ T then (((i.1 + 1 : ℕ) : ZMod q) ^ j.1) else 0 := fun i ↦ by
      by_cases hi : i ∈ T <;> simp [hi]
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc ∑ i : Fin q, (((i.1 + 1 : ℕ) : ZMod q) ^ j.1) * (v i : ZMod q)
      = ∑ i : Fin q, (((i.1 + 1 : ℕ) : ZMod q) ^ j.1) *
          ((if i ∈ S₀ then (1 : ℤ) else 0) : ZMod q) -
        ∑ i : Fin q, (((i.1 + 1 : ℕ) : ZMod q) ^ j.1) *
          ((if i ∈ S then (1 : ℤ) else 0) : ZMod q) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h0 : i ∈ S₀ <;> by_cases h1 : i ∈ S <;> simp [v, h0, h1]
    _ = syn S₀ j' - syn S j' := by rw [hterm S₀, hterm S]
    _ = 0 := sub_eq_zero.mpr hsyn_eq

/-- Asymptotic-constant form of Theorem 4.1:
there exists an absolute constant $c > 0$ such that for every prime $q \ge 5$ (with
$m = \lfloor \sqrt{q} / 2 \rfloor$), there exist $\vec{t} \in \{0, 1\}^q$ and
$N \ge c e^{\sqrt{q}} q^{3/4}$ making $(A_{q-1}^{(m)}, \vec{t})$ simultaneously
$(p, q - 1, N)$-exact locally dense for all $p \ge 1$. -/
theorem exists_const_craig_isExactLocallyDense :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, q.Prime → 5 ≤ q →
      let m : ℕ := Nat.floor (Real.sqrt q / 2)
      ∃ (t : Fin q → ℝ) (N : ℕ),
        (∀ i, t i = 0 ∨ t i = 1) ∧
        ∑ i : Fin q, t i = (2 * m : ℝ) ∧
        c * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ∧
        ∀ p : ℝ, 1 ≤ p → IsExactLocallyDense p (q - 1) N (craigLattice q m) t := by
  obtain ⟨c, hc, hbound⟩ := exists_const_mul_exp_sqrt_le_choose_div_pow
  refine ⟨c, hc, fun q hq hq5 ↦ ?_⟩
  obtain ⟨t, N, ht01, htsum, hN, hld⟩ := exists_craig_target_simultaneous_exact hq hq5
  exact ⟨t, N, ht01, htsum, (hbound q hq5).trans hN, hld⟩

/-- Corollary 4.2:
there exists an absolute constant $c > 0$ such that for every prime $q \ge 5$ (with
$m = \lfloor \sqrt{q} / 2 \rfloor$), there exists $\vec{t} \in \{0, 1\}^q$ such that
$A_{q-1}^{(m)} + \mathbb{Z}\vec{t} \subseteq \mathbb{R}^q$ is a rank-$q$ lattice satisfying
$\kappa_p(A_{q-1}^{(m)} + \mathbb{Z}\vec{t}) \ge c e^{\sqrt{q}} q^{3/4}$ for all $p \ge 1$. -/
theorem exists_craig_kissingNumber_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, q.Prime → 5 ≤ q →
      let m : ℕ := Nat.floor (Real.sqrt q / 2)
      ∃ t : Fin q → ℝ,
        (∀ i, t i = 0 ∨ t i = 1) ∧
        IsRankLattice q (craigLattice q m ⊔ Submodule.span ℤ {t}) ∧
        ∀ p : ℝ, 1 ≤ p →
          c * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) ≤
            (kissingNumber p (craigLattice q m ⊔ Submodule.span ℤ {t}) : ℝ) := by
  obtain ⟨c, hc, hex⟩ := exists_const_craig_isExactLocallyDense
  refine ⟨c, hc, fun q hq hq5 ↦ ?_⟩
  obtain ⟨hm1, _⟩ := m_bounds_of_five_le hq5
  obtain ⟨t, N, ht01, htsum, hN, hld⟩ := hex q hq hq5
  have htsum_ne : ∑ i : Fin q, t i ≠ 0 := by
    rw [htsum]
    positivity
  have hrank : IsRankLattice q (craigLattice q (Nat.floor (Real.sqrt q / 2)) ⊔
      Submodule.span ℤ {t}) :=
    isRankLattice_craigLattice_sup_zspan (hld 1 le_rfl) htsum_ne
  refine ⟨t, ht01, hrank, fun p hp ↦ ?_⟩
  have hkn := (kissingNumber_sup_zspan_ge_of_isExactLocallyDense (hld p hp)).2.2
  exact hN.trans (by exact_mod_cast hkn)

/-- Simultaneous-in-$p$ orthogonal padding in $\mathbb{R}^n$: given a rank-$q$ lattice
$L \subseteq \mathbb{R}^q$ ($1 \le q \le n$) whose $\ell_p$ minimum distance is bounded above by a
fixed constant $M > 0$ uniformly for all $p \ge 1$, appending $n - q$ orthogonal vectors of length
$2 M$ produces a single rank-$n$ lattice $L' \subseteq \mathbb{R}^n$ with
$\kappa_p(L') = \kappa_p(L)$ for all $p \ge 1$. -/
private theorem exists_simultaneous_rank_lattice_padding_eq_dim {q n : ℕ}
    (hq1 : 1 ≤ q) (hqn : q ≤ n) {L : Submodule ℤ (Fin q → ℝ)} (hL : IsRankLattice q L)
    {M : ℝ} (hM : 0 < M) (hmin_le : ∀ p : ℝ, 1 ≤ p → minDist p L ≤ M) :
    ∃ L' : Submodule ℤ (Fin n → ℝ),
      IsRankLattice n L' ∧ ∀ p : ℝ, 1 ≤ p → kissingNumber p L' = kissingNumber p L := by
  classical
  let k : ℕ := n - q
  let c : ℝ := 2 * M
  have hc0 : 0 < c := by linarith
  obtain ⟨B, hB, rfl⟩ := exists_basisMatrix_of_isRankLattice hL
  let e : Fin n ≃ Fin q ⊕ Fin k :=
    (finCongr (Nat.add_sub_of_le hqn).symm).trans finSumFinEquiv.symm
  let B' : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦
      match e i, e j with
      | Sum.inl i₁, Sum.inl j₁ => B i₁ j₁
      | Sum.inr i₂, Sum.inr j₂ => if i₂ = j₂ then c else 0
      | _, _ => 0
  have hsum_e : ∀ f : Fin n → ℝ,
      ∑ j : Fin n, f j =
        ∑ j₁ : Fin q, f (e.symm (Sum.inl j₁)) +
        ∑ j₂ : Fin k, f (e.symm (Sum.inr j₂)) := fun f ↦ by
    rw [← Fintype.sum_equiv e.symm (fun s ↦ f (e.symm s)) f (fun _ ↦ rfl),
      Fintype.sum_sum_type]
  have hB'li : LinearIndependent ℝ (fun j : Fin n ↦ B'.col j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ j₁ : Fin q, g (e.symm (Sum.inl j₁)) = 0 := by
      have hsum : ∑ j₁ : Fin q, g (e.symm (Sum.inl j₁)) • B.col j₁ = 0 := by
        funext i₁
        have hi := congr_fun hg (e.symm (Sum.inl i₁))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        rw [hsum_e] at hi
        simpa [B', Matrix.col_apply] using hi
      exact Fintype.linearIndependent_iff.mp hB _ hsum
    have h2 : ∀ j₂ : Fin k, g (e.symm (Sum.inr j₂)) = 0 := by
      intro j₂
      have hi := congr_fun hg (e.symm (Sum.inr j₂))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [hsum_e] at hi
      simp [B', Matrix.col_apply] at hi
      exact hi.resolve_right hc0.ne'
    intro j
    rcases hs : e j with j₁ | j₂
    · rw [(Equiv.eq_symm_apply e).mpr hs]; exact h1 j₁
    · rw [(Equiv.eq_symm_apply e).mpr hs]; exact h2 j₂
  let L' : Submodule ℤ (Fin n → ℝ) := colLatticeSubmodule B'
  refine ⟨L', isRankLattice_colLatticeSubmodule hB'li, fun p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hneL : colLatticeSubmodule B ≠ ⊥ := hL.ne_bot hq1
  let d : ℝ := minDist p (colLatticeSubmodule B)
  have hd_lt_c : d < c := by
    have hdM : d ≤ M := hmin_le p hp
    linarith
  let emb : (Fin q → ℝ) → (Fin n → ℝ) := fun x i ↦
    match e i with
    | Sum.inl i₁ => x i₁
    | Sum.inr _ => 0
  have hemb_zero : emb 0 = 0 := by funext i; dsimp [emb]; cases e i <;> rfl
  have hemb_inj : Function.Injective emb := fun x y hxy ↦ by
    funext i₁
    have := congr_fun hxy (e.symm (Sum.inl i₁))
    simpa [emb] using this
  have hemb_norm : ∀ x : Fin q → ℝ, lpNorm p (emb x) = lpNorm p x := fun x ↦ by
    rw [lpNorm_def, lpNorm_def]
    congr 1
    rw [hsum_e]
    simp [emb, Real.zero_rpow hp0.ne']
  have hmem_iff : ∀ w : Fin n → ℝ,
      w ∈ L' ↔ (fun i₁ : Fin q ↦ w (e.symm (Sum.inl i₁))) ∈ colLatticeSubmodule B ∧
        ∀ i₂ : Fin k, ∃ z : ℤ, w (e.symm (Sum.inr i₂)) = (z : ℝ) * c := by
    intro w
    rw [mem_colLatticeSubmodule_iff, mem_colLatticeSubmodule_iff]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨⟨fun j₁ ↦ z (e.symm (Sum.inl j₁)), ?_⟩, fun i₂ ↦
        ⟨z (e.symm (Sum.inr i₂)), ?_⟩⟩
      · funext i₁; simp only [Matrix.mulVec, dotProduct]; rw [hsum_e]; simp [B']
      · simp only [Matrix.mulVec, dotProduct]; rw [hsum_e]; simp [B', mul_comm]
    · rintro ⟨⟨z₁, hz₁⟩, hz₂⟩
      choose z₂ hz₂' using hz₂
      refine ⟨fun j ↦ match e j with | Sum.inl j₁ => z₁ j₁ | Sum.inr j₂ => z₂ j₂, ?_⟩
      funext i
      simp only [Matrix.mulVec, dotProduct]
      rw [hsum_e]
      rcases hi : e i with i₁ | i₂
      · rw [(Equiv.eq_symm_apply e).mpr hi]
        simpa [B', Matrix.mulVec, dotProduct] using congr_fun hz₁ i₁
      · rw [(Equiv.eq_symm_apply e).mpr hi]
        simpa [B', mul_comm] using (hz₂' i₂).symm
  have hemb_mem : ∀ v ∈ colLatticeSubmodule B, emb v ∈ L' := fun v hv ↦ by
    rw [hmem_iff]
    refine ⟨?_, fun _ ↦ ⟨0, by simp [emb]⟩⟩
    convert hv using 1
    funext i₁; simp [emb]
  have htail_ge : ∀ w : Fin n → ℝ,
      (∀ i₂ : Fin k, ∃ z : ℤ, w (e.symm (Sum.inr i₂)) = (z : ℝ) * c) →
      (∃ i₂ : Fin k, w (e.symm (Sum.inr i₂)) ≠ 0) → c ≤ lpNorm p w := by
    rintro w hw2 ⟨i₂, hi₂⟩
    obtain ⟨z, hz⟩ := hw2 i₂
    have hz0 : z ≠ 0 := fun h0 ↦ hi₂ (by simp [hz, h0])
    have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    have hle : c ≤ |w (e.symm (Sum.inr i₂))| := by
      rw [hz, abs_mul, abs_of_pos hc0]
      nlinarith
    exact hle.trans (abs_apply_le_lpNorm hp0 w _)
  have hrecon : ∀ w : Fin n → ℝ, (∀ i₂ : Fin k, w (e.symm (Sum.inr i₂)) = 0) →
      w = emb (fun i₁ ↦ w (e.symm (Sum.inl i₁))) := fun w htail ↦ by
    funext i
    rcases hi : e i with i₁ | i₂
    · rw [(Equiv.eq_symm_apply e).mpr hi]; simp [emb]
    · rw [(Equiv.eq_symm_apply e).mpr hi]; simpa [emb] using htail i₂
  have hminL' : minDist p L' = d := by
    refine minDist_eq_of_le_and_exists ?_ ?_
    · intro w hwL' hw0
      obtain ⟨hw1, hw2⟩ := (hmem_iff w).mp hwL'
      by_cases htail : ∃ i₂ : Fin k, w (e.symm (Sum.inr i₂)) ≠ 0
      · exact hd_lt_c.le.trans (htail_ge w hw2 htail)
      · push Not at htail
        let v : Fin q → ℝ := fun i₁ ↦ w (e.symm (Sum.inl i₁))
        have hwv : w = emb v := hrecon w htail
        have hv0 : v ≠ 0 := fun h0 ↦ hw0 (by rw [hwv, h0, hemb_zero])
        rw [hwv, hemb_norm v]
        exact minDist_le_lpNorm p hw1 hv0
    · obtain ⟨v, hvL, hv0, hvd⟩ := exists_mem_lpNorm_eq_minDist hp0 hL.isLattice hneL
      exact ⟨emb v, hemb_mem v hvL, fun h0 ↦ hv0 (hemb_inj (h0.trans hemb_zero.symm)),
        by rw [hemb_norm, hvd]⟩
  have hS_eq : shortestVectors p L' = emb '' shortestVectors p (colLatticeSubmodule B) := by
    ext w
    rw [shortestVectors_def, Set.mem_image]
    constructor
    · rintro ⟨hwL', hw0, hwnorm⟩
      rw [hminL'] at hwnorm
      obtain ⟨hw1, hw2⟩ := (hmem_iff w).mp hwL'
      have htail : ∀ i₂ : Fin k, w (e.symm (Sum.inr i₂)) = 0 := by
        by_contra h
        push Not at h
        linarith [htail_ge w hw2 h]
      let v : Fin q → ℝ := fun i₁ ↦ w (e.symm (Sum.inl i₁))
      have hwv : w = emb v := hrecon w htail
      refine ⟨v, ?_, hwv.symm⟩
      rw [shortestVectors_def]
      refine ⟨hw1, fun h0 ↦ hw0 (by rw [hwv, h0, hemb_zero]), ?_⟩
      rw [← hemb_norm v, ← hwv]; exact hwnorm
    · rintro ⟨v, hvS, rfl⟩
      rw [shortestVectors_def] at hvS
      rcases hvS with ⟨hvL, hv0, hvn⟩
      exact ⟨hemb_mem v hvL, fun h0 ↦ hv0 (hemb_inj (h0.trans hemb_zero.symm)),
        by rw [hemb_norm, hminL']; exact hvn⟩
  rw [kissingNumber_def, kissingNumber_def, hS_eq, Set.ncard_image_of_injective _ hemb_inj]

/-- Simultaneous-in-$p$ version of Theorem 1.1(1) & Remark 4.3:
there exists $\delta : \mathbb{N} \to \mathbb{R}$ with $\delta(n) = o(\sqrt{n})$ such that for
every $n \ge 1$, there exists a single rank-$n$ lattice $\mathcal{L} \subseteq \mathbb{R}^n$
achieving $\kappa_p(\mathcal{L}) \ge e^{\sqrt{n} - \delta(n)}$ simultaneously for all $p \ge 1$. -/
theorem exists_simultaneous_subexponential_kissingNumber_lattice :
    ∃ δ : ℕ → ℝ, δ =o[atTop] (fun n : ℕ ↦ Real.sqrt n) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ L : Submodule ℤ (Fin n → ℝ),
          IsRankLattice n L ∧
          ∀ p : ℝ, 1 ≤ p → Real.exp (Real.sqrt n - δ n) ≤ (kissingNumber p L : ℝ) := by
  obtain ⟨c, hc, hex_craig⟩ := exists_const_craig_isExactLocallyDense
  let δ : ℕ → ℝ := fun n ↦
    if n < 5 then Real.sqrt n
    else (Real.sqrt n - Real.sqrt (largestPrimeLE n)) - Real.log c
  have hδ_o : δ =o[atTop] (fun n : ℕ ↦ Real.sqrt n) := by
    have hconst : (fun _ : ℕ ↦ -Real.log c) =o[atTop] (fun n : ℕ ↦ Real.sqrt n) := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have htop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [htop.eventually_ge_atTop (|-Real.log c| / ε)] with n hn
      have hsq_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hsq_nn]
      exact (div_le_iff₀' hε).mp hn
    have hsum := sqrt_sub_sqrt_largestPrimeLE_isLittleO.add hconst
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 5] with n hn5
    have hnot : ¬ n < 5 := by omega
    simp [δ, hnot, sub_eq_add_neg]
  refine ⟨δ, hδ_o, fun n hn1 ↦ ?_⟩
  by_cases hn5 : n < 5
  · let L0 : Submodule ℤ (Fin n → ℝ) := colLatticeSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)
    have hli : LinearIndependent ℝ (fun j : Fin n ↦ (1 : Matrix (Fin n) (Fin n) ℝ).col j) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have hj := congr_fun hg j
      simpa [Matrix.col_apply, Matrix.one_apply] using hj
    have hL0 : IsRankLattice n L0 := isRankLattice_colLatticeSubmodule hli
    refine ⟨L0, hL0, fun p hp ↦ ?_⟩
    simp only [δ, hn5, ↓reduceIte, sub_self, Real.exp_zero]
    have hp0 : 0 < p := by linarith
    obtain ⟨v, hvL, hv0, hveq⟩ := exists_mem_lpNorm_eq_minDist hp0 hL0.isLattice (hL0.ne_bot hn1)
    have hvS : v ∈ shortestVectors p L0 := by
      rw [shortestVectors_def]
      exact ⟨hvL, hv0, hveq⟩
    have hfinS : (shortestVectors p L0).Finite := by
      refine (finite_inter_lpBall_zero hp0 hL0.isLattice (minDist p L0)).subset fun w hw ↦ ?_
      rw [shortestVectors_def] at hw
      exact ⟨hw.1, hw.2.2.le⟩
    have hpos : 1 ≤ kissingNumber p L0 := by
      rw [kissingNumber_def]
      exact Nat.succ_le_of_lt ((Set.ncard_pos hfinS).mpr ⟨v, hvS⟩)
    exact_mod_cast hpos
  · have hn_ge5 : 5 ≤ n := by omega
    let q : ℕ := largestPrimeLE n
    have hqp : q.Prime := largestPrimeLE_prime (by omega)
    have hq5 : 5 ≤ q := five_le_largestPrimeLE hn_ge5
    have hqn : q ≤ n := largestPrimeLE_le n
    let m : ℕ := Nat.floor (Real.sqrt q / 2)
    obtain ⟨hm1, h2mq⟩ := m_bounds_of_five_le hq5
    obtain ⟨t, N, ht01, htsum, hN, hld⟩ := hex_craig q hqp hq5
    have htsum_ne : ∑ i : Fin q, t i ≠ 0 := by rw [htsum]; positivity
    let Lq : Submodule ℤ (Fin q → ℝ) := craigLattice q m ⊔ Submodule.span ℤ {t}
    have hLq_rank : IsRankLattice q Lq :=
      isRankLattice_craigLattice_sup_zspan (hld 1 le_rfl) htsum_ne
    have hmin_le_q : ∀ p : ℝ, 1 ≤ p → minDist p Lq ≤ (q : ℝ) := by
      intro p hp
      have hp0 : 0 < p := by linarith
      have hkn := kissingNumber_sup_zspan_ge_of_isExactLocallyDense (hld p hp)
      rw [hkn.2.1]
      have h0 : (0 : Fin q → ℝ) ∈ craigLattice q m := (craigLattice q m).zero_mem
      have hle := distToLattice_le_lpNorm_sub p t h0
      rw [zero_sub, lpNorm_neg] at hle
      have htnorm : lpNorm p t = ((2 * m : ℕ) : ℝ) ^ (1 / p) :=
        lpNorm_binary_of_sum_eq hp0 ht01 (by simpa using htsum)
      rw [htnorm] at hle
      have h1_le : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
      have h1p : (1 / p : ℝ) ≤ 1 := div_le_one_of_le₀ hp (by positivity)
      have hrpow_le : ((2 * m : ℕ) : ℝ) ^ (1 / p) ≤ ((2 * m : ℕ) : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1_le h1p
      rw [Real.rpow_one] at hrpow_le
      have h2mq_r : ((2 * m : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2mq
      exact hle.trans (hrpow_le.trans h2mq_r)
    obtain ⟨L', hL'_rank, hL'_kn⟩ :=
      exists_simultaneous_rank_lattice_padding_eq_dim (by omega) hqn hLq_rank
        (show (0 : ℝ) < q by positivity) hmin_le_q
    refine ⟨L', hL'_rank, fun p hp ↦ ?_⟩
    rw [hL'_kn p hp]
    have hkn := (kissingNumber_sup_zspan_ge_of_isExactLocallyDense (hld p hp)).2.2
    have hnot : ¬ n < 5 := hn5
    have hexp_eq : Real.exp (Real.sqrt n - δ n) = c * Real.exp (Real.sqrt q) := by
      have harg : Real.sqrt n - δ n = Real.log c + Real.sqrt q := by
        simp only [δ, hnot, ↓reduceIte]
        ring
      rw [harg, Real.exp_add, Real.exp_log hc]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) (by norm_num)
    calc Real.exp (Real.sqrt n - δ n)
        = c * Real.exp (Real.sqrt q) * 1 := by rw [hexp_eq, mul_one]
      _ ≤ c * Real.exp (Real.sqrt q) * (q : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ ≤ (N : ℝ) := hN
      _ ≤ (kissingNumber p Lq : ℝ) := by exact_mod_cast hkn

/-- Theorem 1.1(1):
there exists $\delta : \mathbb{N} \to \mathbb{R}$ with $\delta(n) = o(\sqrt{n})$ such that for all
$p \ge 1$ and all $n \ge 1$, there exists a rank-$n$ lattice $\mathcal{L} \subseteq \mathbb{R}^n$
satisfying $\kappa_p(\mathcal{L}) \ge e^{\sqrt{n} - \delta(n)}$ (and consequently
$\kappa_p(n) \ge e^{\sqrt{n} - \delta(n)}$). -/
theorem exists_subexponential_kissingNumber_lattice :
    ∃ δ : ℕ → ℝ, δ =o[atTop] (fun n : ℕ ↦ Real.sqrt n) ∧
      ∀ p : ℝ, 1 ≤ p → ∀ n : ℕ, 1 ≤ n →
        (∃ L : Submodule ℤ (Fin n → ℝ),
          IsRankLattice n L ∧ Real.exp (Real.sqrt n - δ n) ≤ (kissingNumber p L : ℝ)) ∧
        Real.exp (Real.sqrt n - δ n) ≤ (maxKissingNumber p n : ℝ) := by
  obtain ⟨δ, hδ, hex⟩ := exists_simultaneous_subexponential_kissingNumber_lattice
  refine ⟨δ, hδ, fun p hp n hn ↦ ?_⟩
  obtain ⟨L, hL, hkn⟩ := hex n hn
  refine ⟨⟨L, hL, hkn p hp⟩, ?_⟩
  exact (hkn p hp).trans (by exact_mod_cast kissingNumber_le_maxKissingNumber hp hL)

end CraigPigeonhole

/-! ### Section 4.2 & Appendix C: Explicit Deterministic Construction via Wan's Theorem -/

section WanExplicit

/-- Preprint hypothesis for Wan's local-density bound at `k = ⌊q^{ε₁} / 2⌋`,
`h = ⌊(1 + ε) k⌋`. -/
abbrev WanBinaryCosetEventuallyGeHypothesis : Prop :=
  ∀ {ε ε₁ : ℝ}, 0 < ε → ε < 1 → 0 < ε₁ → ε₁ < ε / (2 * (1 + ε)) →
    ∀ᶠ (q : ℕ) in atTop, q.Prime →
      let k : ℕ := ⌊(q : ℝ) ^ ε₁ / 2⌋₊
      let h : ℕ := ⌊(1 + ε) * (k : ℝ)⌋₊
      (q : ℝ) ^ (ε₁ * (1 + ε) * (k : ℝ)) ≤ ((rsBinaryCoset q k h).ncard : ℝ)

/-- Preprint hypothesis for Wan's `h = 2k` binary-coset bound. -/
abbrev WanBinaryCosetTwoMulBoundHypothesis : Prop :=
  ∀ {q k : ℕ}, q.Prime → Odd q → 1 ≤ k → 2 * k ≤ q →
    ((q : ℝ) ^ (((k : ℝ) + 2) / 2)) * (Nat.choose (2 * k) 2 : ℝ) *
        ((q : ℝ) ^ (((k : ℝ) - 2) / 2) - (2 * (k : ℝ)) ^ (2 * k)) <
      ((rsBinaryCoset q k (2 * k)).ncard : ℝ) * (Nat.factorial (2 * k) : ℝ)

/-- Theorem 4.4 (citing Wan 2026 Theorem 6.3):
for $0 < \varepsilon < 1$, $0 < \varepsilon_1 < \frac{\varepsilon}{2(1 + \varepsilon)}$, and
$p \ge 1$, setting $k = \lfloor q^{\varepsilon_1} / 2 \rfloor$ and
$h = \lfloor (1 + \varepsilon) k \rfloor$, for all sufficiently large primes $q$ one has $1 \le k$,
$h \le q / 2$, $\lambda_1^{(p)}(\mathcal{L}_{q, k}) \ge (2 k)^{1/p}$, and
$\lvert S_2(\vec{y}, h) \rvert \ge q^{\varepsilon_1 (1 + \varepsilon) k}$. -/
theorem wan_rsLattice_local_density (hWan : WanBinaryCosetEventuallyGeHypothesis)
    {ε ε₁ p : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hε₁₀ : 0 < ε₁)
    (hε₁_lt : ε₁ < ε / (2 * (1 + ε))) (hp : 1 ≤ p) :
    ∀ᶠ (q : ℕ) in atTop, q.Prime →
      let k : ℕ := ⌊(q : ℝ) ^ ε₁ / 2⌋₊
      let h : ℕ := ⌊(1 + ε) * (k : ℝ)⌋₊
      1 ≤ k ∧ 2 * h ≤ q ∧
        (2 * (k : ℝ)) ^ (1 / p) ≤ minDist p (rsLattice q k) ∧
        (q : ℝ) ^ (ε₁ * (1 + ε) * (k : ℝ)) ≤ ((rsBinaryCoset q k h).ncard : ℝ) := by
  have hε₁_quarter : ε₁ < 1 / 4 := by
    have : ε / (2 * (1 + ε)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hε₁_lt.trans this
  have hqrpow : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ ε₁) atTop atTop :=
    (tendsto_rpow_atTop hε₁₀).comp tendsto_natCast_atTop_atTop
  have hk_ge1 : ∀ᶠ (q : ℕ) in atTop, 2 ≤ (q : ℝ) ^ ε₁ := hqrpow.eventually_ge_atTop 2
  have hsub_tendsto : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (1 - ε₁)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hhq : ∀ᶠ (q : ℕ) in atTop, 4 ≤ (q : ℝ) ^ (1 - ε₁) := hsub_tendsto.eventually_ge_atTop 4
  filter_upwards [hWan hε₀ hε₁ hε₁₀ hε₁_lt, hk_ge1, hhq,
    eventually_ge_atTop 2] with q hwan hq_pow hq_sub hq2 hqp
  intro k h
  have hk1 : 1 ≤ k := by
    dsimp [k]
    rw [Nat.le_floor_iff (by positivity)]
    linarith
  have hk_le : (k : ℝ) ≤ (q : ℝ) ^ ε₁ / 2 := Nat.floor_le (by positivity)
  have hh_le : (h : ℝ) ≤ (1 + ε) * (k : ℝ) := Nat.floor_le (by positivity)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_q : (q : ℝ) ^ ε₁ * (q : ℝ) ^ (1 - ε₁) = (q : ℝ) := by
    rw [← Real.rpow_add hq_pos, add_sub_cancel, Real.rpow_one]
  have h2k_le_q : 2 * k ≤ q := by
    have hreal : (2 * k : ℝ) ≤ (q : ℝ) := by
      calc (2 * k : ℝ)
          ≤ (q : ℝ) ^ ε₁ := by linarith
        _ ≤ (q : ℝ) ^ ε₁ * ((q : ℝ) ^ (1 - ε₁) / 4) := by
            refine le_mul_of_one_le_right (by positivity) ?_
            linarith
        _ = (q : ℝ) / 4 := by rw [← mul_div_assoc, hprod_q]
        _ ≤ (q : ℝ) := by linarith
    exact_mod_cast hreal
  have h2h_le_q : 2 * h ≤ q := by
    have hreal : (2 * h : ℝ) ≤ (q : ℝ) := by
      calc (2 * h : ℝ)
          ≤ 2 * ((1 + ε) * ((q : ℝ) ^ ε₁ / 2)) := by nlinarith
        _ = (1 + ε) * (q : ℝ) ^ ε₁ := by ring
        _ ≤ 2 * (q : ℝ) ^ ε₁ := by nlinarith [Real.rpow_nonneg hq_pos.le ε₁]
        _ ≤ ((q : ℝ) ^ (1 - ε₁) / 2) * (q : ℝ) ^ ε₁ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
        _ = (q : ℝ) / 2 := by rw [div_mul_eq_mul_div, mul_comm, hprod_q]
        _ ≤ (q : ℝ) := by linarith
    exact_mod_cast hreal
  exact ⟨hk1, h2h_le_q, minDist_rsLattice_ge hqp hp hk1 h2k_le_q, hwan hqp⟩

/-- Theorem 4.5 / Appendix C:
endpoint refinement of Wan's theorem at $k = \lfloor \alpha q^{1/4} / 2 \rfloor$ for any
$0 < \alpha < 1$, yielding $\lvert S_2(\vec{y}, 2k) \rvert \ge 2^{c q^{1/4} \log q}$ for all
sufficiently large primes $q$ under `WanBinaryCosetTwoMulBoundHypothesis`. -/
theorem wan_rsLattice_endpoint_refinement (hWan : WanBinaryCosetTwoMulBoundHypothesis)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c > (0 : ℝ), ∀ᶠ (q : ℕ) in atTop, q.Prime →
      let k : ℕ := ⌊α * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊
      (2 : ℝ) ^ (c * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) ≤
        ((rsBinaryCoset q k (2 * k)).ncard : ℝ) :=
  wan_reedSolomon_binaryCoset_two_mul_rpow_eventually_ge hWan hα₀ hα₁

private lemma eventually_wan_k_bounds {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∀ᶠ (q : ℕ) in atTop,
      let k : ℕ := ⌊α * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊
      5 ≤ q ∧ 1 ≤ k ∧ 2 * k ≤ q := by
  have hqrpow : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hqrpow.eventually_ge_atTop (2 / α), eventually_ge_atTop 5] with q hq_big hq5
  intro k
  have hk1 : 1 ≤ k := by
    dsimp [k]
    rw [Nat.le_floor_iff (by positivity)]
    have := mul_le_mul_of_nonneg_left hq_big hα₀.le
    have hmul : α * (2 / α) = 2 := by field_simp
    linarith
  have h2kq : 2 * k ≤ q := by
    have hfl : (k : ℝ) ≤ α * (q : ℝ) ^ (1 / 4 : ℝ) / 2 := Nat.floor_le (by positivity)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hrpow_le_q : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hreal : (2 * k : ℝ) ≤ (q : ℝ) := by
      calc (2 * k : ℝ)
          ≤ α * (q : ℝ) ^ (1 / 4 : ℝ) := by linarith
        _ ≤ 1 * (q : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hα₁.le (by positivity)
        _ ≤ (q : ℝ) := by linarith
    exact_mod_cast hreal
  exact ⟨hq5, hk1, h2kq⟩

/-- Theorem 4.6:
for any $0 < \alpha < 1$, assuming `WanBinaryCosetTwoMulBoundHypothesis`, there exists $c > 0$
such that for all sufficiently large primes $q$, setting
$k = \lfloor \alpha q^{1/4} / 2 \rfloor$ and $\vec{y} = \mathrm{prefixBinaryVec}(q, 2k)$,
there exists $N \ge 2^{c q^{1/4} \log q}$ such that $(A_{q-1}^{(k)}, \vec{y})$ is simultaneously a
$(p, q - 1, N)$-exact locally dense lattice for all $p \ge 1$. -/
theorem wan_craigLattice_isExactLocallyDense (hWan : WanBinaryCosetTwoMulBoundHypothesis)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c > (0 : ℝ), ∀ᶠ (q : ℕ) in atTop, q.Prime →
      let k : ℕ := ⌊α * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊
      let y : Fin q → ℝ := prefixBinaryVec q (2 * k)
      ∃ N : ℕ,
        (2 : ℝ) ^ (c * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) ≤ (N : ℝ) ∧
        ∀ p : ℝ, 1 ≤ p → IsExactLocallyDense p (q - 1) N (craigLattice q k) y := by
  obtain ⟨c, hc, hwan⟩ := wan_rsLattice_endpoint_refinement hWan hα₀ hα₁
  refine ⟨c, hc, ?_⟩
  filter_upwards [hwan, eventually_wan_k_bounds hα₀ hα₁] with q hq_wan ⟨hq5, hk1, h2kq⟩ hqp
  intro k y
  have h2kq' : 2 * k ≤ q := h2kq
  let P : Set (Fin q → ℝ) := rsBinaryCoset q k (2 * k)
  refine ⟨P.ncard, hq_wan hqp, fun p hp ↦ ?_⟩
  have hsum_y : ∑ i : Fin q, y i = (2 * (k : ℝ)) := by
    have h1 := sum_prefixBinaryVec h2kq'
    push_cast at h1
    exact h1
  refine isExactLocallyDense_craigLattice_of_booleanPeers hqp (by omega) hk1 h2kq'
    (prefixBinaryVec_zero_or_one q (2 * k)) hsum_y ?_ hp
  intro s hsP
  have hdiff_craig : s - y ∈ craigLattice q k :=
    sub_prefixBinaryVec_mem_craigLattice_of_mem_rsBinaryCoset h2kq' hsP
  have hts_craig : y - s ∈ craigLattice q k := by
    simpa only [neg_sub] using (craigLattice q k).neg_mem hdiff_craig
  rcases mem_rsBinaryCoset_iff.mp hsP with ⟨_, hs01, hssum⟩
  have hssum' : ∑ i : Fin q, s i = 2 * (k : ℝ) := by
    push_cast at hssum
    exact hssum
  exact ⟨hts_craig, hs01, hssum'⟩

/-- Corollary 4.7:
for any $0 < \alpha < 1$, assuming `WanBinaryCosetTwoMulBoundHypothesis`, there exists $c > 0$
such that for all sufficiently large primes $q$, setting
$k = \lfloor \alpha q^{1/4} / 2 \rfloor$ and $\vec{y} = \mathrm{prefixBinaryVec}(q, 2k)$,
the explicitly defined lattice $A_{q-1}^{(k)} + \mathbb{Z}\vec{y} \subseteq \mathbb{R}^q$ has rank
$q$ and satisfies $\kappa_p(A_{q-1}^{(k)} + \mathbb{Z}\vec{y}) \ge 2^{c q^{1/4} \log q}$
simultaneously for all $p \ge 1$. -/
theorem wan_explicit_craigLattice_kissingNumber_ge (hWan : WanBinaryCosetTwoMulBoundHypothesis)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c > (0 : ℝ), ∀ᶠ (q : ℕ) in atTop, q.Prime →
      let k : ℕ := ⌊α * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊
      let y : Fin q → ℝ := prefixBinaryVec q (2 * k)
      IsRankLattice q (craigLattice q k ⊔ Submodule.span ℤ {y}) ∧
        ∀ p : ℝ, 1 ≤ p →
          (2 : ℝ) ^ (c * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) ≤
            (kissingNumber p (craigLattice q k ⊔ Submodule.span ℤ {y}) : ℝ) := by
  obtain ⟨c, hc, hwan⟩ := wan_craigLattice_isExactLocallyDense hWan hα₀ hα₁
  refine ⟨c, hc, ?_⟩
  filter_upwards [hwan, eventually_wan_k_bounds hα₀ hα₁] with q hq_wan ⟨_, hk1, h2kq⟩ hqp
  intro k y
  obtain ⟨N, hN, hld⟩ := hq_wan hqp
  have hysum : ∑ i : Fin q, y i ≠ 0 := by
    have h2kq' : 2 * k ≤ q := h2kq
    rw [sum_prefixBinaryVec h2kq']
    have : 1 ≤ k := hk1
    positivity
  refine ⟨isRankLattice_craigLattice_sup_zspan (hld 1 le_rfl) hysum, fun p hp ↦ ?_⟩
  have hkn := (kissingNumber_sup_zspan_ge_of_isExactLocallyDense (hld p hp)).2.2
  exact hN.trans (by exact_mod_cast hkn)

/-- Remark 4.8 (all-$n$ padding of Corollary 4.7):
assuming `WanBinaryCosetTwoMulBoundHypothesis`, there exists $c > 0$ such that for all
sufficiently large $n$, there exists an explicitly padded rank-$n$ lattice
$\mathcal{L} \subseteq \mathbb{R}^n$ achieving
$\kappa_p(\mathcal{L}) \ge 2^{c n^{1/4} \log n}$ simultaneously for all $p \ge 1$ (and hence
$\kappa_p(n) \ge 2^{c n^{1/4} \log n}$). -/
theorem wan_explicit_maxKissingNumber_eventually_ge
    (hWan : WanBinaryCosetTwoMulBoundHypothesis) :
    ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      ∃ L : Submodule ℤ (Fin n → ℝ),
        IsRankLattice n L ∧
        ∀ p : ℝ, 1 ≤ p →
          (2 : ℝ) ^ (c * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤ (kissingNumber p L : ℝ) ∧
            (2 : ℝ) ^ (c * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
              (maxKissingNumber p n : ℝ) := by
  obtain ⟨c₀, hc₀, hwan⟩ :=
    wan_explicit_craigLattice_kissingNumber_ge hWan (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    (hwan.and (eventually_wan_k_bounds (α := 1 / 2) (by norm_num) (by norm_num)))
  refine ⟨c₀ / 4, by positivity, ?_⟩
  have hprime_half := exists_prime_between_of_lt_one (ε := 1 / 2) (by norm_num)
  filter_upwards [hprime_half, eventually_ge_atTop (max 16 (2 * Q₀))] with n hpr hn_big
  obtain ⟨q₀, hq₀p, _, hq₀_gt, hq₀_le⟩ := hpr
  let q : ℕ := largestPrimeLE n
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn_big
  have hn2Q : 2 * Q₀ ≤ n := (le_max_right _ _).trans hn_big
  have hqp : q.Prime := largestPrimeLE_prime (by omega)
  have hqn : q ≤ n := largestPrimeLE_le n
  have hq₀_le_q : q₀ ≤ q := le_largestPrimeLE_of_prime_le hq₀p hq₀_le
  have hq_gt_half : (n : ℝ) / 2 < (q : ℝ) := by
    have h1 : (1 - (1 / 2 : ℝ)) * (n : ℝ) < (q₀ : ℝ) := hq₀_gt
    have h2 : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq₀_le_q
    linarith
  have hq_ge_Q₀ : Q₀ ≤ q := by
    have : (Q₀ : ℝ) < (q : ℝ) := by
      have : (2 * Q₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2Q
      linarith
    exact Nat.le_of_lt (by exact_mod_cast this)
  obtain ⟨hwan_q, ⟨_, hk1, h2kq⟩⟩ := hQ₀ q hq_ge_Q₀
  obtain ⟨hLq_rank, hLq_kn⟩ := hwan_q hqp
  let k : ℕ := ⌊(1 / 2 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊
  let y : Fin q → ℝ := prefixBinaryVec q (2 * k)
  let Lq : Submodule ℤ (Fin q → ℝ) := craigLattice q k ⊔ Submodule.span ℤ {y}
  have hmin_le_q : ∀ p : ℝ, 1 ≤ p → minDist p Lq ≤ (q : ℝ) := by
    intro p hp
    have hp0 : 0 < p := by linarith
    have hy_mem : y ∈ Lq := Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hy0 : y ≠ 0 := by
      intro h0
      have hsum0 : ∑ i : Fin q, y i = 0 := by simp [h0]
      rw [sum_prefixBinaryVec h2kq] at hsum0
      have : 1 ≤ k := hk1
      have : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
      linarith
    have hle1 : minDist p Lq ≤ lpNorm p y := minDist_le_lpNorm p hy_mem hy0
    have hynorm : lpNorm p y = ((2 * k : ℕ) : ℝ) ^ (1 / p) :=
      lpNorm_binary_of_sum_eq hp0 (prefixBinaryVec_zero_or_one q (2 * k))
        (sum_prefixBinaryVec h2kq)
    rw [hynorm] at hle1
    have h1_le : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
    have h1p : (1 / p : ℝ) ≤ 1 := div_le_one_of_le₀ hp (by positivity)
    have hrpow_le : ((2 * k : ℕ) : ℝ) ^ (1 / p) ≤ ((2 * k : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1_le h1p
    rw [Real.rpow_one] at hrpow_le
    have h2kq_r : ((2 * k : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2kq
    exact hle1.trans (hrpow_le.trans h2kq_r)
  obtain ⟨L', hL'_rank, hL'_kn⟩ :=
    exists_simultaneous_rank_lattice_padding_eq_dim (by omega) hqn hLq_rank
      (show (0 : ℝ) < q by positivity) hmin_le_q
  refine ⟨L', hL'_rank, fun p hp ↦ ?_⟩
  have hexp_le :
      (c₀ / 4) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
        c₀ * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ) := by
    have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hq_rpow : (n : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := by
      have hhalf_rpow : ((n : ℝ) / 2) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hq_gt_half.le (by norm_num)
      have h2_rpow : (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) := by
        have hle1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
        have h1 : ((1 / 2 : ℝ) ^ (1 : ℝ)) ≤ (1 / 2 : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hle1
        simpa using h1
      calc (n : ℝ) ^ (1 / 4 : ℝ) / 2
          = (n : ℝ) ^ (1 / 4 : ℝ) * (1 / 2) := by ring
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2_rpow (by positivity)
        _ = ((n : ℝ) * (1 / 2)) ^ (1 / 4 : ℝ) :=
            (Real.mul_rpow hn_pos.le (by norm_num)).symm
        _ = ((n : ℝ) / 2) ^ (1 / 4 : ℝ) := by ring_nf
        _ ≤ (q : ℝ) ^ (1 / 4 : ℝ) := hhalf_rpow
    have hlog_half : Real.log (n : ℝ) / 2 ≤ Real.log (q : ℝ) := by
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
        have h2_le : (2 : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.le_sqrt_of_sq_le (by linarith)
        have hsq : Real.sqrt (n : ℝ) * 2 ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left h2_le (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hn_pos.le] at hsq
        linarith
      have hsqrt_le_q : Real.sqrt (n : ℝ) ≤ (q : ℝ) := hsqrt_le.trans hq_gt_half.le
      have hlog_sq : Real.log (Real.sqrt (n : ℝ)) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsqrt_le_q
      rwa [Real.log_sqrt hn_pos.le] at hlog_sq
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    calc (c₀ / 4) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)
        = c₀ * ((n : ℝ) ^ (1 / 4 : ℝ) / 2) * (Real.log (n : ℝ) / 2) := by ring
      _ ≤ c₀ * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ) := by
          have hm1 : c₀ * ((n : ℝ) ^ (1 / 4 : ℝ) / 2) ≤ c₀ * (q : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hq_rpow hc₀.le
          exact mul_le_mul hm1 hlog_half (by positivity) (by positivity)
  have hrpow_mono :
      (2 : ℝ) ^ ((c₀ / 4) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
        (2 : ℝ) ^ (c₀ * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hkn_ge :
      (2 : ℝ) ^ ((c₀ / 4) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
        (kissingNumber p L' : ℝ) := by
    rw [hL'_kn p hp]
    exact hrpow_mono.trans (hLq_kn p hp)
  exact ⟨hkn_ge, hkn_ge.trans (by exact_mod_cast kissingNumber_le_maxKissingNumber hp hL'_rank)⟩

/-- Deterministic $\mathrm{poly}(q)$-time complexity clause of Corollary 4.7:
for any rational parameter $\alpha = a / b \in (0, 1)$,
the deterministic algorithm `explicitWanCraigBasisList a b` runs in polynomial time in unary `q`
and, assuming `WanBinaryCosetTwoMulBoundHypothesis`, for all sufficiently large primes `q`
emits the column-major flattened `q × q` integer basis matrix `craigExplicitBasis q k` (at
$k = \lfloor (a / b) q^{1/4} / 2 \rfloor$) spanning $A_{q-1}^{(k)} + \mathbb{Z}\vec{y}$ of
rank `q` with $\kappa_p \ge 2^{c q^{1/4} \log q}$ simultaneously for all $p \ge 1$. -/
theorem wan_explicit_craigLattice_kissingNumber_ge_polyTime
    (hWan : WanBinaryCosetTwoMulBoundHypothesis)
    {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    _root_.Computability.ComputableInPolyTime Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin)
      (explicitWanCraigBasisList a b) ∧
    ∃ c > (0 : ℝ), ∀ᶠ (q : ℕ) in atTop, q.Prime →
      let k : ℕ := ⌊((a : ℝ) / (b : ℝ)) * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊
      let y : Fin q → ℝ := prefixBinaryVec q (2 * k)
      let L : Submodule ℤ (Fin q → ℝ) :=
        colLatticeSubmodule ((craigExplicitBasis q k).map Int.cast)
      explicitWanCraigBasisList a b q =
        (List.finRange q).flatMap (fun j ↦ (List.finRange q).map fun i ↦
          craigExplicitBasis q k i j) ∧
        L = craigLattice q k ⊔ Submodule.span ℤ {y} ∧
        IsRankLattice q L ∧
        ∀ p : ℝ, 1 ≤ p →
          (2 : ℝ) ^ (c * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) ≤
            (kissingNumber p L : ℝ) := by
  have hb : 0 < b := lt_trans ha hab
  have hα₀ : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by positivity
  have hα₁ : (a : ℝ) / (b : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hb)]
    exact_mod_cast hab
  refine ⟨explicitWanCraigBasisList_polyTime a b, ?_⟩
  obtain ⟨c, hc, hwan⟩ := wan_explicit_craigLattice_kissingNumber_ge hWan hα₀ hα₁
  refine ⟨c, hc, ?_⟩
  filter_upwards [hwan, eventually_wan_k_bounds hα₀ hα₁] with q hq_wan ⟨_, hk1, h2kq⟩ hqp
  intro k y L
  have hk_eq : explicitWanK a b q = k := explicitWanK_eq_floor hb
  have hspan : L = craigLattice q k ⊔ Submodule.span ℤ {y} :=
    colLatticeSubmodule_craigExplicitBasis hqp hk1 h2kq
  obtain ⟨hrank, hkn⟩ := hq_wan hqp
  refine ⟨?_, hspan, ?_, fun p hp ↦ ?_⟩
  · rw [explicitWanCraigBasisList_def, hk_eq, craigBasisList_eq_flatten_cols]
  · rwa [hspan]
  · simpa only [hspan] using hkn p hp

/-- Deterministic $\mathrm{poly}(n)$-time complexity clause of Remark 4.8:
`explicitPaddedCraigBasisList` runs in polynomial time in unary `n` and, assuming
`WanBinaryCosetTwoMulBoundHypothesis`, there exists `c > 0` such that for all sufficiently large
`n`, `explicitPaddedCraigBasisList n` is the column-major flattened `n × n` integer basis matrix
of `explicitPaddedCraigBasis n`, whose column lattice `L` satisfies `IsRankLattice n L` and
$\kappa_p(L) \ge 2^{c n^{1/4} \log n}$ simultaneously for all $p \ge 1$. -/
theorem wan_explicit_maxKissingNumber_eventually_ge_polyTime
    (hWan : WanBinaryCosetTwoMulBoundHypothesis) :
    _root_.Computability.ComputableInPolyTime Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encIntBin) explicitPaddedCraigBasisList ∧
    ∃ c > (0 : ℝ), ∀ᶠ (n : ℕ) in atTop,
      let L : Submodule ℤ (Fin n → ℝ) :=
        colLatticeSubmodule ((explicitPaddedCraigBasis n).map Int.cast)
      explicitPaddedCraigBasisList n =
        (List.finRange n).flatMap (fun j ↦ (List.finRange n).map fun i ↦
          explicitPaddedCraigBasis n i j) ∧
      IsRankLattice n L ∧
        ∀ p : ℝ, 1 ≤ p →
          (2 : ℝ) ^ (c * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤ (kissingNumber p L : ℝ) ∧
            (2 : ℝ) ^ (c * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
              (maxKissingNumber p n : ℝ) := by
  refine ⟨explicitPaddedCraigBasisList_polyTime, ?_⟩
  obtain ⟨c₀, hc₀, hwan⟩ :=
    wan_explicit_craigLattice_kissingNumber_ge hWan (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    (hwan.and (eventually_wan_k_bounds (α := 1 / 2) (by norm_num) (by norm_num)))
  refine ⟨c₀ / 4, by positivity, ?_⟩
  have hprime_half := exists_prime_between_of_lt_one (ε := 1 / 2) (by norm_num)
  filter_upwards [hprime_half, eventually_ge_atTop (max 16 (2 * Q₀))] with n hpr hn_big
  obtain ⟨q₀, hq₀p, _, hq₀_gt, hq₀_le⟩ := hpr
  let q : ℕ := largestPrimeLE n
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn_big
  have hn2Q : 2 * Q₀ ≤ n := (le_max_right _ _).trans hn_big
  have hqp : q.Prime := largestPrimeLE_prime (by omega)
  have hq₀_le_q : q₀ ≤ q := le_largestPrimeLE_of_prime_le hq₀p hq₀_le
  have hq_gt_half : (n : ℝ) / 2 < (q : ℝ) := by
    have h1 : (1 - (1 / 2 : ℝ)) * (n : ℝ) < (q₀ : ℝ) := hq₀_gt
    have h2 : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq₀_le_q
    linarith
  have hq_ge_Q₀ : Q₀ ≤ q := by
    have : (Q₀ : ℝ) < (q : ℝ) := by
      have : (2 * Q₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2Q
      linarith
    exact Nat.le_of_lt (by exact_mod_cast this)
  obtain ⟨hwan_q, ⟨_, hk1, h2kq⟩⟩ := hQ₀ q hq_ge_Q₀
  obtain ⟨_, hLq_kn⟩ := hwan_q hqp
  have hk_eq : explicitWanK 1 2 q = ⌊(1 / 2 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) / 2⌋₊ := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using explicitWanK_eq_floor (a := 1) (b := 2) (q := q)
      (by norm_num)
  have hk1' : 1 ≤ explicitWanK 1 2 (largestPrimeLE n) := by change 1 ≤ explicitWanK 1 2 q; omega
  have h2kq' : 2 * explicitWanK 1 2 (largestPrimeLE n) ≤ largestPrimeLE n := by
    change 2 * explicitWanK 1 2 q ≤ q; omega
  obtain ⟨hL_rank, hL_kn⟩ := explicitPaddedCraigBasis_rank_and_kissingNumber hn16 hk1' h2kq'
  refine ⟨explicitPaddedCraigBasisList_eq_flatten_cols n, hL_rank, fun p hp ↦ ?_⟩
  have hexp_le :
      (c₀ / 4) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
        c₀ * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ) := by
    have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hq_rpow : (n : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := by
      have hhalf_rpow : ((n : ℝ) / 2) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hq_gt_half.le (by norm_num)
      have h2_rpow : (1 / 2 : ℝ) ≤ ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
      calc (n : ℝ) ^ (1 / 4 : ℝ) / 2
          = (n : ℝ) ^ (1 / 4 : ℝ) * (1 / 2) := by ring
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h2_rpow (by positivity)
        _ = ((n : ℝ) * (1 / 2)) ^ (1 / 4 : ℝ) :=
            (Real.mul_rpow hn_pos.le (by norm_num)).symm
        _ = ((n : ℝ) / 2) ^ (1 / 4 : ℝ) := by ring_nf
        _ ≤ (q : ℝ) ^ (1 / 4 : ℝ) := hhalf_rpow
    have hlog_half : Real.log (n : ℝ) / 2 ≤ Real.log (q : ℝ) := by
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
        have h2_le : (2 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
        have hsq : Real.sqrt (n : ℝ) * 2 ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left h2_le (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hn_pos.le] at hsq
        linarith
      have hlog_sq := Real.log_le_log (Real.sqrt_pos.mpr hn_pos) (hsqrt_le.trans hq_gt_half.le)
      rwa [Real.log_sqrt hn_pos.le] at hlog_sq
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    calc (c₀ / 4) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)
        = c₀ * ((n : ℝ) ^ (1 / 4 : ℝ) / 2) * (Real.log (n : ℝ) / 2) := by ring
      _ ≤ c₀ * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hq_rpow hc₀.le) hlog_half
            (by positivity) (by positivity)
  have hrpow_mono :
      (2 : ℝ) ^ ((c₀ / 4) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
        (2 : ℝ) ^ (c₀ * (q : ℝ) ^ (1 / 4 : ℝ) * Real.log (q : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hkn_ge :
      (2 : ℝ) ^ ((c₀ / 4) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
        (kissingNumber p
          (colLatticeSubmodule ((explicitPaddedCraigBasis n).map Int.cast)) : ℝ) := by
    rw [hL_kn p hp, hk_eq]
    exact hrpow_mono.trans (hLq_kn p hp)
  exact ⟨hkn_ge, hkn_ge.trans (by exact_mod_cast kissingNumber_le_maxKissingNumber hp hL_rank)⟩

end WanExplicit

end Papers.arxiv_2610_14380
