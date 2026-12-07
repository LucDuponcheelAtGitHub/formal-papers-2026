module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Xu, "Affine Subspace Statistics in
   the Hypercube", arXiv:2604.13402 (v1), https://arxiv.org/abs/2604.13402v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13402.Averaging
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import PaperLib.Analysis.BooleanFunction.Autocorrelation
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Affine Subspace Statistics in the Hypercube

This module develops the linear-algebraic, probabilistic, Fourier-analytic, and projective-geometric
preliminaries for Zixuan Xu's *Affine Subspace Statistics in the Hypercube* (`arXiv:2604.13402v1`):

## Main declarations

- `finrank_euclideanDual_f2Vec`, `card_euclideanDual_f2Vec`, `card_grFinset_mem_euclideanDual`,
  `qBinom_two_sub_one_le_card_grFinset_mem_euclideanDual`, `sum_affFinset_eq_div_two_pow`,
  `qBinom_two_sub_one_mul_eq`, `tendsto_qBinom_two_sub_one_div`: orthogonal-complement dimensions,
  Grassmannian hyperplane membership counts, affine-flat averaging over basepoints, and Gaussian
  binomial ratio asymptotics.
- `flatKernelProb`, `prob_rank_restrict_eq`, `flatRankLimit`, `flatRankLimit_eq_prob_fullRank`,
  `tendsto_flatKernelProb`, `one_sub_two_pow_neg_le_flatRankLimit`, `nonsingularNonzeroProb`,
  `nonsingularNonzeroProb_eq_prod`, `flatRankLimit_zero_lt_nonsingularNonzeroProb`,
  `qBinomConst_two_inv_lt_nonsingularNonzeroProb`, `tendsto_nonsingularNonzeroProb`,
  `tendsto_flatRankLimit_zero`, `qBinomConst_two_inv_bounds`: full-rank restriction probabilities
  $c_n(d, k)$, asymptotic constants $c(d, k)$ and $c_d$, and numerical bounds on $C_2^{-1}$.
- `flatStat_preimage_ge`, `flatRankLimit_le_flatLimit`, `flatLimit_ge_one_sub_two_pow_neg`,
  `flatLimit_odd_ge`, `eventually_flatLimit_odd_ge`: linear-projection lower bounds for
  $\lambda^*(d, s)$.
- `f2Fourier`, `f2Fourier_inversion`, `f2Fourier_parseval`, `f2Fourier_plancherel`, `f2Conv`,
  `f2Fourier_f2Conv`, `sum_zmod2Sign_dotProduct_submodule`, `f2Fourier_indicator_submodule`:
  unnormalized discrete Fourier transform and convolution on $\mathbb{F}_2^n$.
- `projPointsOfSet`, `ncard_projPointsOfSet`, `bose_burton_f2_card`, `bose_burton_subspace_eq`,
  `bose_burton_f2_subspace_eq`: $\mathrm{PG}(m - 1, 2)$ blocking-set bridge to the Bose–Burton
  theorem and its subspace equality case.

## Source correspondence

- Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1`:
  - Introduction and Preliminaries: lower bound construction for $\lambda^*(d, s)$, rank
    probabilities $c_n(d, k)$, $c(d, k)$, and $c_d$, unnormalized Fourier transform and
    convolution on $\mathbb{F}_2^n$, and the Bose–Burton theorem in $\mathrm{PG}(m - 1, 2)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_13402

open Filter
open scoped Topology BigOperators LinearAlgebra.Projectivization

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma neg_eq_self_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    -x = x := by
  calc -x = (-1 : ZMod 2) • x := (neg_one_smul (ZMod 2) x).symm
    _ = (1 : ZMod 2) • x := by rw [show (-1 : ZMod 2) = 1 by decide]
    _ = x := one_smul (ZMod 2) x

private lemma tendsto_finset_prod_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (l : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma prod_lt_prod_of_pos {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    have ha_lt : f a < g a := hfg a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using ha_lt
    · have ih_lt : ∏ i ∈ s, f i < ∏ i ∈ s, g i :=
        ih hne (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      have hs_pos : 0 < ∏ i ∈ s, f i :=
        Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact mul_lt_mul'' ha_lt ih_lt ha_pos.le hs_pos.le

section OrthogonalComplementsAndCounting

/-- The orthogonal complement `Submodule.euclideanDual U` of `U : Submodule (ZMod 2) (F2Vec n)`
has dimension `n - Module.finrank (ZMod 2) U`. -/
theorem finrank_euclideanDual_f2Vec {n : ℕ} (U : Submodule (ZMod 2) (F2Vec n)) :
    Module.finrank (ZMod 2) (Submodule.euclideanDual U) = n - Module.finrank (ZMod 2) U := by
  have h := Submodule.finrank_add_finrank_euclideanDual U
  rw [Fintype.card_fin] at h
  exact Nat.eq_sub_of_add_eq' h

/-- The `Nat.card` of `Submodule.euclideanDual U` equals `2 ^ (n - Module.finrank (ZMod 2) U)`. -/
theorem natCard_euclideanDual_f2Vec {n : ℕ} (U : Submodule (ZMod 2) (F2Vec n)) :
    Nat.card (Submodule.euclideanDual U) = 2 ^ (n - Module.finrank (ZMod 2) U) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_euclideanDual_f2Vec]

/-- The cardinality of `Submodule.euclideanDual U` is `2 ^ (n - Module.finrank (ZMod 2) U)`. -/
theorem card_euclideanDual_f2Vec {n : ℕ} (U : Submodule (ZMod 2) (F2Vec n))
    [Fintype (Submodule.euclideanDual U)] :
    Fintype.card (Submodule.euclideanDual U) = 2 ^ (n - Module.finrank (ZMod 2) U) := by
  rw [Fintype.card_eq_nat_card, natCard_euclideanDual_f2Vec]

/-- For any nonzero vector `ξ : F2Vec n`, the number of `d`-dimensional linear subspaces
`U ∈ grFinset n d` orthogonal to `ξ` is `qBinom 2 (n - 1) d`. -/
theorem card_grFinset_mem_euclideanDual {n d : ℕ} {ξ : F2Vec n} (hξ : ξ ≠ 0)
    [DecidablePred (fun U : Submodule (ZMod 2) (F2Vec n) ↦ ξ ∈ Submodule.euclideanDual U)] :
    ((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card =
      qBinom 2 (n - 1) d := by
  classical
  let H : Submodule (ZMod 2) (F2Vec n) := Submodule.euclideanDual (Submodule.span (ZMod 2) {ξ})
  have hH : Module.finrank (ZMod 2) H = n - 1 := by
    rw [finrank_euclideanDual_f2Vec, finrank_span_singleton hξ]
  have hfilter :
      (grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U) =
        Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec n) ↦
          U ≤ H ∧ Module.finrank (ZMod 2) U = d) := by
    ext U
    simp only [Finset.mem_filter, mem_grFinset, Finset.mem_univ, true_and]
    rw [Submodule.le_euclideanDual_comm, Submodule.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, and_comm]
  rw [hfilter, Finset.filter_congr_decidable, Submodule.card_le_and_finrank_eq H d, ZMod.card, hH]

private lemma qBinom_two_sub_one_le (n d : ℕ) : qBinom 2 (n - 1) d ≤ qBinom 2 n d := by
  cases n with
  | zero => simp
  | succ m =>
    cases d with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, qBinom_succ_succ_dual]; exact Nat.le_add_left _ _

/-- For every `ξ : F2Vec n`, at least `qBinom 2 (n - 1) d` subspaces `U ∈ grFinset n d` satisfy
`ξ ∈ Submodule.euclideanDual U`. -/
theorem qBinom_two_sub_one_le_card_grFinset_mem_euclideanDual (n d : ℕ) (ξ : F2Vec n)
    [DecidablePred (fun U : Submodule (ZMod 2) (F2Vec n) ↦ ξ ∈ Submodule.euclideanDual U)] :
    qBinom 2 (n - 1) d ≤
      ((grFinset n d).filter (fun U ↦ ξ ∈ Submodule.euclideanDual U)).card := by
  by_cases hξ : ξ = 0
  · subst hξ
    have hfilter :
        (grFinset n d).filter (fun U : Submodule (ZMod 2) (F2Vec n) ↦
          (0 : F2Vec n) ∈ Submodule.euclideanDual U) = grFinset n d := by
      ext U
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun _ ↦ Submodule.zero_mem _
    rw [hfilter, card_grFinset]
    exact qBinom_two_sub_one_le n d
  · rw [card_grFinset_mem_euclideanDual hξ]

/-- Summing a function over all `d`-flats `Q ∈ affFinset n d` equals `2 ^ (-d)` times the double
sum over `U ∈ grFinset n d` and basepoints `x : F2Vec n` of `g (AffineSubspace.mk' x U)`. -/
theorem sum_affFinset_eq_div_two_pow (n d : ℕ) (g : AffineSubspace (ZMod 2) (F2Vec n) → ℝ) :
    ∑ Q ∈ affFinset n d, g Q =
      ((2 : ℝ) ^ d)⁻¹ * ∑ U ∈ grFinset n d, ∑ x : F2Vec n, g (AffineSubspace.mk' x U) := by
  classical
  let dom := grFinset n d ×ˢ (Finset.univ : Finset (F2Vec n))
  let φ : Submodule (ZMod 2) (F2Vec n) × F2Vec n → AffineSubspace (ZMod 2) (F2Vec n) :=
    fun p ↦ AffineSubspace.mk' p.2 p.1
  have hmaps : ∀ p ∈ dom, φ p ∈ affFinset n d := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact mem_affFinset.mpr ⟨AffineSubspace.mk'_nonempty p.2 p.1,
      by rw [AffineSubspace.direction_mk', ← mem_grFinset]; exact hp.1⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ g (φ p))
  have hcard_fib : ∀ Q ∈ affFinset n d, (dom.filter (fun p ↦ φ p = Q)).card = 2 ^ d := by
    intro Q hQ
    have hfilter :
        dom.filter (fun p ↦ φ p = Q) =
          ({Q.direction} : Finset _) ×ˢ (Finset.univ.filter (· ∈ Q)) := by
      ext ⟨U, x⟩
      simp only [dom, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        and_true, Finset.mem_singleton, mem_grFinset]
      constructor
      · rintro ⟨_, hmk⟩
        refine ⟨?_, ?_⟩
        · simpa [AffineSubspace.direction_mk'] using congrArg AffineSubspace.direction hmk
        · rw [← hmk]
          exact AffineSubspace.self_mem_mk' x U
      · rintro ⟨rfl, hx⟩
        exact ⟨(mem_affFinset.mp hQ).2, AffineSubspace.mk'_eq hx⟩
    rw [hfilter, Finset.card_product, Finset.card_singleton, one_mul, card_filter_mem_aff hQ]
  have hLHS : ∑ Q ∈ affFinset n d, ∑ p ∈ dom.filter (fun p ↦ φ p = Q), g (φ p) =
      (2 : ℝ) ^ d * ∑ Q ∈ affFinset n d, g Q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul, hcard_fib Q hQ, Nat.cast_pow, Nat.cast_ofNat]
  have hRHS : ∑ p ∈ dom, g (φ p) =
      ∑ U ∈ grFinset n d, ∑ x : F2Vec n, g (AffineSubspace.mk' x U) :=
    Finset.sum_product' (grFinset n d) Finset.univ (fun U x ↦ g (AffineSubspace.mk' x U))
  rw [hLHS, hRHS] at hfib
  rw [← hfib, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Algebraic ratio identity for Gaussian `2`-binomial coefficients:
`qBinom 2 (n - 1) d * (2 ^ n - 1) = qBinom 2 n d * (2 ^ (n - d) - 1)`. -/
theorem qBinom_two_sub_one_mul_eq (n d : ℕ) :
    qBinom 2 (n - 1) d * (2 ^ n - 1) = qBinom 2 n d * (2 ^ (n - d) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases lt_or_ge (d + 1) n with hdn | hnd
    · have hd1 : 0 < 2 ^ (d + 1) - 1 := by
        have : 2 ≤ 2 ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) 2
        omega
      have hexp1 : n - 1 - d = n - (d + 1) := by omega
      apply Nat.eq_of_mul_eq_mul_right hd1
      calc qBinom 2 (n - 1) (d + 1) * (2 ^ n - 1) * (2 ^ (d + 1) - 1)
          = (qBinom 2 (n - 1) (d + 1) * (2 ^ (d + 1) - 1)) * (2 ^ n - 1) := by ring
        _ = (qBinom 2 (n - 1) d * (2 ^ n - 1)) * (2 ^ (n - (d + 1)) - 1) := by
              rw [qBinom_mul_pow_sub_one 2 (n - 1) d, hexp1]; ring
        _ = (qBinom 2 n d * (2 ^ (n - d) - 1)) * (2 ^ (n - (d + 1)) - 1) := by rw [ih]
        _ = qBinom 2 n (d + 1) * (2 ^ (n - (d + 1)) - 1) * (2 ^ (d + 1) - 1) := by
              rw [← qBinom_mul_pow_sub_one 2 n d]; ring
    · rcases eq_or_lt_of_le hnd with rfl | hlt
      · rw [qBinom_eq_zero_of_lt 2 (by omega), zero_mul, Nat.sub_self, pow_zero, Nat.sub_self,
          mul_zero]
      · rw [qBinom_eq_zero_of_lt 2 (by omega), qBinom_eq_zero_of_lt 2 hlt, zero_mul, zero_mul]

/-- Asymptotic ratio of Gaussian `2`-binomial coefficients:
`qBinom 2 (n - 1) d / qBinom 2 n d → 2 ^ (-d)` as `n → ∞`. -/
theorem tendsto_qBinom_two_sub_one_div (d : ℕ) :
    Tendsto (fun n ↦ ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ))
      atTop (𝓝 ((2 : ℝ) ^ (-(d : ℤ)))) := by
  have hinv_pow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnum := (tendsto_const_nhds (x := (2 : ℝ) ^ (-(d : ℤ)))).sub hinv_pow
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_pow
  have hlim : Tendsto
      (fun n : ℕ ↦ ((2 : ℝ) ^ (-(d : ℤ)) - (2⁻¹ : ℝ) ^ n) / ((1 : ℝ) - (2⁻¹ : ℝ) ^ n))
      atTop (𝓝 ((2 : ℝ) ^ (-(d : ℤ)))) := by
    convert hnum.div hden (by norm_num) using 1
    simp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (d + 1)] with n hn
  have hmul : ((qBinom 2 (n - 1) d : ℕ) : ℝ) * ((2 : ℝ) ^ n - 1) =
      ((2 : ℝ) ^ (n - d) - 1) * ((qBinom 2 n d : ℕ) : ℝ) := by
    have hpow1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hpow2 : 1 ≤ 2 ^ (n - d) := Nat.one_le_pow (n - d) 2 (by decide)
    have hcast : ((qBinom 2 (n - 1) d * (2 ^ n - 1) : ℕ) : ℝ) =
        ((qBinom 2 n d * (2 ^ (n - d) - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast (qBinom_two_sub_one_mul_eq n d)
    push_cast [hpow1, hpow2] at hcast
    linarith [hcast]
  have hq_pos : (0 : ℝ) < ((qBinom 2 n d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos 2 (by omega))
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hratio : ((qBinom 2 (n - 1) d : ℕ) : ℝ) / ((qBinom 2 n d : ℕ) : ℝ) =
      ((2 : ℝ) ^ (n - d) - 1) / ((2 : ℝ) ^ n - 1) :=
    (div_eq_div_iff hq_pos.ne' h2n_pos.ne').mpr hmul
  have hpow_sub : (2 : ℝ) ^ (n - d) = (2 : ℝ) ^ n * (2 : ℝ) ^ (-(d : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (n - d), ← zpow_natCast (2 : ℝ) n,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [hratio, hpow_sub, inv_pow]
  field_simp [h2n_ne]

end OrthogonalComplementsAndCounting

section RankProbabilities

/-- The probability `c_n(d, k)` that a surjective linear map `F2Vec n →ₗ[ZMod 2] F2Vec (d - k)`
retains full rank `d - k` on a uniformly random `d`-dimensional linear subspace `U ∈ grFinset n d`,
given by `2 ^ ((d - k) * (n - d)) * qBinom 2 (n - d + k) k / qBinom 2 n d`. -/
noncomputable def flatKernelProb (n d k : ℕ) : ℝ :=
  (2 : ℝ) ^ ((d - k) * (n - d)) * ((qBinom 2 (n - d + k) k : ℕ) : ℝ) /
    ((qBinom 2 n d : ℕ) : ℝ)

/-- Definitional expansion of `flatKernelProb`. -/
lemma flatKernelProb_def (n d k : ℕ) :
    flatKernelProb n d k =
      (2 : ℝ) ^ ((d - k) * (n - d)) * ((qBinom 2 (n - d + k) k : ℕ) : ℝ) /
        ((qBinom 2 n d : ℕ) : ℝ) := rfl

/-- Whenever `r ≤ n`, there exists a surjective linear map `F2Vec n →ₗ[ZMod 2] F2Vec r`. -/
theorem surjective_projPrefix {r n : ℕ} (hrn : r ≤ n) :
    ∃ B : F2Vec n →ₗ[ZMod 2] F2Vec r, Function.Surjective B := by
  let B : F2Vec n →ₗ[ZMod 2] F2Vec r :=
    { toFun := fun x i ↦ x (Fin.castLE hrn i), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨B, fun y ↦ ⟨fun j ↦ if hj : j.1 < r then y ⟨j.1, hj⟩ else 0, ?_⟩⟩
  ext i
  simp [B, Fin.castLE]

private lemma finrank_map_add_finrank_inf_ker {n r : ℕ}
    (B : F2Vec n →ₗ[ZMod 2] F2Vec r) (U : Submodule (ZMod 2) (F2Vec n)) :
    Module.finrank (ZMod 2) (U.map B) +
      Module.finrank (ZMod 2) ↥(U ⊓ LinearMap.ker B) = Module.finrank (ZMod 2) U := by
  let f : U →ₗ[ZMod 2] F2Vec r := B.domRestrict U
  have hrange : LinearMap.range f ≃ₗ[ZMod 2] U.map B :=
    LinearEquiv.ofEq (LinearMap.range f) (U.map B) (by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists, f,
        LinearMap.domRestrict_apply]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩)
  have hker : LinearMap.ker f ≃ₗ[ZMod 2] ↥(U ⊓ LinearMap.ker B) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, ⟨x.2, by simpa [f, LinearMap.mem_ker] using hx⟩⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hx.1⟩, by simpa [f, LinearMap.mem_ker] using hx.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange.finrank_eq, hker.finrank_eq] at hrk

/-- For `k ≤ d ≤ n` and any surjective linear map `B : F2Vec n →ₗ[ZMod 2] F2Vec (d - k)`, the
fraction of `U ∈ grFinset n d` with `finrank (U.map B) = d - k` equals `flatKernelProb n d k`. -/
theorem prob_rank_restrict_eq {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (B : F2Vec n →ₗ[ZMod 2] F2Vec (d - k)) (hB : Function.Surjective B)
    [DecidablePred
      (fun U : Submodule (ZMod 2) (F2Vec n) ↦ Module.finrank (ZMod 2) (U.map B) = d - k)] :
    (((grFinset n d).filter (fun U ↦ Module.finrank (ZMod 2) (U.map B) = d - k)).card : ℝ) /
        ((grFinset n d).card : ℝ) = flatKernelProb n d k := by
  classical
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker B) = n - d + k := by
    have hrk := LinearMap.finrank_range_add_finrank_ker B
    rw [LinearMap.range_eq_top.mpr hB, finrank_top, finrank_f2Vec, finrank_f2Vec] at hrk
    omega
  have hfilter :
      (grFinset n d).filter (fun U ↦ Module.finrank (ZMod 2) (U.map B) = d - k) =
        Finset.univ.filter (fun U : Submodule (ZMod 2) (F2Vec n) ↦
          Module.finrank (ZMod 2) U = d ∧
            Module.finrank (ZMod 2) ↥(U ⊓ LinearMap.ker B) = k) := by
    ext U
    simp only [Finset.mem_filter, mem_grFinset, Finset.mem_univ, true_and]
    have hsum := finrank_map_add_finrank_inf_ker B U
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  have hcard :
      ((grFinset n d).filter (fun U ↦ Module.finrank (ZMod 2) (U.map B) = d - k)).card =
        2 ^ ((d - k) * (n - d)) * qBinom 2 (n - d + k) k := by
    rw [hfilter, Finset.filter_congr_decidable,
      Submodule.card_finrank_eq_and_finrank_inf_eq (LinearMap.ker B) hkd,
      ZMod.card, finrank_f2Vec, hker_dim]
    rw [show n - (n - d + k) = d - k by omega, show n - d + k - k = n - d by omega,
      qBinom_self, mul_one, mul_comm ((n - d) : ℕ) (d - k), mul_comm]
  rw [hcard, card_grFinset, flatKernelProb_def]
  push_cast; rfl

/-- The asymptotic full-rank probability `c(d, k) = ∏_{i=0}^{d-k-1} (1 - 2^{i-d})` for a random
`(d - k) × d` matrix over `ZMod 2`. -/
noncomputable def flatRankLimit (d k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (d - k), (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)))

/-- Definitional expansion of `flatRankLimit`. -/
lemma flatRankLimit_def (d k : ℕ) :
    flatRankLimit d k = ∏ i ∈ Finset.range (d - k), (1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ))) := rfl

private lemma flatRankLimit_factor_pos {d i : ℕ} (hi : i < d) :
    0 < 1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)) := by
  have : (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
  linarith

/-- `flatRankLimit d k` is nonnegative. -/
theorem flatRankLimit_nonneg (d k : ℕ) : 0 ≤ flatRankLimit d k := by
  rw [flatRankLimit_def]
  exact Finset.prod_nonneg fun i hi ↦
    (flatRankLimit_factor_pos (by have := Finset.mem_range.mp hi; omega)).le

/-- `flatRankLimit d k` is at most `1`. -/
theorem flatRankLimit_le_one (d k : ℕ) : flatRankLimit d k ≤ 1 := by
  rw [flatRankLimit_def]
  refine Finset.prod_le_one₀
    (fun i hi ↦ (flatRankLimit_factor_pos (by have := Finset.mem_range.mp hi; omega)).le) ?_
  intro i _
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)) := by positivity
  linarith

private lemma linearIndependent_fin_snoc_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {r : ℕ} (N₀ : Fin r → V) (v : V) :
    LinearIndependent (ZMod 2) (Fin.snoc (α := fun _ ↦ V) N₀ v) ↔
      LinearIndependent (ZMod 2) N₀ ∧ v ∉ Submodule.span (ZMod 2) (Set.range N₀) := by
  constructor
  · intro h
    refine ⟨?_, fun hv ↦ ?_⟩
    · have hcomp := h.comp Fin.castSucc (Fin.castSucc_injective r)
      simpa [Function.comp_def] using hcomp
    · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
      rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul (ZMod 2) (N₀ i))] at hc
      have hzero : ∑ j : Fin (r + 1),
          (Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ c i) 1 j) •
            Fin.snoc (α := fun _ ↦ V) N₀ v j = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul, hc]
        exact add_eq_zero_iff_eq_neg.mpr (neg_eq_self_zmod2 v).symm
      have hlast := (Fintype.linearIndependent_iff.mp h)
        (Fin.snoc (α := fun _ ↦ ZMod 2) (fun i ↦ c i) 1) hzero (Fin.last r)
      simp at hlast
  · rintro ⟨hN₀, hv⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    rw [Fin.sum_univ_castSucc] at hc
    have hlast : c (Fin.last r) = 0 := by
      by_contra hne
      have h1 : c (Fin.last r) = 1 := (zmod2_eq_zero_or_one (c (Fin.last r))).resolve_left hne
      rw [Fin.snoc_last, h1, one_smul] at hc
      apply hv
      have hneg := eq_neg_of_add_eq_zero_right hc
      rw [neg_eq_self_zmod2] at hneg
      have hv_eq : v = ∑ i : Fin r, c i.castSucc • N₀ i := by simpa using hneg
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    rw [Fin.snoc_last, hlast, zero_smul, add_zero] at hc
    exact Fin.lastCases hlast
      ((Fintype.linearIndependent_iff.mp hN₀) (fun i ↦ c i.castSucc) (by simpa using hc)) j

private lemma card_linearIndependent_fin (d r : ℕ) :
    Nat.card {N : Fin r → F2Vec d // LinearIndependent (ZMod 2) N} =
      ∏ i ∈ Finset.range r, (2 ^ d - 2 ^ i) := by
  induction r with
  | zero =>
    have : Nonempty {N : Fin 0 → F2Vec d // LinearIndependent (ZMod 2) N} :=
      ⟨⟨Fin.elim0, linearIndependent_empty_type⟩⟩
    have : Subsingleton {N : Fin 0 → F2Vec d // LinearIndependent (ZMod 2) N} :=
      ⟨fun _ _ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
    rw [Nat.card_unique, Finset.prod_range_zero]
  | succ r ih =>
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    let S := (Finset.univ.filter (fun N₀ : Fin r → F2Vec d ↦ LinearIndependent (ZMod 2) N₀)).sigma
      (fun N₀ ↦ Finset.univ.filter (fun v : F2Vec d ↦ v ∉ Submodule.span (ZMod 2) (Set.range N₀)))
    have hbij :
        (Finset.univ.filter
          (fun N : Fin (r + 1) → F2Vec d ↦ LinearIndependent (ZMod 2) N)).card = S.card := by
      refine Finset.card_bij' (fun N _ ↦ ⟨Fin.init N, N (Fin.last r)⟩)
        (fun p _ ↦ Fin.snoc (α := fun _ ↦ F2Vec d) p.1 p.2) ?_ ?_ ?_ ?_
      · intro N hN
        have hsnoc : LinearIndependent (ZMod 2)
            (Fin.snoc (α := fun _ ↦ F2Vec d) (Fin.init N) (N (Fin.last r))) := by
          simpa [Fin.snoc_init_self] using (Finset.mem_filter.mp hN).2
        simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (linearIndependent_fin_snoc_iff (Fin.init N) (N (Fin.last r))).mp hsnoc
      · rintro ⟨N₀, v⟩ hp
        simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (linearIndependent_fin_snoc_iff N₀ v).mpr hp⟩
      · intro N _
        exact Fin.snoc_init_self N
      · rintro ⟨N₀, v⟩ _
        ext1
        · ext i j; simp
        · simp
    rw [hbij, Finset.card_sigma]
    have hfib : ∀ N₀ ∈ Finset.univ.filter
        (fun N₀ : Fin r → F2Vec d ↦ LinearIndependent (ZMod 2) N₀),
        (Finset.univ.filter (fun v : F2Vec d ↦
          v ∉ Submodule.span (ZMod 2) (Set.range N₀))).card = 2 ^ d - 2 ^ r := by
      intro N₀ hN₀
      have hdimU : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range N₀)) = r := by
        rw [finrank_span_eq_card (Finset.mem_filter.mp hN₀).2, Fintype.card_fin]
      have hcardU :
          (Finset.univ.filter (fun v : F2Vec d ↦
            v ∈ Submodule.span (ZMod 2) (Set.range N₀))).card = 2 ^ r := by
        rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdimU]
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F2Vec d)))
        (p := fun v ↦ v ∈ Submodule.span (ZMod 2) (Set.range N₀))
      rw [Finset.card_univ, card_f2Vec, hcardU] at hadd
      have hnot : (Finset.univ.filter (fun v : F2Vec d ↦
          v ∉ Submodule.span (ZMod 2) (Set.range N₀))).card =
          (Finset.univ.filter (fun v : F2Vec d ↦
            ¬ v ∈ Submodule.span (ZMod 2) (Set.range N₀))).card := by congr!
      rw [hnot]; omega
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, ih, Finset.prod_range_succ]

private lemma span_range_eq_top_iff_linearIndependent_transpose {d r : ℕ}
    (M : Fin d → F2Vec r) :
    Submodule.span (ZMod 2) (Set.range M) = ⊤ ↔
      LinearIndependent (ZMod 2) (fun (i : Fin r) (j : Fin d) ↦ M j i) := by
  let N : Fin r → F2Vec d := fun i j ↦ M j i
  constructor
  · intro hspan
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : c ∈ Submodule.euclideanDual (Submodule.span (ZMod 2) (Set.range M)) := by
      rw [Submodule.mem_euclideanDual_span]
      rintro _ ⟨j, rfl⟩
      rw [dotProduct_comm]
      calc dotProduct c (M j) = (∑ i : Fin r, c i • N i) j := by
              simp [dotProduct, N, smul_eq_mul, Finset.sum_apply]
        _ = 0 := by rw [hc]; rfl
    rw [hspan, Submodule.euclideanDual_top_eq_bot] at hmem
    exact fun i ↦ congr_fun hmem i
  · intro hN
    by_contra hne
    let S := Submodule.span (ZMod 2) (Set.range M)
    have hdim_lt : Module.finrank (ZMod 2) S < r := by
      simpa [finrank_top, finrank_f2Vec] using
        Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    have hdual_pos : 0 < Module.finrank (ZMod 2) (Submodule.euclideanDual S) := by
      rw [finrank_euclideanDual_f2Vec]; omega
    have hdual_ne : Submodule.euclideanDual S ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdual_pos; omega
    obtain ⟨c, hcS, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne
    have hsum : ∑ i : Fin r, c i • N i = 0 := by
      ext j
      have hdot := Submodule.mem_euclideanDual.mp hcS (M j)
        (Submodule.subset_span (Set.mem_range_self j))
      rw [dotProduct_comm] at hdot
      simpa [Finset.sum_apply, dotProduct, N, smul_eq_mul] using hdot
    exact hc0 (funext ((Fintype.linearIndependent_iff.mp hN) c hsum))

/-- `flatRankLimit d k` equals the probability that a uniformly random
`d`-tuple `M : Fin d → F2Vec (d - k)` spans `F2Vec (d - k)`. -/
theorem flatRankLimit_eq_prob_fullRank (d k : ℕ)
    [DecidablePred (fun M : Fin d → F2Vec (d - k) ↦
      Submodule.span (ZMod 2) (Set.range M) = ⊤)] :
    flatRankLimit d k =
      ((Finset.univ.filter (fun M : Fin d → F2Vec (d - k) ↦
          Submodule.span (ZMod 2) (Set.range M) = ⊤)).card : ℝ) /
        ((Fintype.card (Fin d → F2Vec (d - k)) : ℕ) : ℝ) := by
  classical
  let e : (Fin d → F2Vec (d - k)) ≃ (Fin (d - k) → F2Vec d) := Equiv.piComm _
  have hbij :
      (Finset.univ.filter (fun M : Fin d → F2Vec (d - k) ↦
        Submodule.span (ZMod 2) (Set.range M) = ⊤)).card =
      Nat.card {N : Fin (d - k) → F2Vec d // LinearIndependent (ZMod 2) N} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun M _ ↦ e M) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro M hM
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (span_range_eq_top_iff_linearIndependent_transpose M).mp (Finset.mem_filter.mp hM).2⟩
    · intro N hN
      refine ⟨e.symm N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply N⟩
      exact (span_range_eq_top_iff_linearIndependent_transpose (e.symm N)).mpr
        (by simpa [e] using (Finset.mem_filter.mp hN).2)
  rw [hbij, card_linearIndependent_fin]
  have hden : ((Fintype.card (Fin d → F2Vec (d - k)) : ℕ) : ℝ) =
      ∏ _i ∈ Finset.range (d - k), (2 : ℝ) ^ d := by
    rw [Fintype.card_fun, card_f2Vec, Fintype.card_fin, Finset.prod_const, Finset.card_range]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm (d - k) d]
  rw [hden, Nat.cast_prod, ← Finset.prod_div_distrib, flatRankLimit_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpow_le : 2 ^ i ≤ 2 ^ d :=
    Nat.pow_le_pow_right (by decide) (by have := Finset.mem_range.mp hi; omega)
  rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h2d]

/-- As `n → ∞`, `flatKernelProb n d k` converges to `flatRankLimit d k`. -/
theorem tendsto_flatKernelProb {d k : ℕ} (hkd : k ≤ d) :
    Tendsto (fun n ↦ flatKernelProb n d k) atTop (𝓝 (flatRankLimit d k)) := by
  have h2_inv : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hnum_lim :
      Tendsto (fun n ↦ ∏ j ∈ Finset.range k, (1 - (2⁻¹ : ℝ) ^ (n - d + k - j)))
        atTop (𝓝 (∏ _j ∈ Finset.range k, (1 : ℝ))) := by
    refine tendsto_finset_prod_of_forall _ _ _ fun j _ ↦ ?_
    have hshift : Tendsto (fun n : ℕ ↦ n - d + k - j) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + d + j, fun n hn ↦ by omega⟩
    simpa using tendsto_const_nhds.sub (h2_inv.comp hshift)
  have hden_lim :
      Tendsto (fun n ↦ ∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (n - j)))
        atTop (𝓝 (∏ _j ∈ Finset.range d, (1 : ℝ))) := by
    refine tendsto_finset_prod_of_forall _ _ _ fun j _ ↦ ?_
    have hshift : Tendsto (fun n : ℕ ↦ n - j) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + j, fun n hn ↦ by omega⟩
    simpa using tendsto_const_nhds.sub (h2_inv.comp hshift)
  have hlim :
      Tendsto (fun n ↦
        (∏ j ∈ Finset.range k, (1 - (2⁻¹ : ℝ) ^ (n - d + k - j))) /
          (∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (n - j))) * flatRankLimit d k)
        atTop (𝓝 (flatRankLimit d k)) := by
    convert (hnum_lim.div hden_lim (by simp)).mul (tendsto_const_nhds (x := flatRankLimit d k))
      using 1
    simp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  have h2gt : (1 : ℝ) < 2 := by norm_num
  have hq1 : ((qBinom 2 (n - d + k) k : ℕ) : ℝ) =
      (2 : ℝ) ^ (k * (n - d)) * (∏ j ∈ Finset.range k, (1 - (2⁻¹ : ℝ) ^ (n - d + k - j))) /
        (∏ j ∈ Finset.range k, (1 - (2⁻¹ : ℝ) ^ (j + 1))) := by
    rw [qBinom_natCast, Nat.cast_ofNat,
      qBinom_eq_pow_mul_prod_div_prod h2gt (by omega : k ≤ n - d + k)]
    simp [show n - d + k - k = n - d by omega]
  have hq2 : ((qBinom 2 n d : ℕ) : ℝ) =
      (2 : ℝ) ^ (d * (n - d)) * (∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (n - j))) /
        (∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (j + 1))) := by
    rw [qBinom_natCast, Nat.cast_ofNat, qBinom_eq_pow_mul_prod_div_prod h2gt hn]
  have hsplit : ∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (j + 1)) =
      (∏ j ∈ Finset.range k, (1 - (2⁻¹ : ℝ) ^ (j + 1))) * flatRankLimit d k := by
    conv_lhs => rw [← Nat.add_sub_cancel' hkd, Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j ↦ 1 - (2⁻¹ : ℝ) ^ (k + j + 1)) (d - k),
      flatRankLimit_def]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < d - k := Finset.mem_range.mp hi
    rw [show k + (d - k - 1 - i) + 1 = d - i by omega, inv_pow,
      ← zpow_natCast (2 : ℝ) (d - i), ← zpow_neg]
    congr 2; omega
  have hden_k_ne : (∏ j ∈ Finset.range k, (1 - (2⁻¹ : ℝ) ^ (j + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      have : (2⁻¹ : ℝ) ^ (j + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
  have hden_n_ne : (∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (n - j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      have : 1 ≤ n - j := by have := Finset.mem_range.mp hj; omega
      have : (2⁻¹ : ℝ) ^ (n - j) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
  have hpow_2 : (2 : ℝ) ^ ((d - k) * (n - d)) * (2 : ℝ) ^ (k * (n - d)) =
      (2 : ℝ) ^ (d * (n - d)) := by
    rw [← pow_add, ← add_mul, Nat.sub_add_cancel hkd]
  have hpow_ne : (2 : ℝ) ^ (d * (n - d)) ≠ 0 := by positivity
  have hC_ne : flatRankLimit d k ≠ 0 := by
    rw [flatRankLimit_def, Finset.prod_ne_zero_iff]
    intro i hi
    exact (flatRankLimit_factor_pos (by have := Finset.mem_range.mp hi; omega)).ne'
  have halg : ∀ (P2 P3 P4 N1 D1 Pk C : ℝ), P2 * P3 = P4 → P4 ≠ 0 → D1 ≠ 0 → Pk ≠ 0 → C ≠ 0 →
      (N1 / D1) * C = P2 * (P3 * N1 / Pk) / (P4 * D1 / (Pk * C)) := by
    intro P2 P3 P4 N1 D1 Pk C hP hP4 hD1 hPk hC
    field_simp
    rw [mul_assoc _ P2 P3, hP]
  rw [flatKernelProb_def, hq1, hq2, hsplit]
  exact halg _ _ _ _ _ _ _ hpow_2 hpow_ne hden_n_ne hden_k_ne hC_ne

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hf0' : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hf1' : ∀ i ∈ s, f i ≤ 1 := fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : 0 ≤ 1 - f a := sub_nonneg.mpr (hf1 a (Finset.mem_insert_self a s))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul := mul_le_mul_of_nonneg_left (ih hf0' hf1') ha1
    nlinarith [mul_nonneg ha0 (Finset.sum_nonneg hf0')]

/-- Lower bound `1 - 2 ^ (-k) ≤ flatRankLimit d k` for `k ≤ d`. -/
theorem one_sub_two_pow_neg_le_flatRankLimit {d k : ℕ} (hkd : k ≤ d) :
    1 - (2 : ℝ) ^ (-(k : ℤ)) ≤ flatRankLimit d k := by
  rw [flatRankLimit_def]
  have hbern := one_sub_sum_le_prod_one_sub (Finset.range (d - k))
    (fun i ↦ (2 : ℝ) ^ ((i : ℤ) - (d : ℤ))) (fun _ _ ↦ by positivity)
    (fun i hi ↦ zpow_le_one_of_nonpos₀ (by norm_num) (by have := Finset.mem_range.mp hi; omega))
  have hsum : ∑ i ∈ Finset.range (d - k), (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)) =
      (2 : ℝ) ^ (-(k : ℤ)) - (2 : ℝ) ^ (-(d : ℤ)) := by
    have hfac : ∀ i : ℕ, (2 : ℝ) ^ ((i : ℤ) - (d : ℤ)) =
        (2 : ℝ) ^ (-(d : ℤ)) * (2 : ℝ) ^ i := fun i ↦ by
      rw [← zpow_natCast (2 : ℝ) i, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    simp_rw [hfac, ← Finset.mul_sum]
    have hgeom : ∑ i ∈ Finset.range (d - k), (2 : ℝ) ^ i = (2 : ℝ) ^ (d - k) - 1 := by
      linarith [geom_sum_mul (2 : ℝ) (d - k)]
    rw [hgeom, mul_sub, mul_one, ← zpow_natCast (2 : ℝ) (d - k),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; omega
  have h2d : 0 ≤ (2 : ℝ) ^ (-(d : ℤ)) := by positivity
  linarith

/-- The probability `c_d` that a random `d × d` matrix over `ZMod 2` with independent random
nonzero columns is nonsingular. -/
noncomputable def nonsingularNonzeroProb (d : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun M : Fin d → {v : F2Vec d // v ≠ 0} ↦
      LinearIndependent (ZMod 2) (fun j ↦ (M j).1))).card : ℝ) /
    ((Fintype.card (Fin d → {v : F2Vec d // v ≠ 0}) : ℕ) : ℝ)

/-- Definitional expansion of `nonsingularNonzeroProb`. -/
lemma nonsingularNonzeroProb_def (d : ℕ) :
    nonsingularNonzeroProb d = by
      classical
      exact ((Finset.univ.filter (fun M : Fin d → {v : F2Vec d // v ≠ 0} ↦
          LinearIndependent (ZMod 2) (fun j ↦ (M j).1))).card : ℝ) /
        ((Fintype.card (Fin d → {v : F2Vec d // v ≠ 0}) : ℕ) : ℝ) := rfl

/-- Product formula for `nonsingularNonzeroProb`:
`nonsingularNonzeroProb d = ∏ i ∈ Finset.range d, (1 - (2 ^ i - 1) / (2 ^ d - 1))`. -/
theorem nonsingularNonzeroProb_eq_prod (d : ℕ) :
    nonsingularNonzeroProb d =
      ∏ i ∈ Finset.range d, (1 - ((2 : ℝ) ^ i - 1) / ((2 : ℝ) ^ d - 1)) := by
  classical
  cases d with
  | zero =>
    have hcard_num : (Finset.univ.filter (fun M : Fin 0 → {v : F2Vec 0 // v ≠ 0} ↦
        LinearIndependent (ZMod 2) (fun j ↦ (M j).1))).card = 1 := by
      have huniv : Finset.univ.filter (fun M : Fin 0 → {v : F2Vec 0 // v ≠ 0} ↦
          LinearIndependent (ZMod 2) (fun j ↦ (M j).1)) = Finset.univ := by ext M; simp
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    rw [nonsingularNonzeroProb_def, hcard_num, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simp
  | succ m =>
    have hbij :
        (Finset.univ.filter (fun M : Fin (m + 1) → {v : F2Vec (m + 1) // v ≠ 0} ↦
          LinearIndependent (ZMod 2) (fun j ↦ (M j).1))).card =
        Nat.card {M : Fin (m + 1) → F2Vec (m + 1) // LinearIndependent (ZMod 2) M} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun M _ j ↦ (M j).1)
        (fun M hM ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩)
        (fun _ _ _ _ h ↦ funext fun j ↦ Subtype.ext (congr_fun h j)) ?_
      intro M hM
      have hli := (Finset.mem_filter.mp hM).2
      exact ⟨fun j ↦ ⟨M j, hli.ne_zero j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩, rfl⟩
    have hcard_nz : Fintype.card {v : F2Vec (m + 1) // v ≠ 0} = 2 ^ (m + 1) - 1 := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (F2Vec (m + 1)))) (p := (· ≠ 0))
      have h0 : (Finset.univ.filter (fun v : F2Vec (m + 1) ↦ ¬ v ≠ 0)).card = 1 := by
        rw [show Finset.univ.filter (fun v : F2Vec (m + 1) ↦ ¬ v ≠ 0) = {0} by ext v; simp,
          Finset.card_singleton]
      rw [← Fintype.card_subtype, Finset.card_univ, card_f2Vec, h0] at hadd
      omega
    have hden : ((Fintype.card (Fin (m + 1) → {v : F2Vec (m + 1) // v ≠ 0}) : ℕ) : ℝ) =
        ∏ _i ∈ Finset.range (m + 1), ((2 : ℝ) ^ (m + 1) - 1) := by
      rw [Fintype.card_fun, hcard_nz, Fintype.card_fin, Finset.prod_const, Finset.card_range]
      push_cast [Nat.one_le_pow (m + 1) 2 (by decide)]; rfl
    rw [nonsingularNonzeroProb_def, hbij, card_linearIndependent_fin, hden, Nat.cast_prod,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpow_le : 2 ^ i ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi).le
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have h2d_sub : (2 : ℝ) ^ (m + 1) - 1 ≠ 0 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (m + 1) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    rw [one_sub_div h2d_sub]
    ring_nf

/-- For `1 ≤ d`, `nonsingularNonzeroProb d = ∏ i ∈ Finset.Ico 1 d, (1 - (2 ^ i - 1) / (2 ^ d - 1))`.
-/
theorem nonsingularNonzeroProb_eq_prod_Ico {d : ℕ} (hd : 1 ≤ d) :
    nonsingularNonzeroProb d =
      ∏ i ∈ Finset.Ico 1 d, (1 - ((2 : ℝ) ^ i - 1) / ((2 : ℝ) ^ d - 1)) := by
  rw [nonsingularNonzeroProb_eq_prod]
  have hr : Finset.range d = Finset.Ico 0 d := by ext i; simp
  rw [hr, ← Finset.mul_prod_erase (Finset.Ico 0 d) _ (Finset.mem_Ico.mpr ⟨le_rfl, hd⟩)]
  have herase : (Finset.Ico 0 d).erase 0 = Finset.Ico 1 d := by ext i; simp; omega
  rw [herase]; norm_num

/-- For `2 ≤ d`, `flatRankLimit d 0 < nonsingularNonzeroProb d`. -/
theorem flatRankLimit_zero_lt_nonsingularNonzeroProb {d : ℕ} (hd : 2 ≤ d) :
    flatRankLimit d 0 < nonsingularNonzeroProb d := by
  rw [flatRankLimit_def, Nat.sub_zero, nonsingularNonzeroProb_eq_prod]
  refine prod_lt_prod_of_pos ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun i hi ↦ flatRankLimit_factor_pos (Finset.mem_range.mp hi)) fun i hi ↦ ?_
  have hid : i < d := Finset.mem_range.mp hi
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2d_gt : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
  have h2i_lt : (2 : ℝ) ^ i < (2 : ℝ) ^ d := pow_lt_pow_right₀ (by norm_num) hid
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have hdiff : ((2 : ℝ) ^ i - 1) / ((2 : ℝ) ^ d - 1) < (2 : ℝ) ^ i / (2 : ℝ) ^ d := by
    rw [div_lt_div_iff₀ (by linarith) h2d_pos]; nlinarith
  linarith

private lemma flatRankLimit_zero_eq_prod_inv (d : ℕ) :
    flatRankLimit d 0 = ∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (j + 1)) := by
  rw [flatRankLimit_def, Nat.sub_zero,
    ← Finset.prod_range_reflect (fun i ↦ 1 - (2 : ℝ) ^ ((i : ℤ) - (d : ℤ))) d]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjd : j < d := Finset.mem_range.mp hj
  rw [inv_pow, ← zpow_natCast (2 : ℝ) (j + 1), ← zpow_neg]
  congr 2; omega

/-- For every `d`, `(qBinomConst 2)⁻¹ < flatRankLimit d 0`. -/
theorem qBinomConst_two_inv_lt_flatRankLimit_zero (d : ℕ) :
    (qBinomConst 2)⁻¹ < flatRankLimit d 0 := by
  have hle : ∏ j ∈ Finset.range (d + 1), (1 - (2⁻¹ : ℝ) ^ (j + 1))⁻¹ ≤ qBinomConst 2 :=
    prod_range_le_qBinomConst (by norm_num) (d + 1)
  have hpos_prod : 0 < ∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (j + 1))⁻¹ :=
    Finset.prod_pos fun j _ ↦ inv_pos.mpr <| by
      have : (2⁻¹ : ℝ) ^ (j + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith
  have hpos_pow : (0 : ℝ) < (2⁻¹ : ℝ) ^ (d + 1) := by positivity
  have hlast : 1 < (1 - (2⁻¹ : ℝ) ^ (d + 1))⁻¹ := one_lt_inv_iff₀.mpr ⟨by
    have : (2⁻¹ : ℝ) ^ (d + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith, by linarith⟩
  have hltC : ∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (j + 1))⁻¹ < qBinomConst 2 :=
    (lt_mul_of_one_lt_right hpos_prod hlast).trans_le
      ((Finset.prod_range_succ (fun j ↦ (1 - (2⁻¹ : ℝ) ^ (j + 1))⁻¹) d).symm ▸ hle)
  have hinv_lt := inv_strictAnti₀ hpos_prod hltC
  rw [Finset.prod_inv_distrib] at hinv_lt
  simpa only [inv_inv, ← flatRankLimit_zero_eq_prod_inv] using hinv_lt

/-- For every `d`, `(qBinomConst 2)⁻¹ < nonsingularNonzeroProb d`. -/
theorem qBinomConst_two_inv_lt_nonsingularNonzeroProb (d : ℕ) :
    (qBinomConst 2)⁻¹ < nonsingularNonzeroProb d := by
  rcases lt_or_ge d 2 with hd | hd
  · rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
      simp [nonsingularNonzeroProb_eq_prod, inv_lt_one_of_one_lt₀ one_lt_qBinomConst_two]
  · exact (qBinomConst_two_inv_lt_flatRankLimit_zero d).trans
      (flatRankLimit_zero_lt_nonsingularNonzeroProb hd)

/-- As `d → ∞`, `flatRankLimit d 0` converges to `(qBinomConst 2)⁻¹`. -/
theorem tendsto_flatRankLimit_zero :
    Tendsto (fun d ↦ flatRankLimit d 0) atTop (𝓝 (qBinomConst 2)⁻¹) := by
  have hmult := multipliable_qBinomConst (q := (2 : ℝ)) (by norm_num)
  have hprod : Tendsto (fun d : ℕ ↦ ∏ j ∈ Finset.range d, (1 - (2⁻¹ : ℝ) ^ (j + 1))⁻¹)
      atTop (𝓝 (qBinomConst 2)) := by
    rw [qBinomConst_def]; exact hmult.hasProd.tendsto_prod_nat
  refine (hprod.inv₀ (qBinomConst_pos (by norm_num)).ne').congr fun d ↦ ?_
  rw [← Finset.prod_inv_distrib, flatRankLimit_zero_eq_prod_inv]
  exact Finset.prod_congr rfl fun _ _ ↦ inv_inv _

/-- As `d → ∞`, `nonsingularNonzeroProb d` converges to `(qBinomConst 2)⁻¹`. -/
theorem tendsto_nonsingularNonzeroProb :
    Tendsto nonsingularNonzeroProb atTop (𝓝 (qBinomConst 2)⁻¹) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp tendsto_flatRankLimit_zero) (ε / 2) (by linarith)
  have hm_ub : flatRankLimit m 0 < (qBinomConst 2)⁻¹ + ε / 2 := by
    linarith [(abs_lt.mp (hm m le_rfl)).2]
  have hprefix :
      Tendsto (fun d : ℕ ↦
        ∏ j ∈ Finset.range m, (1 - ((2 : ℝ) ^ (d - 1 - j) - 1) / ((2 : ℝ) ^ d - 1)))
        atTop (𝓝 (flatRankLimit m 0)) := by
    rw [flatRankLimit_zero_eq_prod_inv]
    refine tendsto_finset_prod_of_forall _ _ _ fun j _ ↦ ?_
    have h2inv : Tendsto (fun d : ℕ ↦ (2⁻¹ : ℝ) ^ d) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hterm :
        Tendsto (fun d : ℕ ↦ ((2 : ℝ) ^ (d - 1 - j) - 1) / ((2 : ℝ) ^ d - 1))
          atTop (𝓝 ((2⁻¹ : ℝ) ^ (j + 1))) := by
      have h0 : Tendsto (fun d : ℕ ↦ ((2⁻¹ : ℝ) ^ (j + 1) - (2⁻¹ : ℝ) ^ d) / (1 - (2⁻¹ : ℝ) ^ d))
          atTop (𝓝 ((2⁻¹ : ℝ) ^ (j + 1))) := by
        convert ((tendsto_const_nhds (x := (2⁻¹ : ℝ) ^ (j + 1))).sub h2inv).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub h2inv) (by norm_num) using 1
        simp
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (j + 1)] with d hd
      have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
      have h2j : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      have hsub : (2 : ℝ) ^ (d - 1 - j) = (2 : ℝ) ^ d * ((2 : ℝ) ^ (j + 1))⁻¹ := by
        rw [← zpow_natCast (2 : ℝ) (d - 1 - j), ← zpow_natCast (2 : ℝ) d,
          ← zpow_natCast (2 : ℝ) (j + 1), ← zpow_neg, ← zpow_add₀ (by norm_num)]
        congr 1; omega
      have hinv1 : (2⁻¹ : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1))⁻¹ := inv_pow 2 (j + 1)
      have hinv2 : (2⁻¹ : ℝ) ^ d = ((2 : ℝ) ^ d)⁻¹ := inv_pow 2 d
      rw [hsub, hinv1, hinv2]
      field_simp [h2d, h2j]
    exact tendsto_const_nhds.sub hterm
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hprefix) (ε / 2) (by linarith)
  refine ⟨max m N₀, fun d hd ↦ ?_⟩
  have hdm : m ≤ d := (le_max_left m N₀).trans hd
  have hprefix_ub :
      ∏ j ∈ Finset.range m, (1 - ((2 : ℝ) ^ (d - 1 - j) - 1) / ((2 : ℝ) ^ d - 1)) <
        (qBinomConst 2)⁻¹ + ε := by
    linarith [(abs_lt.mp (hN₀ d ((le_max_right m N₀).trans hd))).2]
  let f : ℕ → ℝ := fun r ↦ 1 - ((2 : ℝ) ^ (d - 1 - r) - 1) / ((2 : ℝ) ^ d - 1)
  have hfac : ∀ r < d, 0 ≤ f r ∧ f r ≤ 1 := fun r hr ↦ by
    have h2d_gt : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
    have h2r_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1 - r) := one_le_pow₀ (by norm_num)
    have h2r_le : (2 : ℝ) ^ (d - 1 - r) ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)), ?_⟩
    have hnn : 0 ≤ ((2 : ℝ) ^ (d - 1 - r) - 1) / ((2 : ℝ) ^ d - 1) :=
      div_nonneg (by linarith) (by linarith)
    dsimp only [f]; linarith
  have hsplit : nonsingularNonzeroProb d =
      (∏ j ∈ Finset.range m, f j) * ∏ j ∈ Finset.range (d - m), f (m + j) := by
    rw [nonsingularNonzeroProb_eq_prod,
      ← Finset.prod_range_reflect (fun i ↦ 1 - ((2 : ℝ) ^ i - 1) / ((2 : ℝ) ^ d - 1)) d]
    have hr : Finset.range d = Finset.range (m + (d - m)) :=
      congrArg Finset.range (Nat.add_sub_cancel' hdm).symm
    change (∏ j ∈ Finset.range d, f j) = _
    rw [hr, Finset.prod_range_add]
  have htail_le : ∏ j ∈ Finset.range (d - m), f (m + j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj ↦ (hfac _ (by have := Finset.mem_range.mp hj; omega)).1)
      (fun j hj ↦ (hfac _ (by have := Finset.mem_range.mp hj; omega)).2)
  have hpref_nonneg : 0 ≤ ∏ j ∈ Finset.range m, f j :=
    Finset.prod_nonneg fun j hj ↦ (hfac j ((Finset.mem_range.mp hj).trans_le hdm)).1
  have hns_ub : nonsingularNonzeroProb d ≤ ∏ j ∈ Finset.range m, f j :=
    hsplit ▸ mul_le_of_le_one_right hpref_nonneg htail_le
  have hns_lb := qBinomConst_two_inv_lt_nonsingularNonzeroProb d
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Explicit numerical bounds `(0.2887 : ℝ) < (qBinomConst 2)⁻¹ ∧ (qBinomConst 2)⁻¹ < 0.2888`. -/
theorem qBinomConst_two_inv_bounds :
    (0.2887 : ℝ) < (qBinomConst 2)⁻¹ ∧ (qBinomConst 2)⁻¹ < 0.2888 := by
  have hP15_eq : flatRankLimit 15 0 =
      ((∏ j ∈ Finset.range 15, (2 ^ (j + 1) - 1) : ℕ) : ℝ) / ((2 : ℝ) ^ 120) := by
    rw [flatRankLimit_zero_eq_prod_inv]
    have hterm : ∀ j : ℕ, 1 - (2⁻¹ : ℝ) ^ (j + 1) =
        (((2 ^ (j + 1) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1)) := fun j ↦ by
      push_cast [Nat.one_le_pow (j + 1) 2 (by decide)]; rw [inv_pow]
      have h2j : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      field_simp [h2j]
    simp_rw [hterm, Finset.prod_div_distrib, Nat.cast_prod]
    congr 1; rw [Finset.prod_pow_eq_pow_sum]; norm_num [Finset.sum_range_succ]
  have hP15_lt : flatRankLimit 15 0 < 0.2888 := by
    rw [hP15_eq, div_lt_iff₀ (by positivity)]; norm_num [Finset.prod_range_succ]
  have hP15_gt : (0.2887 : ℝ) < flatRankLimit 15 0 * (1 - (2⁻¹ : ℝ) ^ 15) := by
    rw [hP15_eq]
    have hnum : (0.2887 : ℝ) * (2 : ℝ) ^ 135 <
        ((∏ j ∈ Finset.range 15, (2 ^ (j + 1) - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ 15 - 1) := by
      norm_num [Finset.prod_range_succ]
    have hdiv : ((∏ j ∈ Finset.range 15, (2 ^ (j + 1) - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 120 *
        (1 - (2⁻¹ : ℝ) ^ 15) =
        (((∏ j ∈ Finset.range 15, (2 ^ (j + 1) - 1) : ℕ) : ℝ) * ((2 : ℝ) ^ 15 - 1)) /
          (2 : ℝ) ^ 135 := by
      rw [inv_pow]; field_simp
    rw [hdiv, lt_div_iff₀ (by positivity)]; exact hnum
  have htail_ge : ∀ d ≥ 15, flatRankLimit 15 0 * (1 - (2⁻¹ : ℝ) ^ 15) ≤ flatRankLimit d 0 := by
    intro d hd
    have hsplit : flatRankLimit d 0 =
        flatRankLimit 15 0 * ∏ i ∈ Finset.range (d - 15), (1 - (2⁻¹ : ℝ) ^ (15 + i + 1)) := by
      rw [flatRankLimit_zero_eq_prod_inv, flatRankLimit_zero_eq_prod_inv]
      conv_lhs => rw [← Nat.add_sub_cancel' hd, Finset.prod_range_add]
    have hbern := one_sub_sum_le_prod_one_sub (Finset.range (d - 15))
      (fun i ↦ (2⁻¹ : ℝ) ^ (15 + i + 1)) (fun _ _ ↦ by positivity)
      (fun _ _ ↦ (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)).le)
    have hsum_le : ∑ i ∈ Finset.range (d - 15), (2⁻¹ : ℝ) ^ (15 + i + 1) ≤ (2⁻¹ : ℝ) ^ 15 := by
      have hfac : ∀ i, (2⁻¹ : ℝ) ^ (15 + i + 1) = (2⁻¹ : ℝ) ^ 15 * (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ i :=
        fun i ↦ by rw [show 15 + i + 1 = 15 + 1 + i by omega, pow_add, pow_add, pow_one]
      simp_rw [hfac, mul_assoc, ← Finset.mul_sum]
      have hgeom : (∑ i ∈ Finset.range (d - 15), (2⁻¹ : ℝ) ^ i) ≤ 2 := by
        have h2 := geom_sum_mul (2⁻¹ : ℝ) (d - 15)
        have h3 : 0 ≤ (2⁻¹ : ℝ) ^ (d - 15) := by positivity
        linarith
      nlinarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ 15 by positivity]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (by linarith) (flatRankLimit_nonneg 15 0)
  have hlb := ge_of_tendsto tendsto_flatRankLimit_zero
    ((eventually_ge_atTop 15).mono fun d hd ↦ htail_ge d hd)
  exact ⟨hP15_gt.trans_le hlb, (qBinomConst_two_inv_lt_flatRankLimit_zero 15).trans hP15_lt⟩

end RankProbabilities

section FlatLowerBound

private lemma card_aff_inter_preimage_eq {n d k : ℕ} (hkd : k ≤ d)
    (B : F2Vec n →ₗ[ZMod 2] F2Vec (d - k)) (S : Finset (F2Vec (d - k)))
    {Q : AffineSubspace (ZMod 2) (F2Vec n)} (hQ : Q ∈ affFinset n d)
    (hmap : Module.finrank (ZMod 2) (Q.direction.map B) = d - k)
    [DecidablePred (· ∈ Q)] :
    ((Finset.univ.filter (fun x ↦ B x ∈ S)).filter (· ∈ Q)).card = S.card * 2 ^ k := by
  classical
  obtain ⟨⟨x₀, hx₀⟩, hdimQ⟩ := mem_affFinset.mp hQ
  have htop : Q.direction.map B = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hmap, finrank_f2Vec])
  have hker_dim : Module.finrank (ZMod 2) ↥(Q.direction ⊓ LinearMap.ker B) = k := by
    have hsum := finrank_map_add_finrank_inf_ker B Q.direction
    rw [hmap, hdimQ] at hsum
    exact Nat.add_left_cancel (hsum.trans (Nat.sub_add_cancel hkd).symm)
  have hfib_card : ∀ y : F2Vec (d - k),
      (Finset.univ.filter (fun x : F2Vec n ↦ x ∈ Q ∧ B x = y)).card = 2 ^ k := by
    intro y
    obtain ⟨u₀, hu₀, hBu₀⟩ := Submodule.mem_map.mp (htop ▸ Submodule.mem_top : y - B x₀ ∈ _)
    let xy := x₀ + u₀
    have hxyQ : xy ∈ Q := by
      simpa [xy, vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hu₀ hx₀
    have hBxy : B xy = y := by simp [xy, map_add, hBu₀]
    have hbij : Fintype.card ↥(Q.direction ⊓ LinearMap.ker B) =
        (Finset.univ.filter (fun x : F2Vec n ↦ x ∈ Q ∧ B x = y)).card := by
      refine Finset.card_bij (fun u _ ↦ xy + u.1) ?_ ?_ ?_
      · intro u _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simpa [vadd_eq_add, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction u.2.1 hxyQ
        · rw [map_add, hBxy, LinearMap.mem_ker.mp u.2.2, add_zero]
      · intro u₁ _ u₂ _ h
        exact Subtype.ext (add_left_cancel h)
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        refine ⟨⟨x - xy, AffineSubspace.vsub_mem_direction hx'.1 hxyQ,
          LinearMap.mem_ker.mpr (by rw [map_sub, hx'.2, hBxy, sub_self])⟩,
          Finset.mem_univ _, add_sub_cancel xy x⟩
    rw [← hbij, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hker_dim]
  have hpart :
      (Finset.univ.filter (fun x ↦ B x ∈ S)).filter (· ∈ Q) =
        S.biUnion (fun y ↦ Finset.univ.filter (fun x : F2Vec n ↦ x ∈ Q ∧ B x = y)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨hxS, hxQ⟩ ↦ ⟨B x, hxS, hxQ, rfl⟩, fun ⟨_, hyS, hxQ, hBx⟩ ↦ ⟨hBx ▸ hyS, hxQ⟩⟩
  have hdisj : (S : Set (F2Vec (d - k))).PairwiseDisjoint
      (fun y ↦ Finset.univ.filter (fun x : F2Vec n ↦ x ∈ Q ∧ B x = y)) := by
    intro y₁ _ y₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter] at hx₁ hx₂
    exact hne (hx₁.2.2.symm.trans hx₂.2.2)
  rw [hpart, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun y _ ↦ hfib_card y, Finset.sum_const, smul_eq_mul]

/-- For `k ≤ d ≤ n`, a surjective linear map `B : F2Vec n →ₗ[ZMod 2] F2Vec (d - k)`, and any
subset `S : Finset (F2Vec (d - k))`, the preimage `A = {x | B x ∈ S}` satisfies
`flatKernelProb n d k ≤ flatStat n d (S.card * 2 ^ k) A`. -/
theorem flatStat_preimage_ge {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n)
    (B : F2Vec n →ₗ[ZMod 2] F2Vec (d - k)) (hB : Function.Surjective B)
    (S : Finset (F2Vec (d - k))) :
    flatKernelProb n d k ≤
      flatStat n d (S.card * 2 ^ k) (Finset.univ.filter (fun x ↦ B x ∈ S)) := by
  classical
  let A : Finset (F2Vec n) := Finset.univ.filter (fun x ↦ B x ∈ S)
  let goodU := (grFinset n d).filter (fun U ↦ Module.finrank (ZMod 2) (U.map B) = d - k)
  have hsub :
      (affFinset n d).filter (fun Q ↦ Q.direction ∈ goodU) ⊆
        (affFinset n d).filter (fun Q ↦ (A.filter (· ∈ Q)).card = S.card * 2 ^ k) := by
    intro Q hQ
    rw [Finset.mem_filter] at hQ ⊢
    exact ⟨hQ.1, card_aff_inter_preimage_eq hkd B S hQ.1 (Finset.mem_filter.mp hQ.2).2⟩
  have hfib_card :
      ((affFinset n d).filter (fun Q ↦ Q.direction ∈ goodU)).card = goodU.card * 2 ^ (n - d) := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (affFinset n d).filter (fun Q ↦ Q.direction ∈ goodU)) (t := goodU)
      (f := fun Q : AffineSubspace (ZMod 2) (F2Vec n) ↦ Q.direction)
      (fun Q hQ ↦ (Finset.mem_filter.mp hQ).2)
    rw [hpart]
    have hsum :
        ∑ U ∈ goodU, (((affFinset n d).filter (fun Q ↦ Q.direction ∈ goodU)).filter
            (fun Q ↦ Q.direction = U)).card = ∑ _U ∈ goodU, 2 ^ (n - d) := by
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have heq : ((affFinset n d).filter (fun Q ↦ Q.direction ∈ goodU)).filter
          (fun Q ↦ Q.direction = U) = (affFinset n d).filter (fun Q ↦ Q.direction = U) := by
        ext Q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.symm ▸ hU⟩, h2⟩⟩
      rw [heq]; exact card_affFinset_fiber_direction (Finset.mem_filter.mp hU).1
    rw [hsum, Finset.sum_const, smul_eq_mul]
  rw [← prob_rank_restrict_eq hkd hdn B hB, flatStat_eq_div, card_affFinset, ← card_grFinset]
  have hle_real : (goodU.card : ℝ) * (2 : ℝ) ^ (n - d) ≤
      (((affFinset n d).filter (fun Q ↦ (A.filter (· ∈ Q)).card = S.card * 2 ^ k)).card : ℝ) := by
    exact_mod_cast hfib_card ▸ Finset.card_le_card hsub
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - d) := by positivity
  have hgr_pos : (0 : ℝ) < (grFinset n d).card := Nat.cast_pos.mpr (card_grFinset_pos hdn)
  calc (goodU.card : ℝ) / ((grFinset n d).card : ℝ)
      = ((goodU.card : ℝ) * (2 : ℝ) ^ (n - d)) /
          (((grFinset n d).card : ℝ) * (2 : ℝ) ^ (n - d)) :=
        (mul_div_mul_right _ _ hpow_pos.ne').symm
    _ ≤ (((affFinset n d).filter (fun Q ↦ (A.filter (· ∈ Q)).card = S.card * 2 ^ k)).card : ℝ) /
          (((2 ^ (n - d) * (grFinset n d).card : ℕ) : ℝ)) := by
        push_cast; rw [mul_comm ((grFinset n d).card : ℝ)]
        exact div_le_div_of_nonneg_right hle_real (mul_pos hpow_pos hgr_pos).le

/-- Lower bound `flatRankLimit d k ≤ flatLimit d s` whenever `k ≤ d`, `s = j * 2 ^ k`, and
`s ≤ 2 ^ d`. -/
theorem flatRankLimit_le_flatLimit {d k j s : ℕ} (hkd : k ≤ d)
    (hs_eq : s = j * 2 ^ k) (hs : s ≤ 2 ^ d) : flatRankLimit d k ≤ flatLimit d s := by
  have hj_le : j ≤ Fintype.card (F2Vec (d - k)) := by
    rw [card_f2Vec]
    have hpow : 2 ^ d = 2 ^ (d - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd]
    rw [hs_eq, hpow] at hs
    exact Nat.le_of_mul_le_mul_right hs (Nat.pow_pos (by decide))
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hj_le
  refine le_of_tendsto_of_tendsto (tendsto_flatKernelProb hkd) (tendsto_maxFlatStat d s) ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  obtain ⟨B, hB⟩ := surjective_projPrefix (by omega : d - k ≤ n)
  have hge := flatStat_preimage_ge hkd hn B hB S
  rw [hScard, ← hs_eq] at hge
  exact hge.trans (flatStat_le_maxFlatStat n d s _)

/-- When `s = j * 2 ^ k` with `j` odd and `s ≤ 2 ^ d`, `1 - 2 ^ (-k) ≤ flatLimit d s`. -/
theorem flatLimit_ge_one_sub_two_pow_neg {d k j s : ℕ} (hj : Odd j)
    (hs_eq : s = j * 2 ^ k) (hs : s ≤ 2 ^ d) :
    1 - (2 : ℝ) ^ (-(k : ℤ)) ≤ flatLimit d s := by
  have h2k_le : 2 ^ k ≤ 2 ^ d := by
    have hj_pos : 1 ≤ j := hj.pos
    have := Nat.le_mul_of_pos_left (2 ^ k) hj_pos
    omega
  have hkd : k ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2k_le
  exact (one_sub_two_pow_neg_le_flatRankLimit hkd).trans
    (flatRankLimit_le_flatLimit hkd hs_eq hs)

/-- When `s ≤ 2 ^ d` (in particular for odd `s ≤ 2 ^ d`), `flatRankLimit d 0 ≤ flatLimit d s`. -/
theorem flatLimit_odd_ge {d s : ℕ} (hs : s ≤ 2 ^ d) :
    flatRankLimit d 0 ≤ flatLimit d s :=
  flatRankLimit_le_flatLimit (Nat.zero_le d) (show s = s * 2 ^ 0 by simp) hs

/-- Asymptotic lower bound for odd `s`: eventually as `d → ∞`, `(0.2887 : ℝ) ≤ flatLimit d s`
for every odd `s ≤ 2 ^ d`. -/
theorem eventually_flatLimit_odd_ge :
    ∀ᶠ d : ℕ in atTop, ∀ s ≤ 2 ^ d, Odd s → (0.2887 : ℝ) ≤ flatLimit d s := by
  have hev : ∀ᶠ d : ℕ in atTop, (0.2887 : ℝ) < flatRankLimit d 0 :=
    tendsto_flatRankLimit_zero.eventually (lt_mem_nhds qBinomConst_two_inv_bounds.1)
  filter_upwards [hev] with d hd_lim s hs _
  exact hd_lim.le.trans (flatLimit_odd_ge hs)

end FlatLowerBound

section UnnormalizedFourier

/-- The unnormalized discrete Fourier transform on `F2Vec n`:
`\hat{f}(ξ) = ∑ x ∈ F2Vec n, f x * (-1) ^ ⟨ξ, x⟩`. -/
def f2Fourier {n : ℕ} (f : F2Vec n → ℝ) (ξ : F2Vec n) : ℝ :=
  ∑ x : F2Vec n, f x * BooleanFunction.zmod2Sign (dotProduct ξ x)

/-- Definitional expansion of `f2Fourier`. -/
lemma f2Fourier_def {n : ℕ} (f : F2Vec n → ℝ) :
    f2Fourier f = fun ξ ↦ ∑ x : F2Vec n, f x * BooleanFunction.zmod2Sign (dotProduct ξ x) := rfl

/-- Pointwise evaluation of `f2Fourier`. -/
lemma f2Fourier_apply {n : ℕ} (f : F2Vec n → ℝ) (ξ : F2Vec n) :
    f2Fourier f ξ = ∑ x : F2Vec n, f x * BooleanFunction.zmod2Sign (dotProduct ξ x) := rfl

/-- Relationship between `f2Fourier` and the normalized `BooleanFunction.zmodFourier`. -/
theorem f2Fourier_eq_two_pow_mul_zmodFourier {n : ℕ} (f : F2Vec n → ℝ) (ξ : F2Vec n) :
    f2Fourier f ξ = (2 : ℝ) ^ n * BooleanFunction.zmodFourier f ξ := by
  rw [f2Fourier_apply, BooleanFunction.zmodFourier_apply, Fintype.card_fin, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]
  exact Finset.sum_congr (by ext x; simp) fun x _ ↦ by rw [dotProduct_comm ξ x]

/-- Unnormalized Fourier transform of the zero function. -/
@[simp, grind =]
lemma f2Fourier_zero {n : ℕ} (ξ : F2Vec n) : f2Fourier (0 : F2Vec n → ℝ) ξ = 0 := by
  simp [f2Fourier_apply]

/-- Additivity of `f2Fourier`. -/
lemma f2Fourier_add {n : ℕ} (f g : F2Vec n → ℝ) (ξ : F2Vec n) :
    f2Fourier (f + g) ξ = f2Fourier f ξ + f2Fourier g ξ := by
  simp [f2Fourier_apply, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `f2Fourier`. -/
lemma f2Fourier_sub {n : ℕ} (f g : F2Vec n → ℝ) (ξ : F2Vec n) :
    f2Fourier (f - g) ξ = f2Fourier f ξ - f2Fourier g ξ := by
  simp [f2Fourier_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar multiplication law for `f2Fourier`. -/
lemma f2Fourier_smul {n : ℕ} (c : ℝ) (f : F2Vec n → ℝ) (ξ : F2Vec n) :
    f2Fourier (c • f) ξ = c * f2Fourier f ξ := by
  simp [f2Fourier_apply, mul_assoc, Finset.mul_sum]

/-- Evaluation of `f2Fourier f` at `0` equals the total sum `∑ x, f x`. -/
lemma f2Fourier_eval_zero {n : ℕ} (f : F2Vec n → ℝ) :
    f2Fourier f 0 = ∑ x : F2Vec n, f x := by
  simp [f2Fourier_apply]

/-- Fourier inversion formula for `f2Fourier`:
`f x = 2 ^ (-n) * ∑ ξ, f2Fourier f ξ * (-1) ^ ⟨ξ, x⟩`. -/
theorem f2Fourier_inversion {n : ℕ} (f : F2Vec n → ℝ) (x : F2Vec n) :
    f x = ((2 : ℝ) ^ n)⁻¹ *
      ∑ ξ : F2Vec n, f2Fourier f ξ * BooleanFunction.zmod2Sign (dotProduct ξ x) := by
  simp_rw [f2Fourier_eq_two_pow_mul_zmodFourier, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [← BooleanFunction.zmodFourier_inversion f x]
  exact Finset.sum_congr (by ext ξ; simp) fun ξ _ ↦ by rw [dotProduct_comm ξ x]

/-- Plancherel identity for `f2Fourier`:
`∑ ξ, f2Fourier f ξ * f2Fourier g ξ = 2 ^ n * ∑ x, f x * g x`. -/
theorem f2Fourier_plancherel {n : ℕ} (f g : F2Vec n → ℝ) :
    ∑ ξ : F2Vec n, f2Fourier f ξ * f2Fourier g ξ = (2 : ℝ) ^ n * ∑ x : F2Vec n, f x * g x := by
  have hpl := BooleanFunction.sum_zmodFourier_mul f g
  rw [Fintype.card_fin] at hpl
  have hsumL : (∑ ξ : F2Vec n, f2Fourier f ξ * f2Fourier g ξ) =
      (2 : ℝ) ^ n * (2 : ℝ) ^ n *
        ∑ ξ : F2Vec n, BooleanFunction.zmodFourier f ξ * BooleanFunction.zmodFourier g ξ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [f2Fourier_eq_two_pow_mul_zmodFourier, f2Fourier_eq_two_pow_mul_zmodFourier]
    ring
  have hL :
      (∑ ξ : F2Vec n, BooleanFunction.zmodFourier f ξ * BooleanFunction.zmodFourier g ξ) =
        @Finset.sum (F2Vec n) ℝ _ (@Finset.univ (F2Vec n) BooleanFunction.instFintypeZModCube)
          (fun ξ ↦ BooleanFunction.zmodFourier f ξ * BooleanFunction.zmodFourier g ξ) :=
    Finset.sum_congr (by ext ξ; simp) fun _ _ ↦ rfl
  have hR :
      @Finset.sum (F2Vec n) ℝ _ (@Finset.univ (F2Vec n) BooleanFunction.instFintypeZModCube)
          (fun x ↦ f x * g x) = ∑ x : F2Vec n, f x * g x :=
    Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  rw [hsumL, hL, hpl, hR]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]

/-- Parseval identity for `f2Fourier`:
`∑ ξ, f2Fourier f ξ ^ 2 = 2 ^ n * ∑ x, f x ^ 2`. -/
theorem f2Fourier_parseval {n : ℕ} (f : F2Vec n → ℝ) :
    ∑ ξ : F2Vec n, f2Fourier f ξ ^ 2 = (2 : ℝ) ^ n * ∑ x : F2Vec n, f x ^ 2 := by
  simp_rw [sq]
  exact f2Fourier_plancherel f f

/-- Discrete convolution on `F2Vec n`: `(f * g)(x) = ∑ y, f y * g (x - y)`. -/
def f2Conv {n : ℕ} (f g : F2Vec n → ℝ) (x : F2Vec n) : ℝ :=
  ∑ y : F2Vec n, f y * g (x - y)

/-- Definitional expansion of `f2Conv`. -/
lemma f2Conv_def {n : ℕ} (f g : F2Vec n → ℝ) :
    f2Conv f g = fun x ↦ ∑ y : F2Vec n, f y * g (x - y) := rfl

/-- Pointwise evaluation of `f2Conv`. -/
lemma f2Conv_apply {n : ℕ} (f g : F2Vec n → ℝ) (x : F2Vec n) :
    f2Conv f g x = ∑ y : F2Vec n, f y * g (x - y) := rfl

/-- Convolution theorem for `f2Fourier`: `f2Fourier (f2Conv f g) ξ = f2Fourier f ξ * f2Fourier g ξ`.
-/
theorem f2Fourier_f2Conv {n : ℕ} (f g : F2Vec n → ℝ) (ξ : F2Vec n) :
    f2Fourier (f2Conv f g) ξ = f2Fourier f ξ * f2Fourier g ξ := by
  rw [f2Fourier_apply, f2Fourier_apply, f2Fourier_apply, Finset.sum_mul]
  simp_rw [f2Conv_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft y)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, dotProduct_add, BooleanFunction.zmod2Sign_add]
  ring

/-- Character orthogonality on a linear subspace `L : Submodule (ZMod 2) (F2Vec n)`:
`∑ ξ ∈ L, (-1) ^ ⟨ξ, y⟩` equals `2 ^ dim L` if `y ∈ L^⊥` and `0` otherwise. -/
theorem sum_zmod2Sign_dotProduct_submodule {n : ℕ} (L : Submodule (ZMod 2) (F2Vec n))
    (y : F2Vec n) [DecidablePred (· ∈ L)] [Decidable (y ∈ Submodule.euclideanDual L)] :
    ∑ ξ ∈ Finset.univ.filter (· ∈ L), BooleanFunction.zmod2Sign (dotProduct ξ y) =
      if y ∈ Submodule.euclideanDual L then (2 : ℝ) ^ Module.finrank (ZMod 2) L else 0 := by
  classical
  have hsub :
      (∑ ξ ∈ Finset.univ.filter (· ∈ L), BooleanFunction.zmod2Sign (dotProduct ξ y)) =
        ∑ ξ : L, BooleanFunction.zmod2Sign (dotProduct ξ.1 y) := by
    rw [Finset.filter_congr_decidable]
    exact Finset.sum_bij (fun ξ hξ ↦ ⟨ξ, (Finset.mem_filter.mp hξ).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ξ _ ↦ ⟨ξ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ξ.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub]
  split_ifs with hy
  · have hzero : ∀ ξ : L, dotProduct ξ.1 y = 0 := fun ξ ↦
      Submodule.mem_euclideanDual.mp hy ξ.1 ξ.2
    simp_rw [hzero, BooleanFunction.zmod2Sign_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    push_cast; rfl
  · let φ : Module.Dual (ZMod 2) L :=
      { toFun := fun ξ ↦ dotProduct ξ.1 y, map_add' := fun ξ₁ ξ₂ ↦ add_dotProduct ξ₁.1 ξ₂.1 y,
        map_smul' := fun c ξ ↦ by simp [smul_dotProduct] }
    have hφ : φ ≠ 0 := fun h0 ↦ hy (Submodule.mem_euclideanDual.mpr fun x hx ↦
      LinearMap.congr_fun h0 ⟨x, hx⟩)
    exact BooleanFunction.sum_zmod2Sign_eq_zero_of_ne hφ

/-- Unnormalized Fourier transform of the indicator of a linear subspace
`U : Submodule (ZMod 2) (F2Vec n)`: `f2Fourier (1_U) ξ = 2 ^ dim U` if `ξ ∈ U^⊥` and `0`
otherwise. -/
theorem f2Fourier_indicator_submodule {n : ℕ} (U : Submodule (ZMod 2) (F2Vec n))
    (ξ : F2Vec n) [DecidablePred (· ∈ U)] [Decidable (ξ ∈ Submodule.euclideanDual U)] :
    f2Fourier (fun x ↦ if x ∈ U then (1 : ℝ) else 0) ξ =
      if ξ ∈ Submodule.euclideanDual U then (2 : ℝ) ^ Module.finrank (ZMod 2) U else 0 := by
  classical
  rw [f2Fourier_apply]
  have hsum :
      ∑ x : F2Vec n, (if x ∈ U then (1 : ℝ) else 0) *
          BooleanFunction.zmod2Sign (dotProduct ξ x) =
        ∑ x ∈ Finset.univ.filter (· ∈ U), BooleanFunction.zmod2Sign (dotProduct x ξ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [dotProduct_comm]
  rw [hsum]
  simpa using sum_zmod2Sign_dotProduct_submodule U ξ

end UnnormalizedFourier

section ProjectiveBoseBurtonBridge

/-- The set of projective points in `ℙ (ZMod 2) (F2Vec m)` corresponding to nonzero vectors of
`B : Finset (F2Vec m)`. -/
def projPointsOfSet {m : ℕ} (B : Finset (F2Vec m)) : Set (ℙ (ZMod 2) (F2Vec m)) :=
  {p | ∃ v ∈ B, ∃ hv : v ≠ 0, Projectivization.mk (ZMod 2) v hv = p}

/-- Definitional expansion of `projPointsOfSet`. -/
lemma projPointsOfSet_def {m : ℕ} (B : Finset (F2Vec m)) :
    projPointsOfSet B = {p | ∃ v ∈ B, ∃ hv : v ≠ 0, Projectivization.mk (ZMod 2) v hv = p} := rfl

/-- Membership characterization for `projPointsOfSet`. -/
@[simp, grind =]
lemma mem_projPointsOfSet {m : ℕ} {B : Finset (F2Vec m)} {p : ℙ (ZMod 2) (F2Vec m)} :
    p ∈ projPointsOfSet B ↔ ∃ v ∈ B, ∃ hv : v ≠ 0, Projectivization.mk (ZMod 2) v hv = p :=
  Iff.rfl

private lemma proj_mk_zmod2_eq_iff {m : ℕ} {v w : F2Vec m} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk (ZMod 2) v hv = Projectivization.mk (ZMod 2) w hw ↔ v = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 2) v w hv hw).mp h
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp only [zero_smul] at hc; exact (hv hc.symm).elim
  · simpa using hc.symm

/-- Over `ZMod 2`, `projPointsOfSet B` is in bijection with `B.erase 0`, so its `Set.ncard`
equals `(B.erase 0).card`. -/
theorem ncard_projPointsOfSet {m : ℕ} (B : Finset (F2Vec m)) :
    (projPointsOfSet B).ncard = (B.erase 0).card := by
  let f : {v : F2Vec m // v ∈ B.erase 0} → ℙ (ZMod 2) (F2Vec m) :=
    fun v ↦ Projectivization.mk (ZMod 2) v.1 (Finset.mem_erase.mp v.2).1
  have hf_inj : Function.Injective f := fun _ _ h ↦ Subtype.ext ((proj_mk_zmod2_eq_iff _ _).mp h)
  have hrange : Set.range f = projPointsOfSet B := by
    ext p
    simp only [Set.mem_range, Subtype.exists, Finset.mem_erase, f]
    exact ⟨fun ⟨v, ⟨hv0, hvB⟩, hp⟩ ↦ ⟨v, hvB, hv0, hp⟩,
      fun ⟨v, hvB, hv0, hp⟩ ↦ ⟨v, ⟨hv0, hvB⟩, hp⟩⟩
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Bose–Burton theorem over `F2Vec m`**: if `1 ≤ t ≤ m` and `B : Finset (F2Vec m)` meets every
`t`-dimensional linear subspace `L` at some nonzero vector `v ∈ L`, then
`2 ^ (m - t + 1) - 1 ≤ (B.erase 0).card`. -/
theorem bose_burton_f2_card {m t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) (B : Finset (F2Vec m))
    (hblock : ∀ L : Submodule (ZMod 2) (F2Vec m), Module.finrank (ZMod 2) L = t →
      ∃ v ∈ L, v ≠ 0 ∧ v ∈ B) :
    2 ^ (m - t + 1) - 1 ≤ (B.erase 0).card := by
  have hblk : Projectivization.IsBlockingSet t (projPointsOfSet B) := by
    rw [Projectivization.isBlockingSet_iff]
    intro S hS
    obtain ⟨v, hvS, hv0, hvB⟩ := hblock S.submodule hS
    exact ⟨Projectivization.mk (ZMod 2) v hv0,
      (Projectivization.Subspace.mem_submodule_iff S hv0).mp hvS, ⟨v, hvB, hv0, rfl⟩⟩
  have hbb := Projectivization.bose_burton_card_le (K := ZMod 2) (V := F2Vec m)
    ht1 (by rw [finrank_f2Vec]; exact htm) hblk
  rw [finrank_f2Vec, Nat.card_zmod, ncard_projPointsOfSet] at hbb
  have hq := Projectivization.mul_sub_one_qSum 2 (m - t + 1) (by decide)
  rw [show 2 - 1 = 1 by decide, one_mul] at hq
  exact hq.symm.le.trans hbb

/-- **Equality case of Bose–Burton in $\mathrm{PG}(n, 2)$**: when `k ≤ n`, every projective
`(n - k)`-subspace `T : Projectivization.Subspace (ZMod 2) (F2Vec (n + 1))` (with underlying
vector-space dimension `n - k + 1`) is a blocking set with respect to projective `k`-subspaces and
has cardinality `2 ^ (n - k + 1) - 1`. -/
theorem bose_burton_subspace_eq {n k : ℕ} (hkn : k ≤ n)
    (T : Projectivization.Subspace (ZMod 2) (F2Vec (n + 1)))
    (hdim : Module.finrank (ZMod 2) T.submodule = n - k + 1) :
    Projectivization.IsBlockingSet (k + 1) (T : Set (ℙ (ZMod 2) (F2Vec (n + 1)))) ∧
      (T : Set (ℙ (ZMod 2) (F2Vec (n + 1)))).ncard = 2 ^ (n - k + 1) - 1 := by
  refine ⟨Projectivization.isBlockingSet_subspace_of_le ?_, ?_⟩
  · rw [finrank_f2Vec, hdim]; omega
  · rw [Projectivization.ncard_subspace_eq_qSum, Nat.card_zmod, hdim]
    have hq := Projectivization.mul_sub_one_qSum 2 (n - k + 1) (by decide)
    simpa using hq

/-- **Equality case of Bose–Burton over `F2Vec m`**: if `t ≤ m` and
`W : Submodule (ZMod 2) (F2Vec m)` has dimension `m - t + 1`, then `W` meets every `t`-dimensional
linear subspace at a nonzero vector and has `2 ^ (m - t + 1) - 1` nonzero vectors. -/
theorem bose_burton_f2_subspace_eq {m t : ℕ} (htm : t ≤ m)
    (W : Submodule (ZMod 2) (F2Vec m)) (hW : Module.finrank (ZMod 2) W = m - t + 1)
    [DecidablePred (· ∈ W)] :
    (∀ L : Submodule (ZMod 2) (F2Vec m), Module.finrank (ZMod 2) L = t →
      ∃ v ∈ L, v ≠ 0 ∧ v ∈ W) ∧
      ((Finset.univ.filter (· ∈ W)).erase 0).card = 2 ^ (m - t + 1) - 1 := by
  refine ⟨fun L hL ↦ ?_, ?_⟩
  · have hsup : Module.finrank (ZMod 2) ↥(L ⊔ W) ≤ m :=
      (Submodule.finrank_le (L ⊔ W)).trans_eq (finrank_f2Vec m)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L W
    have hinf_pos : 0 < Module.finrank (ZMod 2) ↥(L ⊓ W) := by omega
    have hne : (L ⊓ W : Submodule (ZMod 2) (F2Vec m)) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hinf_pos; omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv.1, hv0, hv.2⟩
  · have h0 : (0 : F2Vec m) ∈ Finset.univ.filter (· ∈ W) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, W.zero_mem⟩
    have hcardW : (Finset.univ.filter (· ∈ W)).card = 2 ^ (m - t + 1) := by
      rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hW]
    rw [Finset.card_erase_of_mem h0, hcardW]

end ProjectiveBoseBurtonBridge

end Papers.arxiv_2604_13402
