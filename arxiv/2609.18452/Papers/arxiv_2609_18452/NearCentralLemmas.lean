module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18452.NearCentralDefs
public import Papers.arxiv_2609_18452.NearCentralResonator

import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset

/-!
# Near-Central Resonator Asymptotics: Lemmas 5.2, 5.3, and 5.4 (Section 5.1)

Proves Lemmas 5.2 (`\label{AN>}`), 5.3 (`\label{not R o(N)}`), and 5.4 (`\label{o(N)}`) from
Section 5.1 of Hossain (`arXiv:2609.18452v2`), uniformly for $\kappa' \in [\kappa/2, 2\kappa]$
and specialized at $\kappa' = \kappa$, together with the combined restricted-divisor lower bound
needed in Section 5.2 (`NearCentralValues.lean`).
-/

public section

open Polynomial

namespace Papers.arxiv_2609_18452

/-! ### 1. Elementary Analytic, Structural, and Euler-Product Helpers -/

section Helpers

private lemma fieldLogPos (F : Type*) [Field F] [Finite F] :
    (1 : ℝ) < (Nat.card F : ℝ) ∧ 0 < (Nat.card F : ℝ) ∧ 0 < Real.log (Nat.card F) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  exact ⟨hq, by linarith, Real.log_pos hq⟩

private lemma polyNorm_pos_of_mem_nearPrimes {F : Type*} [Field F] [Finite F] {N : ℕ} {γ' : ℝ}
    {P : F[X]} (hP : P ∈ nearPrimes F N γ') : (0 : ℝ) < (Polynomial.polyNorm P : ℝ) := by
  exact_mod_cast Polynomial.polyNorm_pos_iff.mpr (mem_nearPrimes_monic_irreducible hP).1.ne_zero

private lemma polyNorm_pos_of_mem_block {F : Type*} [Field F] [Finite F] {N k : ℕ} {P : F[X]}
    (hP : P ∈ nearBlockPrimes F N k) : (0 : ℝ) < (Polynomial.polyNorm P : ℝ) := by
  exact_mod_cast Polynomial.polyNorm_pos_iff.mpr
    (Polynomial.mem_monicIrreduciblesFinset.mp (nearBlockPrimes_def F N k ▸ hP)).1.ne_zero

private lemma deg_sub_logb_pos {F : Type*} [Field F] [Finite F] {N k : ℕ}
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ))) {P : F[X]}
    (hP : P ∈ nearBlockPrimes F N k) : 0 < (P.natDegree : ℝ) -
      Real.logb (Nat.card F) (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) :=
  lt_of_le_of_lt (Nat.cast_nonneg k) (deg_sub_logb_bounds hL₁ hL₂ hP).1

private lemma monic_prod_of_subset_nearPrimes {F : Type*} [Field F] [Finite F] {N : ℕ} {γ' : ℝ}
    {T : Finset F[X]} (hT : T ⊆ nearPrimes F N γ') : (∏ P ∈ T, P).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ hP ↦ (mem_nearPrimes_monic_irreducible (hT hP)).1

private lemma polyNorm_prod_pos {F : Type*} [Field F] [Finite F] {N : ℕ} {γ' : ℝ}
    {T : Finset F[X]} (hT : T ⊆ nearPrimes F N γ') :
    (0 : ℝ) < (Polynomial.polyNorm (∏ P ∈ T, P) : ℝ) := by
  exact_mod_cast Polynomial.polyNorm_pos_iff.mpr (monic_prod_of_subset_nearPrimes hT).ne_zero

private lemma nearTheta_nonneg {F : Type*} [Field F] [Finite F] (N k : ℕ) {κ' a' : ℝ}
    (ha' : 0 ≤ a') (hL₃ : 0 ≤ Real.log (Real.log (Real.log (N : ℝ)))) :
    0 ≤ nearTheta F N κ' a' k := by
  obtain ⟨_, _, _⟩ := fieldLogPos F; rw [nearTheta_def]; positivity

private lemma sum_nearSupport_psi_sq_pos {F : Type*} [Field F] [Finite F] (N : ℕ) (κ' γ' : ℝ) :
    0 < ∑ H ∈ nearSupport F N γ', nearPsi F N κ' γ' H ^ 2 := by
  rw [sum_nearSupport_psi_sq_eq_prod]; exact Finset.prod_pos fun _ _ ↦ by positivity

private lemma sub_sq_div_two_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have h1 : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.mp ht]
    refine (((hasDerivAt_id t).const_add 1).log h1.ne').sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)) |>.congr_deriv ?_
    norm_num; field_simp [h1.ne']; ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    fun t ht ↦ div_nonneg (sq_nonneg t) (by linarith [Set.mem_Ici.mp (interior_subset ht)])
  have h0x := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp only [f] at h0x; norm_num at h0x; linarith

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-u)])
  have h2 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
  linarith

private lemma exp_neg_le_inv_of_log_le {a M : ℝ} (hM : 0 < M) (ha : Real.log (max M 1) ≤ a) :
    Real.exp (-a) ≤ M⁻¹ := by
  rw [Real.exp_neg]
  exact ((inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ha)).trans_eq
    (congrArg Inv.inv (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right M 1))))).trans
    (inv_anti₀ hM (le_max_left _ _))

private lemma mem_nearSupport_iff {F : Type*} [Field F] [Finite F] {N : ℕ} {γ' : ℝ} {f : F[X]} :
    f ∈ nearSupport F N γ' ↔ ∃ S ⊆ nearPrimes F N γ', f = ∏ P ∈ S, P :=
  ⟨fun hf ↦ let ⟨S, hS, hEq⟩ := (nearSupport_bijective N γ').surjOn (Finset.mem_coe.mpr hf)
      ⟨S, Finset.mem_powerset.mp (Finset.mem_coe.mp hS), hEq.symm⟩,
   fun ⟨_, hS, hEq⟩ ↦ hEq ▸ Finset.mem_coe.mp
      ((nearSupport_bijective N γ').mapsTo (Finset.mem_coe.mpr (Finset.mem_powerset.mpr hS)))⟩

private lemma nearResonatorSet_subset_nearSupport {F : Type*} [Field F] [Finite F]
    (N : ℕ) (κ' a' γ' : ℝ) : nearResonatorSet F N κ' a' γ' ⊆ nearSupport F N γ' :=
  fun _ hf ↦ (mem_nearResonatorSet_iff.mp hf).1

private lemma nearPrimes_eq_biUnion {F : Type*} [Field F] [Finite F] [DecidableEq F[X]]
    (N : ℕ) (γ' : ℝ) :
    nearPrimes F N γ' = (Finset.Icc 1 (nearKMax N γ')).biUnion (nearBlockPrimes F N) := by
  ext P; simp only [mem_nearPrimes_iff, Finset.mem_biUnion]

private lemma filter_nearBlockPrimes_dvd_prod {F : Type*} [Field F] [Finite F]
    {N k : ℕ} {γ' : ℝ} (hk : k ∈ Finset.Icc 1 (nearKMax N γ')) {S : Finset F[X]}
    (hS : S ⊆ nearPrimes F N γ') [DecidablePred (· ∣ ∏ P ∈ S, P)]
    [DecidablePred (· ∈ nearBlockPrimes F N k)] :
    (nearBlockPrimes F N k).filter (· ∣ ∏ P ∈ S, P) = S.filter (· ∈ nearBlockPrimes F N k) := by
  ext P; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hPk, hd⟩ ↦ ⟨(dvd_prod_nearPrimes_iff hS
    (mem_nearPrimes_iff.mpr ⟨k, hk, hPk⟩)).mp hd, hPk⟩,
    fun ⟨hPS, hPk⟩ ↦ ⟨hPk, Finset.dvd_prod_of_mem _ hPS⟩⟩

private lemma polyNorm_prod {F : Type*} [Field F] (S : Finset F[X]) :
    Polynomial.polyNorm (∏ P ∈ S, P) = ∏ P ∈ S, Polynomial.polyNorm P := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.prod_insert h, Finset.prod_insert h, Polynomial.polyNorm_mul, ih]

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hft := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t)) (Finset.prod_nonneg hft), ih hft]

private lemma polyNorm_prod_rpow {F : Type*} [Field F] (T : Finset F[X]) (s : ℝ) :
    (Polynomial.polyNorm (∏ P ∈ T, P) : ℝ) ^ s = ∏ P ∈ T, (Polynomial.polyNorm P : ℝ) ^ s := by
  rw [polyNorm_prod, Nat.cast_prod, prod_rpow_eq T _ _ fun _ _ ↦ Nat.cast_nonneg _]

private lemma sum_monicDivisors_prod {F : Type*} [Field F] [Finite F] {N : ℕ} {γ' : ℝ}
    {S : Finset F[X]} (hS : S ⊆ nearPrimes F N γ') (φ : F[X] → ℝ) :
    ∑ g ∈ Polynomial.monicDivisors (∏ P ∈ S, P), φ g = ∑ T ∈ S.powerset, φ (∏ P ∈ T, P) := by
  classical
  have hdiv : Polynomial.monicDivisors (∏ P ∈ S, P) = S.powerset.image (fun T ↦ ∏ P ∈ T, P) := by
    ext g; simp [mem_monicDivisors_prod_nearPrimes_iff hS, eq_comm]
  rw [hdiv, Finset.sum_image ((nearSupport_prod_injOn N γ').mono
    (Finset.coe_subset.mpr (Finset.powerset_mono.mpr hS)))]

private lemma nearSupport_term_eq_prod {F : Type*} [Field F] [Finite F]
    {N : ℕ} {κ' γ' : ℝ} {S : Finset F[X]} (hS : S ⊆ nearPrimes F N γ') :
    (nearPsi F N κ' γ' (∏ P ∈ S, P) /
        (Polynomial.polyNorm (∏ P ∈ S, P) : ℝ) ^ nearSigma N κ') *
      ∑ g ∈ Polynomial.monicDivisors (∏ P ∈ S, P),
        nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ' =
      ∏ P ∈ S, (nearPsiPrime F N κ' P ^ 2 +
        nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ')) := by
  rw [sum_monicDivisors_prod hS, nearPsi_prod_subset hS, polyNorm_prod_rpow]
  have hinner : ∑ T ∈ S.powerset, nearPsi F N κ' γ' (∏ P ∈ T, P) *
        (Polynomial.polyNorm (∏ P ∈ T, P) : ℝ) ^ nearSigma N κ' =
      ∏ P ∈ S, (1 + nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ nearSigma N κ') := by
    rw [Finset.prod_one_add]; exact Finset.sum_congr rfl fun T hT ↦ by
      rw [nearPsi_prod_subset ((Finset.mem_powerset.mp hT).trans hS), polyNorm_prod_rpow,
        Finset.prod_mul_distrib]
  rw [hinner, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  have hp := polyNorm_pos_of_mem_nearPrimes (hS hP)
  rw [Real.rpow_neg hp.le]; field_simp [(Real.rpow_pos_of_pos hp _).ne']; ring

private lemma nearAN_mul_sum_psi_sq_eq_prod {F : Type*} [Field F] [Finite F] (N : ℕ)
    (κ' γ' : ℝ) : nearAN F N κ' γ' * (∑ H ∈ nearSupport F N γ', nearPsi F N κ' γ' H ^ 2) =
      ∏ P ∈ nearPrimes F N γ', (1 + nearPsiPrime F N κ' P ^ 2 +
        nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ')) := by
  rw [nearAN_eq_prod, sum_nearSupport_psi_sq_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ div_mul_cancel₀ _ (by positivity)

private lemma rpow_log_one_sub_two_sigma {N : ℕ} (hL₁ : 1 < Real.log (N : ℝ))
    (hL₂ : 0 < Real.log (Real.log (N : ℝ))) (κ' : ℝ) :
    (Real.log (N : ℝ)) ^ (1 - 2 * nearSigma N κ') = Real.exp (-2 * κ') := by
  rw [Real.rpow_def_of_pos (by linarith), nearSigma_def,
    show Real.log (Real.log (N : ℝ)) * (1 - 2 * (1 / 2 + κ' / Real.log (Real.log (N : ℝ)))) =
      -2 * κ' by field_simp [hL₂.ne']; ring]

private lemma nearSigma_bounds {N : ℕ} {κ' c : ℝ} (hκ' : 0 < κ')
    (hL₂ : 0 < Real.log (Real.log (N : ℝ))) (hbd : κ' ≤ c * Real.log (Real.log (N : ℝ))) :
    1 / 2 < nearSigma N κ' ∧ nearSigma N κ' ≤ 1 / 2 + c := by
  rw [nearSigma_def]; exact ⟨by linarith [div_pos hκ' hL₂], by linarith [(div_le_iff₀ hL₂).mpr hbd]⟩

private lemma nearPsiPrime_pos_of_mem_block {F : Type*} [Field F] [Finite F]
    {N k : ℕ} {κ' : ℝ} (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    {P : F[X]} (hP : P ∈ nearBlockPrimes F N k) : 0 < nearPsiPrime F N κ' P := by
  obtain ⟨_, _, _⟩ := fieldLogPos F
  have hL₃ := Real.log_pos hL₂; have hn := polyNorm_pos_of_mem_block hP
  have hd := deg_sub_logb_pos hL₁ hL₂ hP; rw [nearPsiPrime_def]; positivity

private lemma sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (F : ι → Finset α)
    (g : α → ℝ) (hg : ∀ x ∈ s.biUnion F, 0 ≤ g x) :
    ∑ x ∈ s.biUnion F, g x ≤ ∑ i ∈ s, ∑ x ∈ F i, g x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hat]
    have hi := Finset.sum_union_inter (s₁ := F a) (s₂ := t.biUnion F) (f := g)
    have hnn : 0 ≤ ∑ x ∈ F a ∩ t.biUnion F, g x := Finset.sum_nonneg fun x hx ↦ hg x
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self _ _, (Finset.mem_inter.mp hx).1⟩)
    linarith [ih fun x hx ↦ let ⟨j, hj, hjx⟩ := Finset.mem_biUnion.mp hx
      hg x (Finset.mem_biUnion.mpr ⟨j, Finset.mem_insert_of_mem hj, hjx⟩)]

private lemma exists_near_large_N {lq γ' c : ℝ} (hlq : 0 < lq) (hγ0 : 0 < γ') (hγ1 : γ' < 1)
    (hc : 0 < c) (M₁ M₃ : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 : ℝ) < (N : ℝ) ∧ 1 < Real.log (N : ℝ) ∧ 1 < Real.log (Real.log (N : ℝ)) ∧
      2 ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      M₁ ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧ M₃ ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      Real.exp (Real.log (Real.log (N : ℝ))) = Real.log (N : ℝ) ∧
      Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ∧
      (nearKMax N γ' : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)) ≤ c / 2 ∧
      ((nearKMax N γ' : ℝ) + 1) * lq / Real.log (Real.log (N : ℝ)) ≤ c / 2 := by
  let M₂ := max (2 * Real.log (max (4 / c) 1)) (Real.log (max (4 * lq / c) 1) / (1 - γ'))
  obtain ⟨N₀, hN₀⟩ := exists_large_N (max (max M₁ M₂) M₃)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hN_gt1, hL₁, hL₂, hL₃, hexpL₃, hexpL₂, _⟩ := hN₀ N hN
  rw [max_le_iff, max_le_iff, max_le_iff] at hL₃
  obtain ⟨⟨⟨hM₁, hM₂⟩, hM₃⟩, hge2⟩ := hL₃
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hK_le : (nearKMax N γ' : ℝ) ≤ L₂ ^ γ' := by
    rw [nearKMax_def]; exact Nat.floor_le (Real.rpow_nonneg hL₂_pos.le _)
  have hrat1 : L₃ / L₂ ≤ c / 2 := by
    have hexp : Real.exp (-L₃ / 2) ≤ c / 4 := by
      rw [neg_div]; exact (exp_neg_le_inv_of_log_le (M := 4 / c) (by positivity)
        (by linarith [(le_max_left _ _).trans hM₂])).trans_eq (inv_div 4 c)
    have hsq_inv : (Real.sqrt L₂)⁻¹ = Real.exp (-L₃ / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL₂_pos, ← Real.exp_neg, ← hexpL₃, Real.log_exp]
      ring_nf
    have hlog2 : L₃ ≤ 2 * Real.sqrt L₂ := by
      simpa [← hexpL₃, Real.log_exp] using log_le_two_sqrt hL₂_pos
    have hsq := Real.mul_self_sqrt hL₂_pos.le
    have h1 : 2 * Real.sqrt L₂ / L₂ = 2 * Real.exp (-L₃ / 2) := by
      rw [← hsq_inv]; field_simp [(Real.sqrt_pos.mpr hL₂_pos).ne', hL₂_pos.ne']; linarith
    exact ((div_le_div_of_nonneg_right hlog2 hL₂_pos.le).trans_eq h1).trans (by linarith)
  have hrat2 : ((nearKMax N γ' : ℝ) + 1) * lq / L₂ ≤ c / 2 := by
    have hle := (div_le_iff₀' (show 0 < 1 - γ' by linarith)).mp ((le_max_right _ _).trans hM₂)
    have hpow : L₂ ^ (γ' - 1) ≤ c / (4 * lq) := by
      rw [Real.rpow_def_of_pos hL₂_pos, ← hexpL₃, Real.log_exp,
        show L₃ * (γ' - 1) = -((1 - γ') * L₃) by ring]
      exact (exp_neg_le_inv_of_log_le (M := 4 * lq / c) (by positivity) hle).trans_eq (inv_div _ c)
    have hK1_le : (nearKMax N γ' : ℝ) + 1 ≤ 2 * L₂ ^ γ' := by
      linarith [Real.one_le_rpow hL₂.le hγ0.le]
    have h1 : ((nearKMax N γ' : ℝ) + 1) * lq / L₂ ≤ 2 * lq * L₂ ^ (γ' - 1) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK1_le hlq.le) hL₂_pos.le).trans_eq
        (by rw [Real.rpow_sub hL₂_pos, Real.rpow_one]; ring)
    exact h1.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq
      (by field_simp [hlq.ne']; ring))
  exact ⟨hN_gt1, hL₁, hL₂, hge2, hM₁, hM₃, hexpL₂, by linarith [Real.add_one_le_exp L₃, hexpL₃],
    by linarith [Real.add_one_le_exp L₂, hexpL₂],
    hK_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL₂.le hγ1.le), hrat1, hrat2⟩

end Helpers

/-! ### 2. Lemma 5.2: Lower Bound for $\mathcal{A}_{\mathcal{N}}$ -/

section Lemma52

private lemma nearPsiPrime_le_of_large {F : Type*} [Field F] [Finite F]
    {N k : ℕ} {κ' δ₁ : ℝ} (hκ' : 0 ≤ κ') (hL₁ : 1 < Real.log (N : ℝ))
    (hL₂ : 1 < Real.log (Real.log (N : ℝ))) (hL₃_ge2 : 2 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hσ_hi : nearSigma N κ' ≤ 3 / 4) (hk1 : 1 ≤ k) (hδ₁ : 0 < δ₁)
    (hM : (3 / (2 * Real.log (Nat.card F) * δ₁)) ^ 4 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    {P : F[X]} (hP : P ∈ nearBlockPrimes F N k) : nearPsiPrime F N κ' P ≤ 2 / 3 * δ₁ := by
  obtain ⟨hq, _, hlq⟩ := fieldLogPos F
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂; set σ := nearSigma N κ'
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁; have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hσ_pos : 0 < σ := by dsimp only [σ]; rw [nearSigma_def]; positivity
  have hnorm_rpow : L₁ ^ σ * L₂ ^ σ ≤ (Polynomial.polyNorm P : ℝ) ^ σ := by
    rw [← Real.mul_rpow hL₁_pos.le hL₂_pos.le]
    exact Real.rpow_le_rpow (by positivity) ((le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ hq.le)).trans (polyNorm_nearBlockPrimes_bounds hL₁ hL₂ hP).1.le) hσ_pos.le
  have hdiff_ge : 1 ≤ (P.natDegree : ℝ) - Real.logb (Nat.card F) (L₁ * L₂) := by
    linarith [(deg_sub_logb_bounds hL₁ hL₂ hP).1, show (1 : ℝ) ≤ k by exact_mod_cast hk1]
  have hL₃_4 : 3 / (2 * Real.log (Nat.card F) * δ₁) ≤ L₃ ^ (1 - σ) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L₃)
      (by linarith : (1 / 4 : ℝ) ≤ 1 - σ))
    calc 3 / (2 * Real.log (Nat.card F) * δ₁)
        = ((3 / (2 * Real.log (Nat.card F) * δ₁)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ L₃ ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hM (by norm_num)
  have hL₁_rpow : L₁ ^ (1 - σ) / L₁ ^ σ ≤ 1 := by
    rw [← Real.rpow_sub hL₁_pos, show 1 - σ - σ = 1 - 2 * nearSigma N κ' by ring,
      rpow_log_one_sub_two_sigma hL₁ hL₂_pos κ']
    exact Real.exp_le_one_iff.mpr (by linarith)
  rw [nearPsiPrime_def]
  calc (L₁ ^ (1 - σ) * L₂ ^ σ) / (Real.log (Nat.card F) * L₃ ^ (1 - σ) *
          (Polynomial.polyNorm P : ℝ) ^ σ *
          ((P.natDegree : ℝ) - Real.logb (Nat.card F) (L₁ * L₂)))
      ≤ (L₁ ^ (1 - σ) * L₂ ^ σ) / (Real.log (Nat.card F) *
          (3 / (2 * Real.log (Nat.card F) * δ₁)) * (L₁ ^ σ * L₂ ^ σ) * 1) := by gcongr
    _ = (L₁ ^ (1 - σ) / L₁ ^ σ) * (2 / 3 * δ₁) := by
        have h1 : L₁ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hL₁_pos _).ne'
        have h2 : L₂ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hL₂_pos _).ne'
        dsimp only [σ, L₁, L₂, L₃] at h1 h2 ⊢; field_simp [hlq.ne', hδ₁.ne', h1, h2]
    _ ≤ 2 / 3 * δ₁ := (mul_le_mul_of_nonneg_right hL₁_rpow (by positivity)).trans_eq (one_mul _)

private lemma nearAN_block_sum_lower {F : Type*} [Field F] [Finite F]
    {N k : ℕ} {κ' δ₀ δ₁ : ℝ} (hκ' : 0 ≤ κ')
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_pos : 0 < Real.log (Real.log (Real.log (N : ℝ))))
    (hδ₁ : 0 < δ₁) (hδ₁_le : δ₁ ≤ 1 / 2) (h2kδ₀ : 2 * κ' * δ₀ ≤ δ₁) (hδ₀_le : δ₀ ≤ δ₁)
    (hPPT : 2 / Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤ δ₁)
    (hm_bd : (Real.log (Real.log (Real.log (N : ℝ))) +
        ((k : ℝ) + 1) * Real.log (Nat.card F)) / Real.log (Real.log (N : ℝ)) ≤ δ₀) :
    (1 - δ₁) ^ 3 * Real.exp (-2 * κ') *
        ((Real.log (N : ℝ)) ^ (1 - nearSigma N κ') /
          ((Real.log (Real.log (N : ℝ))) ^ (1 - nearSigma N κ') *
            (Real.log (Real.log (Real.log (N : ℝ)))) ^ (1 - nearSigma N κ'))) *
        ((k : ℝ) + 1)⁻¹ ≤
      ∑ P ∈ nearBlockPrimes F N k,
        nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ') := by
  obtain ⟨hq, hq0, hlq⟩ := fieldLogPos F
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set σ := nearSigma N κ'; set m : ℕ := nearBaseDeg F N + k + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _); have hm_pos : (0 : ℝ) < m := by positivity
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁; have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hsum_ge : (Polynomial.monicIrreducibleCount F m : ℝ) *
      ((L₁ ^ (1 - σ) * L₂ ^ σ) / (Real.log (Nat.card F) * L₃ ^ (1 - σ) *
        (Nat.card F : ℝ) ^ (2 * σ * m) * ((k : ℝ) + 1))) ≤
      ∑ P ∈ nearBlockPrimes F N k, nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-σ) := by
    rw [← Polynomial.card_monicIrreduciblesFinset (R := F) (d := m), ← nearBlockPrimes_def,
      ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    obtain ⟨hPm, _, hdeg⟩ :=
      Polynomial.mem_monicIrreduciblesFinset.mp (nearBlockPrimes_def F N k ▸ hP)
    have hnorm_eq : (Polynomial.polyNorm P : ℝ) = (Nat.card F : ℝ) ^ (m : ℝ) := by
      rw [hPm.polyNorm, hdeg, Nat.cast_pow, Real.rpow_natCast]
    have hnorm_pos : 0 < (Polynomial.polyNorm P : ℝ) := by rw [hnorm_eq]; positivity
    have hdiff_pos := deg_sub_logb_pos hL₁ hL₂ hP
    have hnorm_mul : (Polynomial.polyNorm P : ℝ) ^ σ * (Polynomial.polyNorm P : ℝ) ^ σ =
        (Nat.card F : ℝ) ^ (2 * σ * m) := by
      rw [hnorm_eq, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]; congr 1; ring
    rw [nearPsiPrime_def]; dsimp only [σ]; rw [Real.rpow_neg hnorm_pos.le]
    calc _ ≤ (L₁ ^ (1 - σ) * L₂ ^ σ) / (Real.log (Nat.card F) * L₃ ^ (1 - σ) *
            ((Polynomial.polyNorm P : ℝ) ^ σ * (Polynomial.polyNorm P : ℝ) ^ σ) *
            ((P.natDegree : ℝ) - Real.logb (Nat.card F) (L₁ * L₂))) := by
          rw [hnorm_mul]; gcongr; exact (deg_sub_logb_bounds hL₁ hL₂ hP).2
      _ = _ := by dsimp only [σ, L₁, L₂, L₃]; field_simp [hlq.ne',
          (Real.rpow_pos_of_pos hL₃_pos _).ne', (Real.rpow_pos_of_pos hnorm_pos _).ne',
          hdiff_pos.ne']
  have hqm_ge : L₁ * L₂ ≤ (Nat.card F : ℝ) ^ m := by
    have hlt : Real.logb (Nat.card F) (L₁ * L₂) < (nearBaseDeg F N : ℝ) + 1 :=
      nearBaseDeg_def F N ▸ Nat.lt_floor_add_one _
    rw [← Real.rpow_logb hq0 hq.ne' (by nlinarith : 0 < L₁ * L₂), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by simp only [m]; push_cast; linarith)
  have hcount_ge : (1 - δ₁) * ((Nat.card F : ℝ) ^ m / m) ≤
      (Polynomial.monicIrreducibleCount F m : ℝ) := by
    have hppt := (abs_le.mp (Polynomial.abs_monicIrreducibleCount_sub_div_le (F := F) hm1)).1
    have hsq := Real.mul_self_sqrt (pow_nonneg hq0.le m)
    have h2div : 2 * Real.sqrt ((Nat.card F : ℝ) ^ m) / (Nat.card F : ℝ) ^ m ≤ δ₁ := by
      rw [show 2 * Real.sqrt ((Nat.card F : ℝ) ^ m) / (Nat.card F : ℝ) ^ m =
          2 / Real.sqrt ((Nat.card F : ℝ) ^ m) by
        field_simp [(Real.sqrt_pos.mpr (pow_pos hq0 m)).ne', (pow_pos hq0 m).ne']; linarith]
      exact (div_le_div_of_nonneg_left zero_le_two
        (Real.sqrt_pos.mpr (mul_pos hL₁_pos hL₂_pos)) (Real.sqrt_le_sqrt hqm_ge)).trans hPPT
    have hstep : 2 * (Nat.card F : ℝ) ^ ((m : ℝ) / 2) / m ≤ δ₁ * ((Nat.card F : ℝ) ^ m / m) := by
      rw [← show Real.sqrt ((Nat.card F : ℝ) ^ m) = (Nat.card F : ℝ) ^ ((m : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ m, ← Real.rpow_mul hq0.le]; congr 1; ring]
      exact (mul_le_mul_of_nonneg_right h2div (by positivity)).trans_eq'
        (by field_simp [(pow_pos hq0 m).ne', hm_pos.ne'])
    linarith [show (1 - δ₁) * ((Nat.card F : ℝ) ^ m / m) =
      (Nat.card F : ℝ) ^ m / m - δ₁ * ((Nat.card F : ℝ) ^ m / m) by ring]
  have hmlq : Real.log (Nat.card F) * m ≤ (1 + δ₀) * L₂ := by
    have hx : Real.logb (Nat.card F) (L₁ * L₂) = (L₂ + L₃) / Real.log (Nat.card F) := by
      dsimp only [Real.logb]; rw [Real.log_mul hL₁_pos.ne' hL₂_pos.ne']
    have hfl : (nearBaseDeg F N : ℝ) ≤ (L₂ + L₃) / Real.log (Nat.card F) := by
      rw [nearBaseDeg_def, ← hx]; exact Nat.floor_le (Real.logb_pos hq (by nlinarith)).le
    have hmul := (div_le_iff₀ hL₂_pos).mp hm_bd
    have hm_le : (m : ℝ) ≤
        (L₂ + L₃ + ((k : ℝ) + 1) * Real.log (Nat.card F)) / Real.log (Nat.card F) := by
      rw [add_div, mul_div_cancel_right₀ _ hlq.ne']; simp only [m]; push_cast; linarith
    exact (le_div_iff₀' hlq).mp (hm_le.trans (div_le_div_of_nonneg_right (by linarith) hlq.le))
  have hinv_m : (1 - δ₁) / L₂ ≤ 1 / (Real.log (Nat.card F) * m) := by
    rw [div_le_div_iff₀ hL₂_pos (mul_pos hlq hm_pos)]
    have hδ₀_nn : 0 ≤ δ₀ := (div_nonneg (by positivity) hL₂_pos.le).trans hm_bd
    have h1d : (1 - δ₁) * (1 + δ₀) ≤ 1 := by nlinarith
    exact ((mul_le_mul_of_nonneg_left hmlq (by linarith)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right h1d hL₂_pos.le)
  have hqpow_ge : (1 - δ₁) * Real.exp (-2 * κ') ≤
      (Nat.card F : ℝ) ^ m / (Nat.card F : ℝ) ^ (2 * σ * m) := by
    rw [← Real.rpow_natCast (Nat.card F : ℝ) m, ← Real.rpow_sub hq0, Real.rpow_def_of_pos hq0]
    have hexp_ge : -2 * κ' * (1 + δ₀) ≤ Real.log (Nat.card F) * (m - 2 * σ * m) := by
      dsimp only [σ]; rw [nearSigma_def]
      rw [show Real.log (Nat.card F) * (m - 2 * (1 / 2 + κ' / Real.log (Real.log (N : ℝ))) * m) =
        -2 * κ' * (Real.log (Nat.card F) * m / L₂) by
          dsimp only [L₂]; field_simp [hL₂_pos.ne']; ring]
      nlinarith [(div_le_iff₀ hL₂_pos).mpr hmlq]
    have h1d : 1 - δ₁ ≤ Real.exp (-2 * κ' * δ₀) := by linarith [Real.add_one_le_exp (-2 * κ' * δ₀)]
    exact (mul_le_mul_of_nonneg_right h1d (Real.exp_pos _).le).trans
      ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by linarith)))
  have hL₂_eq : L₂ ^ (1 - σ) = L₂ / L₂ ^ σ := by rw [Real.rpow_sub hL₂_pos, Real.rpow_one]
  have hprod_le := mul_le_mul (mul_le_mul_of_nonneg_left hqpow_ge (by linarith : 0 ≤ 1 - δ₁)) hinv_m
    (div_nonneg (by linarith) hL₂_pos.le) (mul_nonneg (by linarith) (by positivity))
  let fac : ℝ := (L₁ ^ (1 - σ) * L₂ ^ σ) / L₃ ^ (1 - σ) * ((k : ℝ) + 1)⁻¹
  calc (1 - δ₁) ^ 3 * Real.exp (-2 * κ') * (L₁ ^ (1 - σ) / (L₂ ^ (1 - σ) * L₃ ^ (1 - σ))) *
        ((k : ℝ) + 1)⁻¹
      = (1 - δ₁) * ((1 - δ₁) * Real.exp (-2 * κ')) * ((1 - δ₁) / L₂) * fac := by
          dsimp only [fac]; rw [hL₂_eq]; field_simp [hL₂_pos.ne',
            (Real.rpow_pos_of_pos hL₃_pos _).ne', (Real.rpow_pos_of_pos hL₂_pos _).ne']
    _ ≤ (1 - δ₁) * ((Nat.card F : ℝ) ^ m / (Nat.card F : ℝ) ^ (2 * σ * m)) *
          (1 / (Real.log (Nat.card F) * m)) * fac :=
        mul_le_mul_of_nonneg_right hprod_le (by dsimp only [fac]; positivity)
    _ = (1 - δ₁) * ((Nat.card F : ℝ) ^ m / m) * ((L₁ ^ (1 - σ) * L₂ ^ σ) /
          (Real.log (Nat.card F) * L₃ ^ (1 - σ) *
            (Nat.card F : ℝ) ^ (2 * σ * m) * ((k : ℝ) + 1))) := by
        dsimp only [fac]; field_simp [hlq.ne', hm_pos.ne',
          (Real.rpow_pos_of_pos hq0 _).ne', (Real.rpow_pos_of_pos hL₃_pos _).ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcount_ge (by positivity)).trans hsum_ge

private lemma near_log_one_add_lower {F : Type*} [Field F] [Finite F]
    {N : ℕ} {κ' γ' δ₁ : ℝ} (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hσ_nn : 0 ≤ nearSigma N κ') (hδ₁_le : δ₁ ≤ 1 / 12)
    (hpsi_bd : ∀ P ∈ nearPrimes F N γ', nearPsiPrime F N κ' P ≤ 2 / 3 * δ₁) :
    Real.exp ((1 - δ₁) * ∑ P ∈ nearPrimes F N γ',
        nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ')) ≤
      nearAN F N κ' γ' := by
  let y : F[X] → ℝ := fun P ↦ nearPsiPrime F N κ' P *
    (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ') / (1 + nearPsiPrime F N κ' P ^ 2)
  have hpt : ∀ P ∈ nearPrimes F N γ',
      (1 - δ₁) * (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ')) ≤
        y P - y P ^ 2 / 2 := fun P hP ↦ by
    set ψ := nearPsiPrime F N κ' P; set u := (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ')
    have hψ_pos : 0 < ψ := nearPsiPrime_pos hL₂ hP; have hψ_le : ψ ≤ 2 / 3 * δ₁ := hpsi_bd P hP
    have hnorm1 : (1 : ℝ) ≤ (Polynomial.polyNorm P : ℝ) := by
      exact_mod_cast Polynomial.one_le_polyNorm (mem_nearPrimes_monic_irreducible hP).1.ne_zero
    have hu_le1 : u ≤ 1 := by
      dsimp only [u]; rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hnorm1 hσ_nn)
    have hu_nn : 0 ≤ u := Real.rpow_nonneg (by linarith) _
    have hy_ge : (1 - ψ ^ 2) * (ψ * u) ≤ y P := by
      change (1 - ψ ^ 2) * (ψ * u) ≤ ψ * u / (1 + ψ ^ 2); rw [le_div_iff₀ (by positivity)]
      calc (1 - ψ ^ 2) * (ψ * u) * (1 + ψ ^ 2) = (ψ * u) * (1 - ψ ^ 4) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [sq_nonneg (ψ ^ 2)])
    have hy_le : y P ≤ ψ * u := div_le_self (mul_nonneg hψ_pos.le hu_nn) (by linarith [sq_nonneg ψ])
    have hy2_le : y P ^ 2 / 2 ≤ (ψ / 2) * (ψ * u) := by
      have := mul_le_mul (hy_le.trans (mul_le_of_le_one_right hψ_pos.le hu_le1)) hy_le
        (by dsimp only [y]; positivity) hψ_pos.le
      rw [sq]; linarith
    have hsq : ψ ^ 2 ≤ ψ := (sq ψ).symm ▸ (mul_le_of_le_one_right hψ_pos.le (by linarith))
    have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 - δ₁ ≤ 1 - ψ ^ 2 - ψ / 2)
      (mul_nonneg hψ_pos.le hu_nn)
    linarith [hy_ge, hy2_le, show (1 - ψ ^ 2 - ψ / 2) * (ψ * u) =
      (1 - ψ ^ 2) * (ψ * u) - (ψ / 2) * (ψ * u) by ring]
  have hsum_le : (1 - δ₁) * ∑ P ∈ nearPrimes F N γ',
      nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ') ≤
      ∑ P ∈ nearPrimes F N γ', (y P - y P ^ 2 / 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
  refine (Real.exp_le_exp.mpr hsum_le).trans ?_
  rw [Real.exp_sum, nearAN_eq_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun P hP ↦ ?_
  have hψ_pos : 0 < nearPsiPrime F N κ' P := nearPsiPrime_pos hL₂ hP
  have hy_nn : 0 ≤ y P := by dsimp only [y]; positivity
  have h1y : 1 + y P = (1 + nearPsiPrime F N κ' P ^ 2 +
      nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ')) /
      (1 + nearPsiPrime F N κ' P ^ 2) := by
    dsimp only [y]; field_simp [(by positivity : 1 + nearPsiPrime F N κ' P ^ 2 ≠ 0)]
  rw [← h1y]
  exact (Real.exp_le_exp.mpr (sub_sq_div_two_le_log_one_add hy_nn)).trans_eq
    (Real.exp_log (by linarith))

/-- **Lemma 5.2 (uniform in $\kappa' \in [\kappa/2, 2\kappa]$)**: exponential lower bound for
$\mathcal{A}_{\mathcal{N}}$. -/
theorem nearAN_lower_uniform (F : Type*) [Field F] [Finite F]
    {κ γ' δ : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ κ' : ℝ, κ / 2 ≤ κ' → κ' ≤ 2 * κ →
      Real.exp ((γ' * Real.exp (-2 * κ') - δ) *
        ((Real.log N) ^ (1 - nearSigma N κ') *
          (Real.log (Real.log (Real.log N))) ^ (nearSigma N κ') /
          (Real.log (Real.log N)) ^ (1 - nearSigma N κ'))) ≤ nearAN F N κ' γ' := by
  classical
  obtain ⟨_, _, hlq⟩ := fieldLogPos F
  let δ₁ : ℝ := min δ (1 / 2) / 6; let δ₀ : ℝ := δ₁ / (4 * κ + 1)
  have ⟨hδ₁, hδ₀⟩ : 0 < δ₁ ∧ 0 < δ₀ := ⟨by positivity, by positivity⟩
  have hδ₁_le : δ₁ ≤ 1 / 12 := by dsimp [δ₁]; linarith [min_le_right δ (1 / 2 : ℝ)]
  let M₁ := max (24 * κ) ((3 / (2 * Real.log (Nat.card F) * δ₁)) ^ 4)
  let M₃ := max ((2 / δ₁) ^ 2) (1 / (γ' * δ₁))
  obtain ⟨N₀, hN₀⟩ := exists_near_large_N hlq hγ0 hγ1 hδ₀ M₁ M₃
  refine ⟨N₀, fun N hN κ' hκlo hκhi ↦ ?_⟩
  obtain ⟨_, hL₁, hL₂, hL₃_ge2, hL₃_M₁, hL₃_M₃, _, hL₃_L₂, _, _, hrat1, hrat2⟩ := hN₀ N hN
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set K := nearKMax N γ'; set σ := nearSigma N κ'
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁; have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hL₃_pos : 0 < L₃ := Real.log_pos hL₂
  have h24 : 24 * κ ≤ L₂ := ((le_max_left _ _).trans hL₃_M₁).trans hL₃_L₂
  have hσ_bds := nearSigma_bounds (κ' := κ') (N := N) (c := 1 / 12) (by linarith) hL₂_pos
    (by dsimp only [L₂, L₁] at h24; linarith)
  have hPPT : 2 / Real.sqrt (L₁ * L₂) ≤ δ₁ := by
    have hsq : 2 / δ₁ ≤ Real.sqrt (L₁ * L₂) :=
      (Real.sqrt_sq (by positivity : 0 ≤ 2 / δ₁)).symm.trans_le (Real.sqrt_le_sqrt
        (((le_max_left _ _).trans hL₃_M₃).trans (hL₃_L₂.trans
          (le_mul_of_one_le_left hL₂_pos.le hL₁.le))))
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hL₁_pos hL₂_pos))]
    linarith [(div_le_iff₀ hδ₁).mp hsq]
  have hpsi_bd : ∀ P ∈ nearPrimes F N γ', nearPsiPrime F N κ' P ≤ 2 / 3 * δ₁ := fun P hP ↦
    let ⟨k, hk, hPk⟩ := mem_nearPrimes_iff.mp hP
    nearPsiPrime_le_of_large (by linarith) hL₁ hL₂ hL₃_ge2 (by linarith [hσ_bds.2])
      (Finset.mem_Icc.mp hk).1 hδ₁ ((le_max_right _ _).trans hL₃_M₁) hPk
  have hsum_blk : ∀ k ∈ Finset.Icc 1 K,
      (1 - δ₁) ^ 3 * Real.exp (-2 * κ') *
        (L₁ ^ (1 - σ) / (L₂ ^ (1 - σ) * L₃ ^ (1 - σ))) * ((k : ℝ) + 1)⁻¹ ≤
      ∑ P ∈ nearBlockPrimes F N k,
        nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-σ) := fun k hk ↦ by
    have hm_bd : (L₃ + ((k : ℝ) + 1) * Real.log (Nat.card F)) / L₂ ≤ δ₀ := by
      have hk' := div_le_div_of_nonneg_right (by gcongr; exact_mod_cast (Finset.mem_Icc.mp hk).2 :
        ((k : ℝ) + 1) * Real.log (Nat.card F) ≤ ((K : ℝ) + 1) * Real.log (Nat.card F)) hL₂_pos.le
      linarith [add_div L₃ (((k : ℝ) + 1) * Real.log (Nat.card F)) L₂, hrat1, hk', hrat2]
    have h2k_bd : 2 * κ' * δ₀ ≤ δ₁ :=
      (mul_le_mul_of_nonneg_right (by linarith : 2 * κ' ≤ 4 * κ + 1) hδ₀.le).trans_eq
        (mul_div_cancel₀ _ (by linarith))
    exact nearAN_block_sum_lower (by linarith) hL₁ hL₂ hL₃_pos hδ₁ (by linarith) h2k_bd
      (div_le_self hδ₁.le (by linarith)) hPPT hm_bd
  have hharm_ge : (1 - δ₁) * (γ' * L₃) ≤ ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) + 1)⁻¹ := by
    have hshift : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ))⁻¹ =
        1 + ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) + 1)⁻¹ := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        have hi : ∀ n, Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) :=
          fun n ↦ by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hi (m + 1), Finset.sum_insert (by simp), ih, hi m, Finset.sum_insert (by simp)]
        push_cast; ring
    have hlogK : γ' * L₃ ≤ Real.log ((K + 2 : ℕ) : ℝ) :=
      (Real.log_rpow hL₂_pos γ').symm.trans_le (Real.log_le_log (Real.rpow_pos_of_pos hL₂_pos _)
        (by have hfl : L₂ ^ γ' < (K : ℝ) + 1 := by
              dsimp only [K]; rw [nearKMax_def]; exact Nat.lt_floor_add_one _
            push_cast; linarith))
    have h1g := (div_le_iff₀ (mul_pos hγ0 hδ₁)).mp ((le_max_right _ _).trans hL₃_M₃)
    linarith [log_add_two_le_sum_Icc_inv K, hshift K]
  have hsum_all : (1 - δ₁) ^ 4 * Real.exp (-2 * κ') * γ' *
      (L₁ ^ (1 - σ) * L₃ ^ σ / L₂ ^ (1 - σ)) ≤
      ∑ P ∈ nearPrimes F N γ', nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-σ) := by
    rw [nearPrimes_eq_biUnion, Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_nearBlockPrimes hne]
    have hL₃_mul : L₃ / L₃ ^ (1 - σ) = L₃ ^ σ := by
      nth_rw 1 [← Real.rpow_one L₃]; rw [← Real.rpow_sub hL₃_pos]; congr 1; ring
    have h1 := Finset.sum_le_sum hsum_blk; rw [← Finset.mul_sum] at h1
    have h1m_nn : 0 ≤ 1 - δ₁ := by linarith
    rw [show (1 - δ₁) ^ 4 * Real.exp (-2 * κ') * γ' * (L₁ ^ (1 - σ) * L₃ ^ σ / L₂ ^ (1 - σ)) =
        (1 - δ₁) ^ 3 * Real.exp (-2 * κ') * (L₁ ^ (1 - σ) / (L₂ ^ (1 - σ) * L₃ ^ (1 - σ))) *
          ((1 - δ₁) * (γ' * L₃)) by rw [← hL₃_mul]; ring]
    exact (mul_le_mul_of_nonneg_left hharm_ge (by positivity)).trans h1
  have hge_const : γ' * Real.exp (-2 * κ') - δ ≤ (1 - δ₁) ^ 5 * (γ' * Real.exp (-2 * κ')) := by
    have h5 : 1 - 5 * δ₁ ≤ (1 - δ₁) ^ 5 := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : -2 ≤ -δ₁) 5
    have hge1 : γ' * Real.exp (-2 * κ') ≤ 1 :=
      (mul_le_of_le_one_right hγ0.le (Real.exp_le_one_iff.mpr (by linarith))).trans hγ1.le
    have h5d : 5 * δ₁ ≤ δ := by dsimp [δ₁]; linarith [min_le_left δ (1 / 2 : ℝ)]
    nlinarith [mul_nonneg hγ0.le (Real.exp_pos (-2 * κ')).le]
  refine (Real.exp_le_exp.mpr (((mul_le_mul_of_nonneg_right hge_const
    (by positivity : 0 ≤ L₁ ^ (1 - σ) * L₃ ^ σ / L₂ ^ (1 - σ))).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hsum_all (by linarith : 0 ≤ 1 - δ₁)))).trans
    (near_log_one_add_lower hL₂ (by linarith [hσ_bds.1]) hδ₁_le hpsi_bd)

/-- **Lemma 5.2**: exponential lower bound for $\mathcal{A}_{\mathcal{N}}$ at $\kappa$. -/
theorem nearAN_lower (F : Type*) [Field F] [Finite F]
    {κ γ' δ : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Real.exp ((γ' * Real.exp (-2 * κ) - δ) *
        ((Real.log N) ^ (1 - nearSigma N κ) *
          (Real.log (Real.log (Real.log N))) ^ (nearSigma N κ) /
          (Real.log (Real.log N)) ^ (1 - nearSigma N κ))) ≤ nearAN F N κ γ' := by
  obtain ⟨N₀, hN₀⟩ := nearAN_lower_uniform F hκ hγ0 hγ1 hδ
  exact ⟨N₀, fun N hN ↦ hN₀ N hN κ (by linarith) (by linarith)⟩

end Lemma52

/-! ### 3. Lemma 5.3: Contribution Outside $\mathcal{R}$ -/

section Lemma53

private lemma near_sdiff_sum_le_block_union {F : Type*} [Field F] [Finite F] [DecidableEq F[X]]
    {N : ℕ} {κ' a' γ' : ℝ} (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hΘ_nn : ∀ k ∈ Finset.Icc 1 (nearKMax N γ'), 0 ≤ nearTheta F N κ' a' k) :
    ∑ f ∈ nearSupport F N γ' \ nearResonatorSet F N κ' a' γ',
      (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ') *
        ∑ g ∈ Polynomial.monicDivisors f,
          nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ' ≤
    ∑ k ∈ Finset.Icc 1 (nearKMax N γ'),
      (∏ P ∈ nearPrimes F N γ' \ nearBlockPrimes F N k,
        (1 + nearPsiPrime F N κ' P ^ 2 +
          nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-nearSigma N κ'))) *
      (∏ P ∈ nearBlockPrimes F N k,
        (1 + (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ nearSigma N κ')⁻¹)) *
      ∑ S₁ ∈ (nearBlockPrimes F N k).powerset.filter
          (fun S₁ ↦ nearTheta F N κ' a' k < (S₁.card : ℝ)),
        ∏ P ∈ S₁, nearPsiPrime F N κ' P ^ 2 := by
  classical
  set K := nearKMax N γ'; set σ := nearSigma N κ'
  let term : F[X] → ℝ := fun f ↦ (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ σ) *
    ∑ g ∈ Polynomial.monicDivisors f, nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ σ
  let w : F[X] → ℝ := fun P ↦ nearPsiPrime F N κ' P ^ 2 +
    nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-σ)
  let invW : F[X] → ℝ := fun P ↦ 1 + (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ σ)⁻¹
  have hw_nn : ∀ P ∈ nearPrimes F N γ', 0 ≤ w P := fun P hP ↦ add_nonneg (sq_nonneg _)
    (mul_nonneg (nearPsiPrime_pos hL₂ hP).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let Rk : ℕ → Finset (Finset F[X]) := fun k ↦ (nearPrimes F N γ').powerset.filter
    (fun S ↦ nearTheta F N κ' a' k < ((S ∩ nearBlockPrimes F N k).card : ℝ))
  let R'k : ℕ → Finset (Finset F[X]) := fun k ↦ (nearBlockPrimes F N k).powerset.filter
    (fun S₁ ↦ nearTheta F N κ' a' k < (S₁.card : ℝ))
  have hsub_img : nearSupport F N γ' \ nearResonatorSet F N κ' a' γ' ⊆
      ((Finset.Icc 1 K).biUnion Rk).image (fun S ↦ ∏ P ∈ S, P) := fun f hf ↦ by
    rw [Finset.mem_sdiff] at hf; obtain ⟨S, hS, rfl⟩ := mem_nearSupport_iff.mp hf.1
    have hnot : ¬ ∀ k ∈ Finset.Icc 1 K, ((nearBlockPrimes F N k).filter (· ∣ ∏ P ∈ S, P)).card ≤
        Nat.floor (nearTheta F N κ' a' k) := fun h ↦
      hf.2 (mem_nearResonatorSet_iff.mpr ⟨hf.1, fun k hk _ ↦ by convert h k hk⟩)
    push Not at hnot; obtain ⟨k, hk, hgt⟩ := hnot
    rw [filter_nearBlockPrimes_dvd_prod hk hS, Finset.filter_mem_eq_inter,
      Nat.floor_lt (hΘ_nn k hk)] at hgt
    exact Finset.mem_image.mpr ⟨S, Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hS, hgt⟩⟩, rfl⟩
  have hmem_sub : ∀ S ∈ (Finset.Icc 1 K).biUnion Rk, S ⊆ nearPrimes F N γ' := fun S hS ↦
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_biUnion.mp hS).choose_spec.2).1
  have hinj : Set.InjOn (fun S : Finset F[X] ↦ ∏ P ∈ S, P)
      (((Finset.Icc 1 K).biUnion Rk : Finset (Finset F[X])) : Set (Finset F[X])) :=
    (nearSupport_prod_injOn N γ').mono fun S hS ↦
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hmem_sub S (Finset.mem_coe.mp hS)))
  have hsum1 : ∑ f ∈ nearSupport F N γ' \ nearResonatorSet F N κ' a' γ', term f ≤
      ∑ k ∈ Finset.Icc 1 K, ∑ S ∈ Rk k, ∏ P ∈ S, w P :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ hf _ ↦ by
      obtain ⟨S, hSm, rfl⟩ := Finset.mem_image.mp hf
      dsimp only [term, σ]; rw [nearSupport_term_eq_prod (hmem_sub S hSm)]
      exact Finset.prod_nonneg fun P hP ↦ hw_nn P (hmem_sub S hSm hP)).trans_eq
      (by rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun S hS ↦
        nearSupport_term_eq_prod (hmem_sub S hS)) |>.trans
      (sum_biUnion_le _ _ _ fun S hS ↦ Finset.prod_nonneg fun P hP ↦ hw_nn P (hmem_sub S hS hP))
  refine hsum1.trans (Finset.sum_le_sum fun k hk ↦ ?_)
  set Pk := nearBlockPrimes F N k; set Qk := nearPrimes F N γ' \ Pk
  have hPk_sub : Pk ⊆ nearPrimes F N γ' := fun P hP ↦ mem_nearPrimes_iff.mpr ⟨k, hk, hP⟩
  have hfact : ∑ S ∈ Rk k, ∏ P ∈ S, w P =
      (∏ P ∈ Qk, (1 + w P)) * (∑ S₁ ∈ R'k k, ∏ P ∈ S₁, w P) := by
    have hbij : ∑ S ∈ Rk k, ∏ P ∈ S, w P =
        ∑ p ∈ R'k k ×ˢ Qk.powerset, (∏ P ∈ p.1, w P) * (∏ P ∈ p.2, w P) :=
      Finset.sum_bij' (fun S _ ↦ (S ∩ Pk, S ∩ Qk)) (fun p _ ↦ p.1 ∪ p.2)
        (fun _ hS ↦ by simp only [Rk, R'k, Finset.mem_product, Finset.mem_filter,
          Finset.mem_powerset] at hS ⊢; exact ⟨⟨Finset.inter_subset_right, hS.2⟩,
          Finset.inter_subset_right⟩)
        (fun ⟨S₁, S₂⟩ hp ↦ by
          simp only [Rk, R'k, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
          have hd : Disjoint S₂ Pk :=
            Finset.disjoint_left.mpr fun P h2 ↦ (Finset.mem_sdiff.mp (hp.2 h2)).2
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1.1,
            Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.union_empty]
          exact ⟨Finset.union_subset (hp.1.1.trans hPk_sub)
            (hp.2.trans Finset.sdiff_subset), hp.1.2⟩)
        (fun S hS ↦ by rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hPk_sub,
          Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)])
        (fun ⟨S₁, S₂⟩ hp ↦ by
          simp only [R'k, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
          refine Prod.ext ?_ ?_ <;> ext P <;> simp only [Finset.mem_inter, Finset.mem_union]
          · exact ⟨fun ⟨h, _⟩ ↦ h.elim id fun h2 ↦ ((Finset.mem_sdiff.mp (hp.2 h2)).2 ‹_›).elim,
              fun h ↦ ⟨Or.inl h, hp.1.1 h⟩⟩
          · exact ⟨fun ⟨h, hQ⟩ ↦ h.elim (fun h1 ↦ ((Finset.mem_sdiff.mp hQ).2 (hp.1.1 h1)).elim)
              id, fun h ↦ ⟨Or.inr h, hp.2 h⟩⟩)
        fun S hS ↦ by
          have hs := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          rw [← Finset.prod_union (disjoint_sdiff_self_right.mono Finset.inter_subset_right
            Finset.inter_subset_right), ← Finset.inter_union_distrib_left,
            Finset.union_sdiff_of_subset hPk_sub, Finset.inter_eq_left.mpr hs]
    rw [hbij, Finset.sum_product, Finset.prod_one_add, mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S₁ _ ↦ by dsimp only; rw [Finset.mul_sum]
  rw [hfact, show (∏ P ∈ Qk, (1 + w P)) = ∏ P ∈ Qk, (1 + nearPsiPrime F N κ' P ^ 2 +
      nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-σ)) from
    Finset.prod_congr rfl fun _ _ ↦ by dsimp only [w]; ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun P hP ↦ by
    have := hw_nn P (Finset.mem_sdiff.mp hP).1; dsimp only [w] at this; linarith)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S₁ hS₁ ↦ ?_
  have hS₁_sub : S₁ ⊆ Pk := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
  have hinvW_ge1 : ∀ P ∈ Pk, 1 ≤ invW P := fun P hP ↦ by
    have hψ := (nearPsiPrime_pos (κ := κ') hL₂ (hPk_sub hP)).le
    exact le_add_of_nonneg_right (by positivity)
  have hw_fac : ∏ P ∈ S₁, w P = (∏ P ∈ S₁, nearPsiPrime F N κ' P ^ 2) * ∏ P ∈ S₁, invW P := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hPm := hPk_sub (hS₁_sub hP)
    have hψ := nearPsiPrime_pos (κ := κ') hL₂ hPm; have hn := polyNorm_pos_of_mem_nearPrimes hPm
    dsimp only [w, invW]; rw [Real.rpow_neg hn.le]; field_simp [hψ.ne', hn.ne']
  have hprod_le : ∏ P ∈ S₁, invW P ≤ ∏ P ∈ Pk, invW P :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hS₁_sub
      (fun P hP ↦ zero_le_one.trans (hinvW_ge1 P (hS₁_sub hP))) fun P hP _ ↦ hinvW_ge1 P hP
  rw [hw_fac]
  exact (mul_le_mul_of_nonneg_left hprod_le (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
    (mul_comm _ _)

private lemma near_block_inv_prod_le {F : Type*} [Field F] [Finite F]
    {N k : ℕ} {κ' a' ε₁ : ℝ} (ha' : 0 < a') (hε₁ : 0 < ε₁)
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_ge2 : 2 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hL₃_le_L₂ : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)))
    (hσ_lo : 1 / 2 < nearSigma N κ') (hσ_hi : nearSigma N κ' ≤ 7 / 12)
    (hk1 : 1 ≤ k) (hk_le : (k : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hqk_le : ((k : ℝ) + 1) * Real.log (Nat.card F) ≤ Real.log (Real.log (N : ℝ)) / 16)
    (hM_fac : (2 * Real.log (Nat.card F) ^ 3 / a') * 720 /
      ((3 / 16 : ℝ) ^ 6 * ε₁) ≤ Real.log (Real.log (Real.log (N : ℝ)))) :
    ∏ P ∈ nearBlockPrimes F N k,
      (1 + (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ nearSigma N κ')⁻¹) ≤
      Real.exp (ε₁ * nearTheta F N κ' a' k) := by
  obtain ⟨hq, _, hlq⟩ := fieldLogPos F
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂; set σ := nearSigma N κ'
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁; have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hL₃_pos : 0 < L₃ := Real.log_pos hL₂
  let r : ℝ := ((k : ℝ) + 1) * Real.log (Nat.card F) * L₃ ^ (1 - σ) / (L₁ ^ (1 - σ) * L₂ ^ σ)
  have hpt : ∀ P ∈ nearBlockPrimes F N k,
      1 + (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ σ)⁻¹ ≤ Real.exp r := fun P hP ↦ by
    have hn := polyNorm_pos_of_mem_block hP; have hd := deg_sub_logb_pos hL₁ hL₂ hP
    have hinv_eq : (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ σ)⁻¹ =
        ((P.natDegree : ℝ) - Real.logb (Nat.card F) (L₁ * L₂)) *
          (Real.log (Nat.card F) * L₃ ^ (1 - σ) / (L₁ ^ (1 - σ) * L₂ ^ σ)) := by
      rw [nearPsiPrime_def]; dsimp only [σ, L₁, L₂, L₃]
      field_simp [hlq.ne', (Real.rpow_pos_of_pos hL₃_pos _).ne',
        (Real.rpow_pos_of_pos hn _).ne', hd.ne',
        (Real.rpow_pos_of_pos hL₁_pos _).ne', (Real.rpow_pos_of_pos hL₂_pos _).ne']
    have hbd : (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ σ)⁻¹ ≤ r := by
      rw [hinv_eq]; exact (mul_le_mul_of_nonneg_right (deg_sub_logb_bounds hL₁ hL₂ hP).2
        (by positivity)).trans_eq (by dsimp [r]; ring)
    exact (Real.add_one_le_exp _).trans' (by linarith) |>.trans (Real.exp_le_exp.mpr hbd)
  refine (Finset.prod_le_prod₀ (fun P hP ↦ by
    have hψ := nearPsiPrime_pos_of_mem_block (κ' := κ') hL₁ hL₂ hP; positivity) hpt).trans ?_
  rw [Finset.prod_const, ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hL₁_split : L₁ = L₁ ^ (1 - σ) * L₁ ^ (2 - 2 * σ) * L₁ ^ (3 * σ - 2) := by
    rw [← Real.rpow_add hL₁_pos, ← Real.rpow_add hL₁_pos]
    nth_rw 1 [← Real.rpow_one L₁]; congr 1; ring
  have hL₃_split : L₃ ^ (1 - σ) = L₃ ^ (3 - 3 * σ) / L₃ ^ (2 - 2 * σ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hL₃_pos _).ne', ← Real.rpow_add hL₃_pos]; congr 1; ring
  have hfac_eq : (Real.log (Nat.card F) * (Nat.card F : ℝ) ^ (k + 1) * L₁) * r =
      nearTheta F N κ' a' k * ((((k : ℝ) + 1) * (k : ℝ) ^ 2 * (Nat.card F : ℝ) ^ (k + 1) *
        (Real.log (Nat.card F) ^ 3 / a') * L₁ ^ (3 * σ - 2) * L₃ ^ (3 - 3 * σ)) / L₂ ^ σ) := by
    have h1 : L₁ ^ (1 - σ) ≠ 0 := (Real.rpow_pos_of_pos hL₁_pos _).ne'
    have h2 : L₃ ^ (2 - 2 * σ) ≠ 0 := (Real.rpow_pos_of_pos hL₃_pos _).ne'
    have h3 : L₂ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hL₂_pos _).ne'
    dsimp only [r]; rw [nearTheta_def, hL₃_split]; nth_rw 1 [hL₁_split]
    dsimp only [σ, L₁, L₂, L₃] at h1 h2 h3 ⊢; field_simp [hlq.ne', hk_pos.ne', ha'.ne', h1, h2, h3]
  have hk3_le : ((k : ℝ) + 1) * (k : ℝ) ^ 2 ≤ 2 * L₂ ^ 3 :=
    (mul_le_mul (by linarith : (k : ℝ) + 1 ≤ 2 * L₂) (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2)
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hqk_exp : (Nat.card F : ℝ) ^ (k + 1) ≤ Real.exp (L₂ / 16) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < Nat.card F)]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hL₁_exp : L₁ ^ (3 * σ - 2) ≤ Real.exp (-L₂ / 4) := by
    refine (Real.rpow_le_rpow_of_exponent_le hL₁.le
      (by linarith : 3 * σ - 2 ≤ -(1 / 4 : ℝ))).trans_eq ?_
    rw [Real.rpow_def_of_pos hL₁_pos]; congr 1; ring
  have hL₃_pow : L₃ ^ (3 - 3 * σ) ≤ L₂ ^ 2 :=
    ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L₃)
      (by linarith : 3 - 3 * σ ≤ 2)).trans_eq (Real.rpow_two _)).trans
      (pow_le_pow_left₀ hL₃_pos.le hL₃_le_L₂ 2)
  have hL₂_s : 1 ≤ L₂ ^ σ := Real.one_le_rpow hL₂.le (by linarith)
  have hfac_le : (((k : ℝ) + 1) * (k : ℝ) ^ 2 * (Nat.card F : ℝ) ^ (k + 1) *
      (Real.log (Nat.card F) ^ 3 / a') * L₁ ^ (3 * σ - 2) * L₃ ^ (3 - 3 * σ)) / L₂ ^ σ ≤ ε₁ := by
    calc _ ≤ ((2 * L₂ ^ 3) * Real.exp (L₂ / 16) * (Real.log (Nat.card F) ^ 3 / a') *
          Real.exp (-L₂ / 4) * L₂ ^ 2) / 1 := by gcongr
      _ = (2 * Real.log (Nat.card F) ^ 3 / a') * (L₂ ^ 5 * Real.exp (-(3 / 16 : ℝ) * L₂)) := by
            rw [div_one, show -(3 / 16 : ℝ) * L₂ = L₂ / 16 + -L₂ / 4 by ring, Real.exp_add]; ring
      _ ≤ (2 * Real.log (Nat.card F) ^ 3 / a') * (720 / ((3 / 16 : ℝ) ^ 6 * L₂)) := by
          gcongr; simpa [Nat.factorial] using
            pow_mul_exp_neg_le (show (0 : ℝ) < 3 / 16 by norm_num) hL₂_pos 5
      _ ≤ ε₁ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith [(div_le_iff₀ (by positivity : 0 < (3 / 16 : ℝ) ^ 6 * ε₁)).mp
            (hM_fac.trans hL₃_le_L₂)]
  refine ((mul_le_mul_of_nonneg_right (card_nearBlockPrimes_le hL₁ hL₂) (by positivity)).trans_eq
    hfac_eq |>.trans (mul_le_mul_of_nonneg_left hfac_le
      (nearTheta_nonneg (F := F) N k (κ' := κ') ha'.le hL₃_pos.le))).trans_eq (mul_comm _ _)

private lemma near_block_psi_sq_sum_le {F : Type*} [Field F] [Finite F]
    {N k : ℕ} {κ' a' : ℝ} (hκ' : 0 < κ') (ha' : 0 < a') (hL₁ : 1 < Real.log (N : ℝ))
    (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_pos : 0 < Real.log (Real.log (Real.log (N : ℝ)))) (hk1 : 1 ≤ k) :
    ∑ P ∈ nearBlockPrimes F N k, nearPsiPrime F N κ' P ^ 2 ≤
      (nearTheta F N κ' a' k / a') * (Real.log (Real.log (N : ℝ))) ^ (2 * nearSigma N κ' - 1) := by
  obtain ⟨hq, hq0, hlq⟩ := fieldLogPos F
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set σ := nearSigma N κ'; set m : ℕ := nearBaseDeg F N + k + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _); have hm_pos : (0 : ℝ) < m := by positivity
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁; have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have h2σ_gt1 : 1 < 2 * σ := by dsimp only [σ]; rw [nearSigma_def]; linarith [div_pos hκ' hL₂_pos]
  have hm_gt : L₂ / Real.log (Nat.card F) < m := by
    have hfl : Real.logb (Nat.card F) (L₁ * L₂) < (nearBaseDeg F N : ℝ) + 1 :=
      nearBaseDeg_def F N ▸ Nat.lt_floor_add_one _
    rw [show Real.logb (Nat.card F) (L₁ * L₂) = (L₂ + L₃) / Real.log (Nat.card F) from by
      dsimp only [Real.logb]; rw [Real.log_mul hL₁_pos.ne' hL₂_pos.ne']] at hfl
    have h1 := div_lt_div_of_pos_right (by linarith : L₂ < L₂ + L₃) hlq
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; simp only [m]; push_cast; linarith
  have hsum : ∑ P ∈ nearBlockPrimes F N k, nearPsiPrime F N κ' P ^ 2 ≤
      (Polynomial.monicIrreducibleCount F m : ℝ) *
        ((L₁ ^ (2 - 2 * σ) * L₂ ^ (2 * σ)) /
          (Real.log (Nat.card F) ^ 2 * L₃ ^ (2 - 2 * σ) * (Nat.card F : ℝ) ^ m * (k : ℝ) ^ 2)) := by
    rw [← Polynomial.card_monicIrreduciblesFinset (R := F) (d := m), ← nearBlockPrimes_def,
      ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    obtain ⟨hPm, _, hdeg⟩ :=
      Polynomial.mem_monicIrreduciblesFinset.mp (nearBlockPrimes_def F N k ▸ hP)
    have hnorm_sq : (Nat.card F : ℝ) ^ m ≤ ((Polynomial.polyNorm P : ℝ) ^ σ) ^ 2 := by
      rw [hPm.polyNorm, hdeg, Nat.cast_pow,
        ← Real.rpow_natCast (Nat.card F : ℝ) (nearBaseDeg F N + k + 1),
        ← Real.rpow_mul hq0.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq0.le]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by push_cast; nlinarith [h2σ_gt1, hm_pos.le])
    have hdiff_sq : (k : ℝ) ^ 2 ≤ ((P.natDegree : ℝ) - Real.logb (Nat.card F) (L₁ * L₂)) ^ 2 :=
      pow_le_pow_left₀ hk_pos.le (deg_sub_logb_bounds hL₁ hL₂ hP).1.le 2
    have hnum_eq : (L₁ ^ (1 - σ) * L₂ ^ σ) ^ 2 = L₁ ^ (2 - 2 * σ) * L₂ ^ (2 * σ) := by
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hL₁_pos.le,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hL₂_pos.le]; congr 2 <;> ring
    have hL₃_eq : (L₃ ^ (1 - σ)) ^ 2 = L₃ ^ (2 - 2 * σ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL₃_pos.le]; congr 1; ring
    rw [nearPsiPrime_def]; dsimp only [σ]; rw [div_pow, hnum_eq, mul_pow, mul_pow, mul_pow, hL₃_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left hnorm_sq (by positivity)) hdiff_sq
        (by positivity) (by positivity))
  refine (hsum.trans (mul_le_mul_of_nonneg_right
    (Polynomial.monicIrreducibleCount_le_div hm1) (by positivity))).trans ?_
  calc ((Nat.card F : ℝ) ^ m / m) * _
      = (L₁ ^ (2 - 2 * σ) * L₂ ^ (2 * σ)) / (Real.log (Nat.card F) * L₃ ^ (2 - 2 * σ) *
          (k : ℝ) ^ 2 * (Real.log (Nat.card F) * m)) := by
        field_simp [(pow_pos hq0 m).ne', hlq.ne', (Real.rpow_pos_of_pos hL₃_pos _).ne',
          hk_pos.ne', hm_pos.ne']
    _ ≤ (L₁ ^ (2 - 2 * σ) * L₂ ^ (2 * σ)) /
          (Real.log (Nat.card F) * L₃ ^ (2 - 2 * σ) * (k : ℝ) ^ 2 * L₂) := by
        have hm_bd : L₂ ≤ Real.log (Nat.card F) * m := (div_lt_iff₀' hlq).mp hm_gt |>.le; gcongr
    _ = (nearTheta F N κ' a' k / a') * L₂ ^ (2 * σ - 1) := by
        rw [nearTheta_def, Real.rpow_sub hL₂_pos, Real.rpow_one]
        dsimp only [σ, L₁, L₂, L₃]; field_simp [ha'.ne', hlq.ne',
          (Real.rpow_pos_of_pos hL₃_pos _).ne', hk_pos.ne', hL₂_pos.ne']

private lemma near_block_rankin_le {F : Type*} [Field F] [Finite F]
    {N k : ℕ} {κ' a' ε₂ c₀ : ℝ} (hκ' : 0 < κ') (ha1 : 1 < a') (hε₂ : 0 < ε₂) (hε₂_le : ε₂ ≤ 1 / 2)
    (hc₀ : c₀ = 3 * (a' - 1) ^ 2 / (8 * a' ^ 2))
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_pos : 0 < Real.log (Real.log (Real.log (N : ℝ)))) (hk1 : 1 ≤ k)
    (hL₂_err : 2 * κ' * Real.log (Real.log (Real.log (N : ℝ))) / Real.log (Real.log (N : ℝ)) ≤ ε₂) :
    (∏ P ∈ nearBlockPrimes F N k, (1 + nearPsiPrime F N κ' P ^ 2))⁻¹ *
      (∑ S₁ ∈ (nearBlockPrimes F N k).powerset.filter
          (fun S₁ ↦ nearTheta F N κ' a' k < (S₁.card : ℝ)),
        ∏ P ∈ S₁, nearPsiPrime F N κ' P ^ 2) ≤
      Real.exp (-(c₀ - 2 * ε₂) * nearTheta F N κ' a' k) := by
  let t : ℝ := (a' - 1) / (2 * a'); let b : ℝ := 1 + t
  have ht0 : 0 < t := div_pos (sub_pos.mpr ha1) (by positivity)
  have hb1 : 1 < b := lt_add_of_pos_right 1 ht0; have hb0 : 0 < b := zero_lt_one.trans hb1
  set Pk := nearBlockPrimes F N k; set Θk := nearTheta F N κ' a' k
  set L₂ := Real.log (Real.log (N : ℝ)); set L₃ := Real.log L₂
  let ψ₂ : F[X] → ℝ := fun P ↦ nearPsiPrime F N κ' P ^ 2
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hΘ_nn := nearTheta_nonneg (F := F) N k (κ' := κ') (by linarith : 0 ≤ a') hL₃_pos.le
  have hrankin : ∑ S₁ ∈ Pk.powerset.filter (fun S₁ ↦ Θk < (S₁.card : ℝ)), ∏ P ∈ S₁, ψ₂ P ≤
      b ^ (-Θk) * ∏ P ∈ Pk, (1 + b * ψ₂ P) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine (Finset.sum_le_sum fun S₁ hS₁ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
    calc ∏ P ∈ S₁, ψ₂ P
        ≤ (b ^ (-Θk) * b ^ (S₁.card : ℝ)) * ∏ P ∈ S₁, ψ₂ P :=
          le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (by
            rw [← Real.rpow_add hb0]
            exact Real.one_le_rpow hb1.le (by linarith [(Finset.mem_filter.mp hS₁).2]))
      _ = b ^ (-Θk) * ∏ P ∈ S₁, (b * ψ₂ P) := by
          rw [mul_assoc, Real.rpow_natCast, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have hratio : (∏ P ∈ Pk, (1 + ψ₂ P))⁻¹ * (∏ P ∈ Pk, (1 + b * ψ₂ P)) ≤
      Real.exp (t * ∑ P ∈ Pk, ψ₂ P) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun P _ ↦ ?_
    have h1 : (1 + ψ₂ P)⁻¹ * (1 + b * ψ₂ P) ≤ 1 + t * ψ₂ P := by
      rw [inv_mul_le_iff₀ (by positivity)]
      change 1 + (1 + t) * ψ₂ P ≤ (1 + ψ₂ P) * (1 + t * ψ₂ P)
      nlinarith [mul_nonneg ht0.le (sq_nonneg (ψ₂ P))]
    exact h1.trans (by linarith [Real.add_one_le_exp (t * ψ₂ P)])
  have hL₂_rpow : L₂ ^ (2 * nearSigma N κ' - 1) ≤ 1 + 2 * ε₂ := by
    rw [show 2 * nearSigma N κ' - 1 = 2 * κ' / L₂ by rw [nearSigma_def]; ring,
      Real.rpow_def_of_pos hL₂_pos, show L₃ * (2 * κ' / L₂) = 2 * κ' * L₃ / L₂ by ring]
    linarith [exp_sub_one_le_two_mul (by positivity : 0 ≤ 2 * κ' * L₃ / L₂)
      (hL₂_err.trans hε₂_le)]
  have hsum_psi :=
    near_block_psi_sq_sum_le (F := F) (a' := a') hκ' (by linarith) hL₁ hL₂ hL₃_pos hk1
  have hc₀_le : c₀ ≤ Real.log b - t / a' := by
    have : c₀ = t - t ^ 2 / 2 - t / a' := by rw [hc₀]; dsimp [t]; field_simp [ha1.ne']; ring
    linarith [sub_sq_div_two_le_log_one_add ht0.le]
  have h1 : t * (1 + 2 * ε₂) / a' - Real.log b ≤ -(c₀ - 2 * ε₂) := by
    have ht_le : t / a' ≤ 1 := by dsimp [t]; rw [div_div, div_le_one (by positivity)]; nlinarith
    have h2 : (t / a') * (2 * ε₂) ≤ 2 * ε₂ :=
      (mul_le_mul_of_nonneg_right ht_le (by positivity)).trans_eq (one_mul _)
    linarith [show t * (1 + 2 * ε₂) / a' = t / a' + (t / a') * (2 * ε₂) by ring]
  have hpow_le : b ^ (-Θk) * ((∏ P ∈ Pk, (1 + ψ₂ P))⁻¹ * ∏ P ∈ Pk, (1 + b * ψ₂ P)) ≤
      Real.exp (-(c₀ - 2 * ε₂) * Θk) := by
    rw [Real.rpow_def_of_pos hb0]
    refine (mul_le_mul_of_nonneg_left (hratio.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hsum_psi.trans (mul_le_mul_of_nonneg_left hL₂_rpow
        (by positivity))) ht0.le))) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right h1 hΘ_nn).trans_eq'
      (by dsimp only [Θk]; ring))
  exact (mul_le_mul_of_nonneg_left hrankin (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦
    by positivity))).trans (hpow_le.trans_eq' (by ring))

private lemma near_sum_exp_theta_le {F : Type*} [Field F] [Finite F]
    {N : ℕ} {κ κ' γ' a' c₀ η : ℝ} (hκhi : κ' ≤ 2 * κ) (ha' : 0 < a') (hc₀ : 0 < c₀) (hη : 0 < η)
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_ge2 : 2 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hL₃_le_L₂ : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)))
    (hexpL₂ : Real.exp (Real.log (Real.log (N : ℝ))) = Real.log (N : ℝ))
    (h2sub_le1 : 2 - 2 * nearSigma N κ' ≤ 1)
    (hK_le_L₂ : (nearKMax N γ' : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hM_eta : 2 / (((c₀ / 2) * a' * Real.exp (-4 * κ) / (120 * Real.log (Nat.card F))) ^ 2 * η) ≤
      Real.log (Real.log (Real.log (N : ℝ)))) :
    ∑ k ∈ Finset.Icc 1 (nearKMax N γ'), Real.exp (-(c₀ / 2) * nearTheta F N κ' a' k) ≤ η := by
  obtain ⟨_, _, hlq⟩ := fieldLogPos F
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂; set K := nearKMax N γ'
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  let c₂ := (c₀ / 2) * a' * Real.exp (-4 * κ) / (120 * Real.log (Nat.card F))
  have hc₂ : 0 < c₂ := by positivity
  have hL₁_div : L₂ / 120 ≤ L₁ / L₂ ^ 3 := by
    have hpow := Real.pow_div_factorial_le_exp L₂ hL₂_pos.le 5
    rw [hexpL₂, show ((5 : ℕ).factorial : ℝ) = 120 by norm_num,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 120)] at hpow
    have h1 : L₂ ^ 2 / 120 ≤ L₁ / L₂ ^ 3 := (div_le_div_iff₀ (by norm_num)
      (pow_pos hL₂_pos 3)).mpr (by linarith [show L₂ ^ 2 * L₂ ^ 3 = L₂ ^ 5 by ring])
    have h2 : L₂ ≤ L₂ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hL₂_pos.le hL₂.le
    linarith [div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 120)]
  have hpt : ∀ k ∈ Finset.Icc 1 K,
      Real.exp (-(c₀ / 2) * nearTheta F N κ' a' k) ≤ Real.exp (-c₂ * L₂) := fun k hk ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hk_le : (k : ℝ) ≤ L₂ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans hK_le_L₂
    have hL₃_pow : L₃ ^ (2 - 2 * nearSigma N κ') ≤ L₂ := ((Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ L₃) h2sub_le1).trans_eq (Real.rpow_one _)).trans hL₃_le_L₂
    have hden_le : Real.log (Nat.card F) * (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ') ≤
        Real.log (Nat.card F) * L₂ ^ 3 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk_pos.le hk_le 2) hlq.le)
        hL₃_pow (Real.rpow_nonneg (by linarith) _) (by positivity)).trans_eq (by ring)
    have hexp_ge : Real.exp (-4 * κ) ≤ Real.exp (-2 * κ') := Real.exp_le_exp.mpr (by linarith)
    have hΘ_ge : c₂ * L₂ ≤ (c₀ / 2) * nearTheta F N κ' a' k := by
      rw [nearTheta_def, rpow_log_two_sub_two_sigma hL₁ hL₂_pos κ']
      calc c₂ * L₂ = (c₀ / 2) * (a' * (Real.exp (-4 * κ) * (L₂ / 120)) /
            Real.log (Nat.card F)) := by dsimp [c₂]; ring
        _ ≤ (c₀ / 2) * (a' * (L₁ * Real.exp (-2 * κ')) / (Real.log (Nat.card F) * L₂ ^ 3)) := by
            rw [show a' * (L₁ * Real.exp (-2 * κ')) / (Real.log (Nat.card F) * L₂ ^ 3) =
              a' * (Real.exp (-2 * κ') * (L₁ / L₂ ^ 3)) / Real.log (Nat.card F) by ring]
            gcongr
        _ ≤ _ := by gcongr
    linarith
  calc ∑ k ∈ Finset.Icc 1 K, Real.exp (-(c₀ / 2) * nearTheta F N κ' a' k)
      ≤ ∑ _k ∈ Finset.Icc 1 K, Real.exp (-c₂ * L₂) := Finset.sum_le_sum hpt
    _ ≤ L₂ * Real.exp (-c₂ * L₂) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hK_le_L₂ (Real.exp_pos _).le
    _ ≤ 2 / (c₂ ^ 2 * L₂) := by simpa [Nat.factorial] using pow_mul_exp_neg_le hc₂ hL₂_pos 1
    _ ≤ η := by
        rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hc₂) hL₂_pos)]
        linarith [(div_le_iff₀ (mul_pos (sq_pos_of_pos hc₂) hη)).mp (hM_eta.trans hL₃_le_L₂)]

/-- **Lemma 5.3 (uniform in $\kappa' \in [\kappa/2, 2\kappa]$)**: negligible contribution of
polynomials outside $\mathcal{R}$. -/
theorem sum_not_mem_nearResonatorSet_le_uniform (F : Type*) [Field F] [Finite F] [DecidableEq F[X]]
    {κ γ' a' η : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (ha1 : 1 < a') (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ κ' : ℝ, κ / 2 ≤ κ' → κ' ≤ 2 * κ →
      (∑ H ∈ nearSupport F N γ', nearPsi F N κ' γ' H ^ 2)⁻¹ *
        ∑ f ∈ nearSupport F N γ' \ nearResonatorSet F N κ' a' γ',
          (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ') *
            ∑ g ∈ Polynomial.monicDivisors f,
              nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ'
        ≤ η * nearAN F N κ' γ' := by
  obtain ⟨_, _, hlq⟩ := fieldLogPos F
  let c₀ : ℝ := 3 * (a' - 1) ^ 2 / (8 * a' ^ 2); have hc₀ : 0 < c₀ := by positivity
  let ε₁ : ℝ := c₀ / 4; let ε₂ : ℝ := min (c₀ / 8) (1 / 2)
  have ⟨hε₁, hε₂⟩ : 0 < ε₁ ∧ 0 < ε₂ := ⟨by positivity, by positivity⟩
  let δ_r : ℝ := min (1 / 16) (ε₂ / (4 * κ + 1)); have hδ_r : 0 < δ_r := by positivity
  let M₁ := max (24 * κ) ((2 * Real.log (Nat.card F) ^ 3 / a') * 720 / ((3 / 16 : ℝ) ^ 6 * ε₁))
  let M₃ := 2 / (((c₀ / 2) * a' * Real.exp (-4 * κ) / (120 * Real.log (Nat.card F))) ^ 2 * η)
  obtain ⟨N₀, hN₀⟩ := exists_near_large_N hlq hγ0 hγ1 hδ_r M₁ M₃
  refine ⟨N₀, fun N hN κ' hκlo hκhi ↦ ?_⟩
  obtain ⟨_, hL₁, hL₂, hL₃_ge2, hL₃_M₁, hL₃_M₃, hexpL₂, hL₃_L₂, _, hK_L₂, hrat1, hrat2⟩ := hN₀ N hN
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set K := nearKMax N γ'; set σ := nearSigma N κ'
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂; have hL₃_pos : 0 < L₃ := Real.log_pos hL₂
  have h24 : 24 * κ ≤ L₂ := ((le_max_left _ _).trans hL₃_M₁).trans hL₃_L₂
  have hσ_bds := nearSigma_bounds (κ' := κ') (N := N) (c := 1 / 12) (by linarith) hL₂_pos
    (by dsimp only [L₂, L₁] at h24; linarith)
  have hL₂_err : 2 * κ' * L₃ / L₂ ≤ ε₂ := by
    have h1 : L₃ / L₂ ≤ ε₂ / (4 * κ + 1) :=
      hrat1.trans (by linarith [min_le_right (1 / 16 : ℝ) (ε₂ / (4 * κ + 1))])
    have hmul := mul_le_mul (by linarith : 2 * κ' ≤ 4 * κ + 1) h1 (by positivity) (by positivity)
    rw [mul_div_cancel₀ _ (by linarith)] at hmul
    linarith [show 2 * κ' * L₃ / L₂ = (2 * κ') * (L₃ / L₂) by ring]
  have hΘ_nn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ nearTheta F N κ' a' k := fun k _ ↦
    nearTheta_nonneg N k (by linarith) hL₃_pos.le
  have hden_pos := sum_nearSupport_psi_sq_pos (F := F) N κ' γ'
  let M : ℝ := nearAN F N κ' γ' * ∑ H ∈ nearSupport F N γ', nearPsi F N κ' γ' H ^ 2
  have hM_pos : 0 < M := mul_pos (lt_of_lt_of_le zero_lt_one (one_le_nearAN hL₂)) hden_pos
  have hblock_le : ∀ k ∈ Finset.Icc 1 K,
      (∏ P ∈ nearPrimes F N γ' \ nearBlockPrimes F N k,
        (1 + nearPsiPrime F N κ' P ^ 2 +
          nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-σ))) *
      (∏ P ∈ nearBlockPrimes F N k,
        (1 + (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ σ)⁻¹)) *
      (∑ S₁ ∈ (nearBlockPrimes F N k).powerset.filter
          (fun S₁ ↦ nearTheta F N κ' a' k < (S₁.card : ℝ)),
        ∏ P ∈ S₁, nearPsiPrime F N κ' P ^ 2) ≤
      Real.exp (-(c₀ / 2) * nearTheta F N κ' a' k) * M := fun k hk ↦ by
    set Pk := nearBlockPrimes F N k; set Qk := nearPrimes F N γ' \ Pk
    let Θk := nearTheta F N κ' a' k
    have hPk_sub : Pk ⊆ nearPrimes F N γ' := fun P hP ↦ mem_nearPrimes_iff.mpr ⟨k, hk, hP⟩
    let φ : F[X] → ℝ := fun P ↦ 1 + nearPsiPrime F N κ' P ^ 2 +
      nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (-σ)
    let invP : F[X] → ℝ := fun P ↦ 1 + (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ σ)⁻¹
    let prod1 : ℝ := ∏ P ∈ Pk, (1 + nearPsiPrime F N κ' P ^ 2)
    let tailSum : ℝ := ∑ S₁ ∈ Pk.powerset.filter
      (fun S₁ ↦ Θk < (S₁.card : ℝ)), ∏ P ∈ S₁, nearPsiPrime F N κ' P ^ 2
    have hM_split : M = (∏ P ∈ Pk, φ P) * (∏ P ∈ Qk, φ P) := by
      dsimp only [M, φ, σ]; rw [nearAN_mul_sum_psi_sq_eq_prod,
        ← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hPk_sub]
    have hPk_den : prod1 ≤ ∏ P ∈ Pk, φ P :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun P hP ↦ by
        have hψ := (nearPsiPrime_pos (κ := κ') hL₂ (hPk_sub hP)).le; dsimp only [φ]
        linarith [mul_nonneg hψ (Real.rpow_nonneg (Nat.cast_nonneg P.polyNorm) (-σ))]
    have hqk_le : ((k : ℝ) + 1) * Real.log (Nat.card F) ≤ L₂ / 16 := by
      have hk' : (k : ℝ) ≤ K := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
      have h16 : δ_r / 2 ≤ 1 / 16 := by
        dsimp [δ_r]; linarith [min_le_left (1 / 16 : ℝ) (ε₂ / (4 * κ + 1))]
      have := (div_le_iff₀ hL₂_pos).mp hrat2
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ K + 1) hlq.le]
    have hinv_le := near_block_inv_prod_le (F := F) (N := N) (k := k) (κ' := κ') (a' := a')
      (by linarith) hε₁ hL₁ hL₂ hL₃_ge2 hL₃_L₂ hσ_bds.1 (by linarith [hσ_bds.2])
      (Finset.mem_Icc.mp hk).1 ((Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans hK_L₂) hqk_le
      ((le_max_right _ _).trans hL₃_M₁)
    have hrank_le := near_block_rankin_le (F := F) (N := N) (k := k) (κ' := κ') (a' := a')
      (by linarith) ha1 hε₂ (min_le_right _ _) rfl hL₁ hL₂ hL₃_pos (Finset.mem_Icc.mp hk).1
      hL₂_err
    have hQk_nn : 0 ≤ ∏ P ∈ Qk, φ P := Finset.prod_nonneg fun P hP ↦ by
      have := (nearPsiPrime_pos (κ := κ') hL₂ (Finset.mem_sdiff.mp hP).1).le; dsimp [φ]; positivity
    have hmul_exps : Real.exp (ε₁ * Θk) * Real.exp (-(c₀ - 2 * ε₂) * Θk) ≤
        Real.exp (-(c₀ / 2) * Θk) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have : ε₁ - (c₀ - 2 * ε₂) ≤ -(c₀ / 2) := by
        dsimp [ε₁, ε₂]; linarith [min_le_left (c₀ / 8) (1 / 2)]
      nlinarith [hΘ_nn k hk]
    have htail_le : prod1⁻¹ * ((∏ P ∈ Pk, invP P) * tailSum) ≤ Real.exp (-(c₀ / 2) * Θk) := by
      rw [mul_left_comm]
      exact (mul_le_mul hinv_le hrank_le (by positivity) (Real.exp_pos _).le).trans hmul_exps
    have hcomb2 : (∏ P ∈ Pk, invP P) * tailSum ≤ Real.exp (-(c₀ / 2) * Θk) * ∏ P ∈ Pk, φ P :=
      (((inv_mul_le_iff₀ (Finset.prod_pos fun _ _ ↦ by positivity)).mp htail_le).trans_eq
        (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hPk_den (Real.exp_pos _).le)
    refine ((mul_le_mul_of_nonneg_left hcomb2 hQk_nn).trans_eq'
      (by dsimp only [φ, invP, tailSum, Θk]; ring)).trans_eq (by rw [hM_split]; ring)
  have hsum_exp := near_sum_exp_theta_le (F := F) (N := N) hκhi (by linarith) hc₀ hη hL₁ hL₂
    hL₃_ge2 hL₃_L₂ hexpL₂ (by linarith [hσ_bds.1]) hK_L₂ hL₃_M₃
  rw [inv_mul_le_iff₀ hden_pos]
  refine ((near_sdiff_sum_le_block_union hL₂ hΘ_nn).trans
    (Finset.sum_le_sum hblock_le)).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hsum_exp hM_pos.le).trans_eq (by dsimp only [M]; ring)

/-- **Lemma 5.3**: negligible contribution of polynomials outside $\mathcal{R}$ at $\kappa$. -/
theorem sum_not_mem_nearResonatorSet_le (F : Type*) [Field F] [Finite F] [DecidableEq F[X]]
    {κ γ' a' η : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (ha1 : 1 < a') (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∑ H ∈ nearSupport F N γ', nearPsi F N κ γ' H ^ 2)⁻¹ *
        ∑ f ∈ nearSupport F N γ' \ nearResonatorSet F N κ a' γ',
          (nearPsi F N κ γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ) *
            ∑ g ∈ Polynomial.monicDivisors f,
              nearPsi F N κ γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ
        ≤ η * nearAN F N κ γ' := by
  obtain ⟨N₀, hN₀⟩ := sum_not_mem_nearResonatorSet_le_uniform F hκ hγ0 hγ1 ha1 hη
  exact ⟨N₀, fun N hN ↦ hN₀ N hN κ (by linarith) (by linarith)⟩

end Lemma53

/-! ### 4. Lemma 5.4: Small-Degree Divisors Inside $\mathcal{R}$ -/

section Lemma54

private lemma near_inner_small_divisor_eq {F : Type*} [Field F] [Finite F]
    {N : ℕ} {κ' γ' ε : ℝ} (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    {S : Finset F[X]} (hS : S ⊆ nearPrimes F N γ') :
    let f := ∏ P ∈ S, P
    (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ') *
      ∑ g ∈ (Polynomial.monicDivisors f).filter
          (fun g ↦ (g.natDegree : ℝ) ≤ (f.natDegree : ℝ) - ε * Real.logb (Nat.card F) N),
        nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ' =
    nearPsi F N κ' γ' f ^ 2 *
      ∑ U ∈ S.powerset.filter
          (fun U ↦ ε * Real.logb (Nat.card F) N ≤ ((∏ P ∈ U, P).natDegree : ℝ)),
        (∏ P ∈ U, nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ nearSigma N κ')⁻¹ := by
  classical
  intro f; let thr : ℝ := ε * Real.logb (Nat.card F) N
  have hfilt : ∑ g ∈ (Polynomial.monicDivisors f).filter
      (fun g ↦ (g.natDegree : ℝ) ≤ (f.natDegree : ℝ) - thr),
      nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ' =
      ∑ U ∈ S.powerset, if thr ≤ ((∏ P ∈ U, P).natDegree : ℝ) then
        nearPsi F N κ' γ' (∏ P ∈ S \ U, P) *
          (Polynomial.polyNorm (∏ P ∈ S \ U, P) : ℝ) ^ nearSigma N κ' else 0 := by
    rw [Finset.sum_filter, sum_monicDivisors_prod hS]
    refine Finset.sum_bij' (fun T _ ↦ S \ T) (fun U _ ↦ S \ U)
      (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun _ hT ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT))
      (fun _ hU ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)) fun T hT ↦ ?_
    have hTS := Finset.mem_powerset.mp hT; rw [Finset.sdiff_sdiff_eq_self hTS]
    have hdeg : (f.natDegree : ℝ) =
        ((∏ P ∈ T, P).natDegree : ℝ) + ((∏ P ∈ S \ T, P).natDegree : ℝ) := by
      rw [show f = (∏ P ∈ T, P) * (∏ P ∈ S \ T, P) from
        (Finset.prod_sdiff hTS).symm.trans (mul_comm _ _),
        (monic_prod_of_subset_nearPrimes (hTS.trans hS)).natDegree_mul
          (monic_prod_of_subset_nearPrimes (T := S \ T) (Finset.sdiff_subset.trans hS)),
        Nat.cast_add]
    simp only [show ((∏ P ∈ T, P).natDegree : ℝ) ≤ (f.natDegree : ℝ) - thr ↔
      thr ≤ ((∏ P ∈ S \ T, P).natDegree : ℝ) by rw [hdeg]; constructor <;> intro h <;> linarith]
  rw [hfilt, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hUS := Finset.mem_powerset.mp hU
  rw [mul_ite, mul_zero, mul_ite, mul_zero]; refine if_congr Iff.rfl ?_ rfl
  have hψU_pos : 0 < nearPsi F N κ' γ' (∏ P ∈ U, P) :=
    (nearPsi_prod_subset (hUS.trans hS)).symm ▸
      Finset.prod_pos fun P hP ↦ nearPsiPrime_pos hL₂ (hS (hUS hP))
  have hSU_pos := Real.rpow_pos_of_pos
    (polyNorm_prod_pos (T := S \ U) (Finset.sdiff_subset.trans hS)) (nearSigma N κ')
  have hU_pos := Real.rpow_pos_of_pos (polyNorm_prod_pos (hUS.trans hS)) (nearSigma N κ')
  rw [sq, Finset.prod_mul_distrib, ← polyNorm_prod_rpow,
    nearPsi_prod_subset hS, ← Finset.prod_sdiff hUS,
    ← nearPsi_prod_subset (Finset.sdiff_subset.trans hS), ← nearPsi_prod_subset (hUS.trans hS),
    show f = (∏ P ∈ S \ U, P) * (∏ P ∈ U, P) from (Finset.prod_sdiff hUS).symm,
    Polynomial.polyNorm_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  field_simp [hψU_pos.ne', hSU_pos.ne', hU_pos.ne']

private lemma nearPsiPrime_mul_polyNorm_half_ge_one {F : Type*} [Field F] [Finite F]
    {N k : ℕ} {κ' γ' : ℝ}
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_ge2 : 2 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hL₃_le_L₂ : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)))
    (hexpL₂ : Real.exp (Real.log (Real.log (N : ℝ))) = Real.log (N : ℝ))
    (hσ_lo : 1 / 2 < nearSigma N κ') (hσ_hi : nearSigma N κ' ≤ 13 / 24)
    (hk_le_K : k ≤ nearKMax N γ') (hK_le_L₂ : (nearKMax N γ' : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hqK_le : ((nearKMax N γ' : ℝ) + 1) * Real.log (Nat.card F) ≤ Real.log (Real.log (N : ℝ)) / 24)
    (hM_L₃ : 48 * Real.log (Nat.card F) / (1 / 8 : ℝ) ^ 4 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    {P : F[X]} (hP : P ∈ nearBlockPrimes F N k) :
    1 ≤ nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (nearSigma N κ' / 2) := by
  obtain ⟨hq, hq0, hlq⟩ := fieldLogPos F
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set σ := nearSigma N κ'; set K := nearKMax N γ'
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁; have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hL₃_pos : 0 < L₃ := Real.log_pos hL₂; have hnorm_pos := polyNorm_pos_of_mem_block hP
  have hnorm_half : (Polynomial.polyNorm P : ℝ) ^ (σ / 2) ≤
      L₁ ^ (1 / 24 : ℝ) * L₁ ^ (σ / 2) * L₂ := by
    have hnorm_le : (Polynomial.polyNorm P : ℝ) ≤ (Nat.card F : ℝ) ^ (K + 1) * (L₁ * L₂) :=
      (polyNorm_nearBlockPrimes_bounds hL₁ hL₂ hP).2.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hq.le (by omega)) (mul_nonneg hL₁_pos.le hL₂_pos.le))
    have hqK : ((Nat.card F : ℝ) ^ (K + 1)) ^ (σ / 2) ≤ L₁ ^ (1 / 24 : ℝ) := by
      refine ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hq.le)
        (by linarith : σ / 2 ≤ 1)).trans_eq (Real.rpow_one _)).trans ?_
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hL₁_pos,
        ← hexpL₂, Real.log_exp]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
    have hL₂_half : L₂ ^ (σ / 2) ≤ L₂ :=
      (Real.rpow_le_rpow_of_exponent_le hL₂.le (by linarith : σ / 2 ≤ 1)).trans_eq (Real.rpow_one _)
    refine (Real.rpow_le_rpow hnorm_pos.le hnorm_le (by linarith)).trans ?_
    rw [Real.mul_rpow (pow_nonneg hq0.le _) (mul_nonneg hL₁_pos.le hL₂_pos.le),
      Real.mul_rpow hL₁_pos.le hL₂_pos.le]
    exact (mul_le_mul hqK (mul_le_mul_of_nonneg_left hL₂_half (Real.rpow_nonneg hL₁_pos.le _))
      (by positivity) (by positivity)).trans_eq (mul_assoc _ _ _).symm
  have hdiff_le : (P.natDegree : ℝ) - Real.logb (Nat.card F) (L₁ * L₂) ≤ 2 * L₂ := by
    have hk' : (k : ℝ) ≤ L₂ := (by exact_mod_cast hk_le_K : (k : ℝ) ≤ K).trans hK_le_L₂
    linarith [(deg_sub_logb_bounds hL₁ hL₂ hP).2]
  have hdiff_pos := deg_sub_logb_pos hL₁ hL₂ hP
  have hL₃_pow : L₃ ^ (1 - σ) ≤ L₂ :=
    ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L₃)
      (by linarith : 1 - σ ≤ 1)).trans_eq (Real.rpow_one _)).trans hL₃_le_L₂
  have hL₁_num : Real.exp (L₂ / 8) ≤ L₁ ^ (1 - σ) / (L₁ ^ (1 / 24 : ℝ) * L₁ ^ (σ / 2)) := by
    rw [← Real.rpow_add hL₁_pos, ← Real.rpow_sub hL₁_pos]
    refine (Real.rpow_le_rpow_of_exponent_le hL₁.le
      (by linarith : (1 / 8 : ℝ) ≤ 1 - σ - (1 / 24 + σ / 2))).trans' ?_
    rw [Real.rpow_def_of_pos hL₁_pos, ← hexpL₂, Real.log_exp]; ring_nf; rfl
  have hexp_bound : 2 * Real.log (Nat.card F) * L₂ ^ 3 ≤ Real.exp (L₂ / 8) := by
    have hpow := pow_mul_exp_neg_le (show (0 : ℝ) < 1 / 8 by norm_num) hL₂_pos 3
    rw [show ((4 : ℕ).factorial : ℝ) = 24 by norm_num] at hpow
    have hL₂_mul : 48 * Real.log (Nat.card F) ≤ (1 / 8 : ℝ) ^ 4 * L₂ := by
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 8 : ℝ) ^ 4)).mp
        (hM_L₃.trans hL₃_le_L₂)]
    rw [← inv_inv (Real.exp (L₂ / 8)), ← Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    calc 2 * Real.log (Nat.card F) * L₂ ^ 3 * Real.exp (-(L₂ / 8))
        = 2 * Real.log (Nat.card F) * (L₂ ^ 3 * Real.exp (-(1 / 8 : ℝ) * L₂)) := by ring_nf
      _ ≤ 2 * Real.log (Nat.card F) * (24 / ((1 / 8 : ℝ) ^ 4 * L₂)) := by gcongr
      _ ≤ 1 := by rw [mul_div_assoc', div_le_one (by positivity)]; linarith
  let C : ℝ := (Polynomial.polyNorm P : ℝ) ^ (σ / 2)
  have hpow : (Polynomial.polyNorm P : ℝ) ^ σ = C * C := by
    dsimp only [C]; rw [← Real.rpow_add hnorm_pos]; congr 1; ring
  have hrew : nearPsiPrime F N κ' P * C = (L₁ ^ (1 - σ) * L₂ ^ σ) /
      (Real.log (Nat.card F) * L₃ ^ (1 - σ) * C *
        ((P.natDegree : ℝ) - Real.logb (Nat.card F) (L₁ * L₂))) := by
    rw [nearPsiPrime_def]; dsimp only [σ] at hpow ⊢; rw [hpow]; dsimp only [C, L₁, L₂, L₃]
    field_simp [hlq.ne', (Real.rpow_pos_of_pos hL₃_pos _).ne',
      (Real.rpow_pos_of_pos hnorm_pos _).ne', hdiff_pos.ne']
  rw [hrew, one_le_div (by positivity)]
  calc Real.log (Nat.card F) * L₃ ^ (1 - σ) * C *
        ((P.natDegree : ℝ) - Real.logb (Nat.card F) (L₁ * L₂))
      ≤ Real.log (Nat.card F) * L₂ * (L₁ ^ (1 / 24 : ℝ) * L₁ ^ (σ / 2) * L₂) * (2 * L₂) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hL₃_pow hlq.le) hnorm_half
          (Real.rpow_nonneg hnorm_pos.le _) (by positivity)) hdiff_le hdiff_pos.le (by positivity)
    _ = (2 * Real.log (Nat.card F) * L₂ ^ 3) * (L₁ ^ (1 / 24 : ℝ) * L₁ ^ (σ / 2)) := by ring
    _ ≤ L₁ ^ (1 - σ) * L₂ ^ σ :=
        ((mul_le_mul_of_nonneg_right (hexp_bound.trans hL₁_num) (by positivity)).trans_eq
          (div_mul_cancel₀ _ (by positivity))).trans (le_mul_of_one_le_right
            (Real.rpow_nonneg hL₁_pos.le _) (Real.one_le_rpow hL₂.le (by linarith)))

private lemma card_factors_le_of_mem_nearResonatorSet {F : Type*} [Field F] [Finite F]
    {N : ℕ} {κ' a' γ' : ℝ} (hκ' : 0 ≤ κ') (ha' : 0 < a')
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_ge2 : 2 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (h2sub : 1 / 2 ≤ 2 - 2 * nearSigma N κ')
    {S : Finset F[X]} (hS : S ⊆ nearPrimes F N γ')
    (hf : (∏ P ∈ S, P) ∈ nearResonatorSet F N κ' a' γ') :
    (S.card : ℝ) ≤ 2 * a' * Real.log (N : ℝ) /
      (Real.log (Nat.card F) * Real.sqrt (Real.log (Real.log (Real.log (N : ℝ))))) := by
  classical
  obtain ⟨_, _, hlq⟩ := fieldLogPos F
  set L₁ := Real.log (N : ℝ); set L₃ := Real.log (Real.log L₁); set K := nearKMax N γ'
  have hS_part : S = (Finset.Icc 1 K).biUnion (fun k ↦ S.filter (· ∈ nearBlockPrimes F N k)) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hPS ↦ let ⟨k, hk, hPk⟩ := mem_nearPrimes_iff.mp (hS hPS); ⟨k, hk, hPS, hPk⟩,
      fun ⟨_, _, hPS, _⟩ ↦ hPS⟩
  have hcard_le : (S.card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 K, ((S.filter (· ∈ nearBlockPrimes F N k)).card : ℝ) := by
    nth_rw 1 [hS_part]; exact_mod_cast Finset.card_biUnion_le
  have hterm : ∀ k ∈ Finset.Icc 1 K, ((S.filter (· ∈ nearBlockPrimes F N k)).card : ℝ) ≤
      (a' * L₁ / (Real.log (Nat.card F) * Real.sqrt L₃)) * ((k : ℝ) ^ 2)⁻¹ := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hfl := (mem_nearResonatorSet_iff.mp hf).2 k hk
    rw [filter_nearBlockPrimes_dvd_prod hk hS] at hfl
    have hle1 : ((S.filter (· ∈ nearBlockPrimes F N k)).card : ℝ) ≤ nearTheta F N κ' a' k :=
      (Nat.cast_le.mpr hfl).trans
        (Nat.floor_le (nearTheta_nonneg (F := F) N k (κ' := κ') ha'.le (by linarith)))
    rw [nearTheta_def, rpow_log_two_sub_two_sigma hL₁ (by linarith) κ'] at hle1
    have hL₃_sqrt : Real.sqrt L₃ ≤ L₃ ^ (2 - 2 * nearSigma N κ') := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) h2sub
    have hexp1 : Real.exp (-2 * κ') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc ((S.filter (· ∈ nearBlockPrimes F N k)).card : ℝ)
        ≤ a' * (L₁ * Real.exp (-2 * κ')) /
            (Real.log (Nat.card F) * (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ')) := hle1
      _ ≤ a' * L₁ / (Real.log (Nat.card F) * (k : ℝ) ^ 2 * Real.sqrt L₃) := by
          gcongr; nlinarith [mul_pos ha' (zero_lt_one.trans hL₁)]
      _ = (a' * L₁ / (Real.log (Nat.card F) * Real.sqrt L₃)) * ((k : ℝ) ^ 2)⁻¹ := by ring
  calc (S.card : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 K, ((S.filter (· ∈ nearBlockPrimes F N k)).card : ℝ) := hcard_le
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          (a' * L₁ / (Real.log (Nat.card F) * Real.sqrt L₃)) * ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ ≤ (a' * L₁ / (Real.log (Nat.card F) * Real.sqrt L₃)) * 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two K) (by positivity)
    _ = 2 * a' * L₁ / (Real.log (Nat.card F) * Real.sqrt L₃) := by ring

private lemma near_small_divisor_factor_bound {F : Type*} [Field F] [Finite F]
    {N : ℕ} {κ' γ' ε : ℝ} (hN_gt1 : (1 : ℝ) < (N : ℝ))
    (hL₂ : 1 < Real.log (Real.log (N : ℝ))) (hσ_lo : 1 / 2 < nearSigma N κ') (hε : 0 < ε)
    {S : Finset F[X]} (hS : S ⊆ nearPrimes F N γ')
    (hP_ge1 : ∀ P ∈ nearPrimes F N γ',
      1 ≤ nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (nearSigma N κ' / 2)) :
    ∑ U ∈ S.powerset.filter
        (fun U ↦ ε * Real.logb (Nat.card F) N ≤ ((∏ P ∈ U, P).natDegree : ℝ)),
      (∏ P ∈ U, nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ nearSigma N κ')⁻¹ ≤
      (N : ℝ) ^ (-(ε / 4)) * (2 : ℝ) ^ S.card := by
  obtain ⟨hq, hq0, _⟩ := fieldLogPos F
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt1; set σ := nearSigma N κ'
  let g : F[X] → ℝ := fun P ↦ (nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (σ / 2))⁻¹
  have hterm_nn : ∀ U ∈ S.powerset, 0 ≤ ∏ P ∈ U, g P := fun U hU ↦ Finset.prod_nonneg fun P hP ↦ by
    have := (nearPsiPrime_pos (κ := κ') hL₂ (hS (Finset.mem_powerset.mp hU hP))).le; dsimp [g]
    positivity
  have hU_pt : ∀ U ∈ S.powerset.filter
      (fun U ↦ ε * Real.logb (Nat.card F) N ≤ ((∏ P ∈ U, P).natDegree : ℝ)),
      (∏ P ∈ U, nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ σ)⁻¹ ≤
      (N : ℝ) ^ (-(ε / 4)) * ∏ P ∈ U, g P := fun U hU ↦ by
    rw [Finset.mem_filter, Finset.mem_powerset] at hU
    have hL_norm : (N : ℝ) ^ ε ≤ (Polynomial.polyNorm (∏ P ∈ U, P) : ℝ) := by
      rw [(monic_prod_of_subset_nearPrimes (hU.1.trans hS)).polyNorm,
        Nat.cast_pow, ← Real.rpow_natCast]
      refine (Real.rpow_le_rpow_of_exponent_le hq.le hU.2).trans_eq' ?_
      rw [mul_comm, Real.rpow_mul hq0.le, Real.rpow_logb hq0 hq.ne' hN_pos]
    have hL_inv : ((Polynomial.polyNorm (∏ P ∈ U, P) : ℝ) ^ (σ / 2))⁻¹ ≤ (N : ℝ) ^ (-(ε / 4)) := by
      rw [Real.rpow_neg hN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
        (((Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by nlinarith)).trans_eq
          (Real.rpow_mul hN_pos.le _ _)).trans
          (Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) hL_norm (by linarith)))
    have hprod_eq : (∏ P ∈ U, nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ σ)⁻¹ =
        ((Polynomial.polyNorm (∏ P ∈ U, P) : ℝ) ^ (σ / 2))⁻¹ * ∏ P ∈ U, g P := by
      rw [polyNorm_prod_rpow, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      have hψ := nearPsiPrime_pos (κ := κ') hL₂ (hS (hU.1 hP))
      have hp := polyNorm_pos_of_mem_nearPrimes (hS (hU.1 hP))
      rw [show (Polynomial.polyNorm P : ℝ) ^ σ = (Polynomial.polyNorm P : ℝ) ^ (σ / 2) *
        (Polynomial.polyNorm P : ℝ) ^ (σ / 2) by rw [← Real.rpow_add hp]; congr 1; ring]
      dsimp only [g]; field_simp [hψ.ne', (Real.rpow_pos_of_pos hp _).ne']
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right hL_inv (hterm_nn U (Finset.mem_powerset.mpr hU.1))
  have hpow2 : ∑ U ∈ S.powerset, ∏ P ∈ U, g P ≤ (2 : ℝ) ^ S.card := by
    rw [← Finset.prod_one_add,
      show (2 : ℝ) ^ S.card = ∏ _P ∈ S, (2 : ℝ) by rw [Finset.prod_const]]
    refine Finset.prod_le_prod₀ (fun P hP ↦ ?_) fun P hP ↦ ?_
    · have hψ := (nearPsiPrime_pos (κ := κ') hL₂ (hS hP)).le; dsimp [g]; positivity
    · have := inv_le_one_of_one_le₀ (hP_ge1 P (hS hP)); dsimp [g]; linarith
  exact (Finset.sum_le_sum hU_pt).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun U hU _ ↦ mul_nonneg (Real.rpow_nonneg hN_pos.le _)
      (hterm_nn U hU)).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg hN_pos.le _))))

/-- **Lemma 5.4 (uniform in $\kappa' \in [\kappa/2, 2\kappa]$)**: negligible contribution of
small-degree divisors $G \mid F$ inside $\mathcal{R}$. -/
theorem sum_small_divisor_le_uniform (F : Type*) [Field F] [Finite F]
    {κ γ' a' ε η : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (ha1 : 1 < a')
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ κ' : ℝ, κ / 2 ≤ κ' → κ' ≤ 2 * κ →
      (∑ H ∈ nearSupport F N γ', nearPsi F N κ' γ' H ^ 2)⁻¹ *
        ∑ f ∈ nearResonatorSet F N κ' a' γ',
          (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ') *
            ∑ g ∈ (Polynomial.monicDivisors f).filter
                (fun g ↦ (g.natDegree : ℝ) ≤ (f.natDegree : ℝ) - ε * Real.logb (Nat.card F) N),
              nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ'
        ≤ η * nearAN F N κ' γ' := by
  obtain ⟨_, _, hlq⟩ := fieldLogPos F
  let M₁ := max (48 * κ) (48 * Real.log (Nat.card F) / (1 / 8 : ℝ) ^ 4)
  let M₃ := max ((16 * a' * Real.log 2 / (Real.log (Nat.card F) * ε)) ^ 2)
    ((8 / ε) * Real.log (max (1 / η) 1))
  obtain ⟨N₀, hN₀⟩ := exists_near_large_N hlq hγ0 hγ1 (show (0 : ℝ) < 1 / 24 by norm_num) M₁ M₃
  refine ⟨N₀, fun N hN κ' hκlo hκhi ↦ ?_⟩
  obtain ⟨hN_gt1, hL₁, hL₂, hL₃_ge2, hL₃_M₁, hL₃_M₃, hexpL₂, hL₃_L₂, hL₂_L₁, hK_L₂, _, hrat2⟩ :=
    hN₀ N hN
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁; have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂
  have hL₃_pos : 0 < L₃ := Real.log_pos hL₂
  have h48 : 48 * κ ≤ L₂ := ((le_max_left _ _).trans hL₃_M₁).trans hL₃_L₂
  have hσ_bds := nearSigma_bounds (κ' := κ') (N := N) (c := 1 / 24) (by linarith) hL₂_pos
    (by dsimp only [L₂, L₁] at h48; linarith)
  have hqK_le : ((nearKMax N γ' : ℝ) + 1) * Real.log (Nat.card F) ≤ L₂ / 24 := by
    have := (div_le_iff₀ hL₂_pos).mp hrat2; linarith
  have hP_ge1 : ∀ P ∈ nearPrimes F N γ',
      1 ≤ nearPsiPrime F N κ' P * (Polynomial.polyNorm P : ℝ) ^ (nearSigma N κ' / 2) :=
    fun P hP ↦ let ⟨_, hk, hPk⟩ := mem_nearPrimes_iff.mp hP
      nearPsiPrime_mul_polyNorm_half_ge_one hL₁ hL₂ hL₃_ge2 hL₃_L₂ hexpL₂ hσ_bds.1
        (by linarith [hσ_bds.2]) (Finset.mem_Icc.mp hk).2 hK_L₂ hqK_le
        ((le_max_right _ _).trans hL₃_M₁) hPk
  have hN_exp_le : Real.exp (-(ε / 8) * L₁) ≤ η := by
    have h1 := (le_div_iff₀' (by positivity : 0 < 8 / ε)).mpr
      (((le_max_right _ _).trans hL₃_M₃).trans (hL₃_L₂.trans hL₂_L₁))
    rw [show L₁ / (8 / ε) = (ε / 8) * L₁ by field_simp [hε.ne']] at h1; rw [neg_mul]
    exact (exp_neg_le_inv_of_log_le (M := 1 / η) (by positivity) h1).trans_eq
      (by rw [one_div, inv_inv])
  have hterm_le : ∀ f ∈ nearResonatorSet F N κ' a' γ',
      (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ') *
        ∑ g ∈ (Polynomial.monicDivisors f).filter
            (fun g ↦ (g.natDegree : ℝ) ≤ (f.natDegree : ℝ) - ε * Real.logb (Nat.card F) N),
          nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ' ≤
      η * nearPsi F N κ' γ' f ^ 2 := fun f hf ↦ by
    obtain ⟨S, hS, rfl⟩ :=
      mem_nearSupport_iff.mp (nearResonatorSet_subset_nearSupport N κ' a' γ' hf)
    rw [near_inner_small_divisor_eq hL₂ hS]
    have hsum_U := near_small_divisor_factor_bound hN_gt1 hL₂ hσ_bds.1 hε hS hP_ge1
    have hcard_S := card_factors_le_of_mem_nearResonatorSet (by linarith) (by linarith)
      hL₁ hL₂ hL₃_ge2 (by linarith [hσ_bds.2]) hS hf
    have h2_le_exp : (2 : ℝ) ^ S.card ≤ Real.exp ((ε / 8) * L₁) := by
      have hsqrt_L₃ : 16 * a' * Real.log 2 / (Real.log (Nat.card F) * ε) ≤ Real.sqrt L₃ :=
        (Real.sqrt_sq (by positivity)).symm.trans_le
          (Real.sqrt_le_sqrt ((le_max_left _ _).trans hL₃_M₃))
      have hcoef : 2 * a' * Real.log 2 / (Real.log (Nat.card F) * Real.sqrt L₃) ≤ ε / 8 := by
        rw [div_le_div_iff₀ (mul_pos hlq (Real.sqrt_pos.mpr hL₃_pos)) (by norm_num)]
        linarith [(div_le_iff₀ (mul_pos hlq hε)).mp hsqrt_L₃]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hcard_S
        (Real.log_pos (by norm_num)).le).trans ((mul_le_mul_of_nonneg_right hcoef
          hL₁_pos.le).trans_eq' (by ring)))
    refine (mul_le_mul_of_nonneg_left (hsum_U.trans ((mul_le_mul_of_nonneg_left h2_le_exp
      (Real.rpow_nonneg (by linarith) _)).trans ?_)) (sq_nonneg _)).trans_eq (mul_comm _ _)
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add,
      show L₁ * -(ε / 4) + ε / 8 * L₁ = -(ε / 8) * L₁ by ring]; exact hN_exp_le
  have hden_pos := sum_nearSupport_psi_sq_pos (F := F) N κ' γ'
  refine ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm_le).trans_eq
    (Finset.mul_sum _ _ _).symm |>.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (nearResonatorSet_subset_nearSupport N κ' a' γ')
        fun _ _ _ ↦ sq_nonneg _) hη.le)) (inv_nonneg.mpr hden_pos.le)).trans_eq ?_).trans
    (le_mul_of_one_le_right hη.le (one_le_nearAN hL₂))
  rw [mul_left_comm, inv_mul_cancel₀ hden_pos.ne', mul_one]

/-- **Lemma 5.4**: negligible contribution of small-degree divisors inside $\mathcal{R}$ at
$\kappa$. -/
theorem sum_small_divisor_le (F : Type*) [Field F] [Finite F]
    {κ γ' a' ε η : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (ha1 : 1 < a')
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∑ H ∈ nearSupport F N γ', nearPsi F N κ γ' H ^ 2)⁻¹ *
        ∑ f ∈ nearResonatorSet F N κ a' γ',
          (nearPsi F N κ γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ) *
            ∑ g ∈ (Polynomial.monicDivisors f).filter
                (fun g ↦ (g.natDegree : ℝ) ≤ (f.natDegree : ℝ) - ε * Real.logb (Nat.card F) N),
              nearPsi F N κ γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ
        ≤ η * nearAN F N κ γ' := by
  obtain ⟨N₀, hN₀⟩ := sum_small_divisor_le_uniform F hκ hγ0 hγ1 ha1 hε hη
  exact ⟨N₀, fun N hN ↦ hN₀ N hN κ (by linarith) (by linarith)⟩

end Lemma54

/-! ### 5. Combined Restricted-Divisor Lower Bound for Section 5.2 -/

section Combined

/-- Combined restricted-divisor lower bound over `nearResonatorSet` (uniform in
$\kappa' \in [\kappa/2, 2\kappa]$) obtained by subtracting Lemmas 5.3 and 5.4 from `nearAN`. -/
theorem near_restricted_sum_lower_uniform (F : Type*) [Field F] [Finite F]
    {κ γ' a' ε η : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (ha1 : 1 < a')
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ κ' : ℝ, κ / 2 ≤ κ' → κ' ≤ 2 * κ →
      (1 - η) * nearAN F N κ' γ' *
          (∑ H ∈ nearResonatorSet F N κ' a' γ', nearPsi F N κ' γ' H ^ 2) ≤
        ∑ f ∈ nearResonatorSet F N κ' a' γ',
          (nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ') *
            ∑ g ∈ (Polynomial.monicDivisors f).filter
                (fun g ↦ (f.natDegree : ℝ) - ε * Real.logb (Nat.card F) N < (g.natDegree : ℝ)),
              nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ' := by
  classical
  obtain ⟨N₁, hN₁⟩ := sum_not_mem_nearResonatorSet_le_uniform F hκ hγ0 hγ1 ha1 (half_pos hη0)
  obtain ⟨N₂, hN₂⟩ := sum_small_divisor_le_uniform F hκ hγ0 hγ1 ha1 hε (half_pos hη0)
  obtain ⟨N₃, hN₃⟩ := exists_large_N 2
  refine ⟨max (max N₁ N₂) N₃, fun N hN κ' hκlo hκhi ↦ ?_⟩
  have hL₂ : 1 < Real.log (Real.log (N : ℝ)) := (hN₃ N ((le_max_right _ _).trans hN)).2.2.1
  have h53 := hN₁ N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) κ' hκlo hκhi
  have h54 := hN₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) κ' hκlo hκhi
  set D_M := ∑ H ∈ nearSupport F N γ', nearPsi F N κ' γ' H ^ 2
  set D_R := ∑ H ∈ nearResonatorSet F N κ' a' γ', nearPsi F N κ' γ' H ^ 2
  have hD_R_le : D_R ≤ D_M := Finset.sum_le_sum_of_subset_of_nonneg
    (nearResonatorSet_subset_nearSupport N κ' a' γ') fun _ _ _ ↦ sq_nonneg _
  have hD_M_pos : 0 < D_M := lt_of_lt_of_le (sum_nearResonatorSet_psi_sq_pos N κ' a' γ') hD_R_le
  have hAN_nn : 0 ≤ nearAN F N κ' γ' := zero_le_one.trans (one_le_nearAN hL₂)
  let w : F[X] → ℝ := fun f ↦ nearPsi F N κ' γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ'
  let t : F[X] → ℝ := fun g ↦ nearPsi F N κ' γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ'
  have hS53 : ∑ f ∈ nearSupport F N γ' \ nearResonatorSet F N κ' a' γ',
      w f * ∑ g ∈ Polynomial.monicDivisors f, t g ≤ (η / 2) * nearAN F N κ' γ' * D_M := by
    have := (inv_mul_le_iff₀ hD_M_pos).mp h53; dsimp [w, t]; linarith
  have hS54 : ∑ f ∈ nearResonatorSet F N κ' a' γ', w f * ∑ g ∈ (Polynomial.monicDivisors f).filter
      (fun g ↦ (g.natDegree : ℝ) ≤ (f.natDegree : ℝ) - ε * Real.logb (Nat.card F) N), t g ≤
      (η / 2) * nearAN F N κ' γ' * D_M := by
    have := (inv_mul_le_iff₀ hD_M_pos).mp h54; dsimp [w, t]; linarith
  have htotal : nearAN F N κ' γ' * D_M =
      (∑ f ∈ nearSupport F N γ' \ nearResonatorSet F N κ' a' γ',
        w f * ∑ g ∈ Polynomial.monicDivisors f, t g) +
      (∑ f ∈ nearResonatorSet F N κ' a' γ', w f * ∑ g ∈ (Polynomial.monicDivisors f).filter
          (fun g ↦ (g.natDegree : ℝ) ≤ (f.natDegree : ℝ) - ε * Real.logb (Nat.card F) N), t g) +
      (∑ f ∈ nearResonatorSet F N κ' a' γ', w f * ∑ g ∈ (Polynomial.monicDivisors f).filter
          (fun g ↦ (f.natDegree : ℝ) - ε * Real.logb (Nat.card F) N < (g.natDegree : ℝ)),
        t g) := by
    dsimp only [w, t]
    rw [nearAN_def, mul_right_comm, inv_mul_cancel₀ hD_M_pos.ne', one_mul,
      ← Finset.sum_sdiff (nearResonatorSet_subset_nearSupport N κ' a' γ'), add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← mul_add]; simp_rw [← not_le]; rw [Finset.sum_filter_add_sum_filter_not]
  exact (mul_le_mul_of_nonneg_left hD_R_le (mul_nonneg (by linarith) hAN_nn)).trans (by linarith)

/-- Combined restricted-divisor lower bound over `nearResonatorSet` at $\kappa$. -/
theorem near_restricted_sum_lower (F : Type*) [Field F] [Finite F]
    {κ γ' a' ε η : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (ha1 : 1 < a')
    (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (1 - η) * nearAN F N κ γ' *
          (∑ H ∈ nearResonatorSet F N κ a' γ', nearPsi F N κ γ' H ^ 2) ≤
        ∑ f ∈ nearResonatorSet F N κ a' γ',
          (nearPsi F N κ γ' f / (Polynomial.polyNorm f : ℝ) ^ nearSigma N κ) *
            ∑ g ∈ (Polynomial.monicDivisors f).filter
                (fun g ↦ (f.natDegree : ℝ) - ε * Real.logb (Nat.card F) N < (g.natDegree : ℝ)),
              nearPsi F N κ γ' g * (Polynomial.polyNorm g : ℝ) ^ nearSigma N κ := by
  obtain ⟨N₀, hN₀⟩ := near_restricted_sum_lower_uniform F hκ hγ0 hγ1 ha1 hε hη0 hη1
  exact ⟨N₀, fun N hN ↦ hN₀ N hN κ (by linarith) (by linarith)⟩

end Combined

end Papers.arxiv_2609_18452
