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

public import Papers.arxiv_2609_18452.GalSumLower

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Papers.arxiv_2609_18452.NearCentralDefs

/-!
# Verbatim Lemma 3.2 (General Interval Parameter $u > 1$)

Formalizes Section 3.1 / Lemma 3.2 of Hossain (`arXiv:2609.18452v3`, `New_version.tex`,
lines 641–713): the general interval resonator `galIntervalResonatorSet F N u c γ` built from
degree intervals $\mathcal{I}_k = \{Q \in \mathcal{M} : i_k < \mathbf{d}(Q) \le i_{k+1}\}$ with
$i_k = \lfloor k \log_q u + \log_q \ln N + \log_q \ln_2 N \rfloor$, proving
$|\mathfrak{R}| \le N$ for every $u > 1$ (in particular $u \in (1, e]$) under $c \gamma \ln u < 1$.
-/

public section

open Polynomial

namespace Papers.arxiv_2609_18452

section SharedHelpers

private lemma monic_irred_eq_of_dvd' {F : Type*} [Field F] {P Q : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hd : P ∣ Q) : P = Q := by
  obtain ⟨c, hc⟩ := hd
  exact (hQi.isUnit_or_isUnit hc).elim (fun h ↦ (hPi.not_isUnit h).elim)
    fun h ↦ Polynomial.eq_of_monic_of_associated hPm hQm ⟨h.unit, by rw [h.unit_spec, ← hc]⟩

private lemma irred_dvd_finset_prod' {F : Type*} [Field F] {ι : Type*} {s : Finset ι}
    {f : ι → F[X]} {P : F[X]} (hP : Irreducible P) (hd : P ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, P ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hP.not_isUnit (isUnit_of_dvd_one (by simpa using hd))).elim
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hd
    rcases hP.prime.dvd_or_dvd hd with h | h
    · exact ⟨a, Finset.mem_insert_self a t, h⟩
    · obtain ⟨i, hi, hPi⟩ := ih h; exact ⟨i, Finset.mem_insert_of_mem hi, hPi⟩

private lemma dvd_prod_monic_irred_iff' {F : Type*} [Field F] {S T : Finset F[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hTS : T ⊆ S) {P : F[X]} (hP : P ∈ S) :
    P ∣ (∏ Q ∈ T, Q) ↔ P ∈ T :=
  ⟨fun hd ↦ by
    obtain ⟨Q, hQT, hPQ⟩ := irred_dvd_finset_prod' (hS P hP).2 hd
    exact (monic_irred_eq_of_dvd' (hS P hP).1 (hS P hP).2 (hS Q (hTS hQT)).1
      (hS Q (hTS hQT)).2 hPQ) ▸ hQT, fun hPT ↦ Finset.dvd_prod_of_mem _ hPT⟩

private lemma prod_injOn_powerset_monic_irred' {F : Type*} [Field F] {S : Finset F[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    Set.InjOn (fun T : Finset F[X] ↦ ∏ P ∈ T, P) (S.powerset : Set (Finset F[X])) := by
  intro T₁ hT₁ T₂ hT₂ heq; dsimp only at heq; rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  ext P
  exact ⟨fun h ↦ (dvd_prod_monic_irred_iff' hS hT₂ (hT₁ h)).mp (heq ▸ Finset.dvd_prod_of_mem _ h),
    fun h ↦ (dvd_prod_monic_irred_iff' hS hT₁ (hT₂ h)).mp (heq.symm ▸ Finset.dvd_prod_of_mem _ h)⟩

private lemma squarefree_mul_irreducible' {F : Type*} [Field F] {P H : F[X]} (hPi : Irreducible P)
    (hHs : Squarefree H) (hndvd : ¬ P ∣ H) : Squarefree (P * H) := fun x hxx ↦ by
  by_cases hPx : P ∣ x
  · exact (hndvd ((mul_dvd_mul_iff_left hPi.ne_zero).mp ((mul_dvd_mul hPx hPx).trans hxx))).elim
  · exact hHs x (((hPi.coprime_iff_not_dvd.mpr hPx).mul_right
      (hPi.coprime_iff_not_dvd.mpr hPx)).symm.dvd_of_dvd_mul_left hxx)

private lemma monic_squarefree_prod_monic_irred' {F : Type*} [Field F] {T : Finset F[X]}
    (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    (∏ P ∈ T, P).Monic ∧ Squarefree (∏ P ∈ T, P) ∧
      ∀ Q : F[X], Q.Monic → Irreducible Q → Q ∣ ∏ P ∈ T, P → Q ∈ T := by
  classical
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun P hP ↦ (hT P hP).1, ?_, fun Q hQm hQi hd ↦ ?_⟩
  · induction T using Finset.induction_on with
    | empty => simp
    | insert P U hPU ih =>
      have hU : ∀ Q ∈ U, Q.Monic ∧ Irreducible Q := fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ)
      have hP := hT P (Finset.mem_insert_self P U)
      rw [Finset.prod_insert hPU]
      refine squarefree_mul_irreducible' hP.2 (ih hU) fun hPd ↦ hPU ?_
      obtain ⟨Q, hQU, hPQ⟩ := irred_dvd_finset_prod' hP.2 hPd
      exact (monic_irred_eq_of_dvd' hP.1 hP.2 (hU Q hQU).1 (hU Q hQU).2 hPQ) ▸ hQU
  · obtain ⟨P, hPT, hQP⟩ := irred_dvd_finset_prod' hQi hd
    exact (monic_irred_eq_of_dvd' hQm hQi (hT P hPT).1 (hT P hPT).2 hQP) ▸ hPT

private lemma pow_le_mul_exp' {n : ℕ} {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (h : ((n + 1 : ℕ).factorial : ℝ) / a ≤ x) : x ^ n ≤ a * Real.exp x := by
  have h1 := Real.pow_div_factorial_le_exp x hx (n + 1)
  have hf : (0 : ℝ) < ((n + 1 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf, pow_succ] at h1; rw [div_le_iff₀ ha] at h
  exact le_of_mul_le_mul_right
    (calc x ^ n * ((n + 1 : ℕ).factorial : ℝ) ≤ x ^ n * (x * a) :=
            mul_le_mul_of_nonneg_left h (pow_nonneg hx n)
      _ = a * (x ^ n * x) := by ring
      _ ≤ a * (Real.exp x * ((n + 1 : ℕ).factorial : ℝ)) := mul_le_mul_of_nonneg_left h1 ha.le
      _ = (a * Real.exp x) * ((n + 1 : ℕ).factorial : ℝ) := by ring) hf

end SharedHelpers

/-! ### 1. Verbatim Lemma 3.2 for General Interval Parameter $u > 1$ (Including $1 < u \le e$) -/

/-- Degree cutoff `i_k = ⌊k log_q u + log_q ln N + log_q ln_2 N⌋` from `New_version.tex`,
Section 3.1 (line 653). -/
@[expose] noncomputable def galIntervalCutoff (F : Type*) (N : ℕ) (u : ℝ) (k : ℕ) : ℕ :=
  Nat.floor ((k : ℝ) * Real.logb (Nat.card F) u + Real.logb (Nat.card F) (Real.log N) +
    Real.logb (Nat.card F) (Real.log (Real.log N)))

/-- Monic irreducible polynomials in interval `I_k = {Q : i_k < deg Q ≤ i_{k+1}}` from
`New_version.tex`, Section 3.1 (line 658). -/
@[expose] noncomputable def galIntervalPrimes (F : Type*) [Field F] [Finite F]
    (N : ℕ) (u : ℝ) (k : ℕ) : Finset F[X] := by
  classical
  exact (Finset.Ioc (galIntervalCutoff F N u k) (galIntervalCutoff F N u (k + 1))).biUnion
    (Polynomial.monicIrreduciblesFinset F)

/-- Block resonator `R_k = {R | N_k : ω(R) ≤ J_k}` for the interval construction of
`New_version.tex`, Section 3.1 (line 696). -/
@[expose] noncomputable def galIntervalBlockSet (F : Type*) [Field F] [Finite F]
    (N : ℕ) (u c : ℝ) (k : ℕ) : Finset F[X] := by
  classical
  exact ((galIntervalPrimes F N u k).powerset.filter (fun T ↦ T.card ≤ galJk N c k)).image
    (fun T ↦ ∏ P ∈ T, P)

/-- Full interval resonator `R = ∏_{1 ≤ k ≤ (ln_2 N)^γ} R_k` from `New_version.tex`,
Section 3.1 (line 703). -/
@[expose] noncomputable def galIntervalResonatorSet (F : Type*) [Field F] [Finite F]
    (N : ℕ) (u c γ : ℝ) : Finset F[X] := by
  classical
  exact ((Finset.Icc 1 (galKMax N γ)).pi (galIntervalBlockSet F N u c)).image
    (fun f ↦ ∏ k ∈ (Finset.Icc 1 (galKMax N γ)).attach, f k.1 k.2)

section VerbatimLemma32

variable {F : Type*} [Field F] [Finite F]

private lemma galIntervalCutoff_mono {N : ℕ} {u : ℝ} (hu : 1 ≤ u) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    galIntervalCutoff F N u k₁ ≤ galIntervalCutoff F N u k₂ := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  have hlogu : 0 ≤ Real.logb (Nat.card F) u := Real.logb_nonneg hq hu
  apply Nat.floor_mono
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_right hk' hlogu]

private lemma mem_galIntervalPrimes_spec {N k : ℕ} {u : ℝ} {P : F[X]}
    (hP : P ∈ galIntervalPrimes F N u k) :
    P.Monic ∧ Irreducible P ∧
      galIntervalCutoff F N u k < P.natDegree ∧
      P.natDegree ≤ galIntervalCutoff F N u (k + 1) := by
  classical
  obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
  obtain ⟨hPm, hPi, hPdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hPd
  obtain ⟨hd1, hd2⟩ := Finset.mem_Ioc.mp hd
  exact ⟨hPm, hPi, hPdeg.symm ▸ hd1, hPdeg.symm ▸ hd2⟩

private lemma disjoint_galIntervalPrimes {N : ℕ} {u : ℝ} (hu : 1 ≤ u)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (galIntervalPrimes F N u k₁) (galIntervalPrimes F N u k₂) := by
  refine Finset.disjoint_left.mpr fun P h1 h2 ↦ ?_
  obtain ⟨_, _, hl1, hr1⟩ := mem_galIntervalPrimes_spec h1
  obtain ⟨_, _, hl2, hr2⟩ := mem_galIntervalPrimes_spec h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono := galIntervalCutoff_mono (F := F) (N := N) hu (by omega : k₁ + 1 ≤ k₂)
    omega
  · have hmono := galIntervalCutoff_mono (F := F) (N := N) hu (by omega : k₂ + 1 ≤ k₁)
    omega

/-- Every polynomial in `galIntervalBlockSet F N u c k` is monic, squarefree, and factors in
`galIntervalPrimes F N u k`. -/
theorem galIntervalBlockSet_monic_squarefree {N k : ℕ} {u c : ℝ} {H : F[X]}
    (hH : H ∈ galIntervalBlockSet F N u c k) :
    H.Monic ∧ Squarefree H ∧
      ∀ P : F[X], P.Monic → Irreducible P → P ∣ H → P ∈ galIntervalPrimes F N u k := by
  classical
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hH
  have hTsub : T ⊆ galIntervalPrimes F N u k := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  obtain ⟨hm, hs, hf⟩ := monic_squarefree_prod_monic_irred' fun _ hP ↦
    let h := mem_galIntervalPrimes_spec (hTsub hP); ⟨h.1, h.2.1⟩
  exact ⟨hm, hs, fun P hPm hPi hd ↦ hTsub (hf P hPm hPi hd)⟩

/-- Exact cardinality of an interval block resonator: `|R_k| = ∑_{r ≤ J_k} C(P_k, r)`. -/
theorem card_galIntervalBlockSet (N : ℕ) (u c : ℝ) (k : ℕ) :
    (galIntervalBlockSet F N u c k).card =
      ∑ r ∈ Finset.range (galJk N c k + 1), (galIntervalPrimes F N u k).card.choose r := by
  classical
  have hinj := (prod_injOn_powerset_monic_irred' (S := galIntervalPrimes F N u k) fun _ hP ↦
    let h := mem_galIntervalPrimes_spec hP; ⟨h.1, h.2.1⟩).mono
    (Finset.coe_subset.mpr (Finset.filter_subset (fun T : Finset F[X] ↦ T.card ≤ galJk N c k) _))
  rw [galIntervalBlockSet, Finset.card_image_of_injOn hinj]
  have hpart : (galIntervalPrimes F N u k).powerset.filter (fun T ↦ T.card ≤ galJk N c k) =
      (Finset.range (galJk N c k + 1)).biUnion
        (fun r ↦ (galIntervalPrimes F N u k).powersetCard r) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨h, hl⟩ ↦ ⟨T.card, by omega, h, rfl⟩, fun ⟨_, hr, h, hc⟩ ↦ ⟨h, by omega⟩⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun r _ ↦ Finset.card_powersetCard r _
  · exact fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

private lemma dvd_prod_galIntervalBlock_iff {N : ℕ} {u c γ : ℝ} (hu : 1 ≤ u)
    {f : ∀ k ∈ Finset.Icc 1 (galKMax N γ), F[X]}
    (hf : f ∈ (Finset.Icc 1 (galKMax N γ)).pi (galIntervalBlockSet F N u c))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (galKMax N γ)) {P : F[X]}
    (hP : P ∈ galIntervalPrimes F N u k) :
    P ∣ (∏ j ∈ (Finset.Icc 1 (galKMax N γ)).attach, f j.1 j.2) ↔ P ∣ f k hk := by
  have hp := mem_galIntervalPrimes_spec hP
  refine ⟨fun hd ↦ ?_, fun hd ↦ hd.trans (Finset.dvd_prod_of_mem
    (fun j : {x // x ∈ Finset.Icc 1 (galKMax N γ)} ↦ f j.1 j.2) (Finset.mem_attach _ ⟨k, hk⟩))⟩
  obtain ⟨⟨j, hj⟩, _, hPj⟩ := irred_dvd_finset_prod' hp.2.1 hd
  have hPmem := (galIntervalBlockSet_monic_squarefree (Finset.mem_pi.mp hf j hj)).2.2 P hp.1
    hp.2.1 hPj
  have hjk : j = k := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_galIntervalPrimes hu hne) hPmem hP
  subst hjk; exact hPj

private lemma prod_galIntervalBlock_injOn (N : ℕ) {u : ℝ} (hu : 1 ≤ u) (c γ : ℝ) :
    Set.InjOn (fun f : ∀ k ∈ Finset.Icc 1 (galKMax N γ), F[X] ↦
        ∏ k ∈ (Finset.Icc 1 (galKMax N γ)).attach, f k.1 k.2)
      (((Finset.Icc 1 (galKMax N γ)).pi (galIntervalBlockSet F N u c) : Set _)) := by
  classical
  intro f₁ hf₁ f₂ hf₂ heq; dsimp only at heq; rw [Finset.mem_coe] at hf₁ hf₂; funext k hk
  have h1 := galIntervalBlockSet_monic_squarefree (Finset.mem_pi.mp hf₁ k hk)
  have h2 := galIntervalBlockSet_monic_squarefree (Finset.mem_pi.mp hf₂ k hk)
  have hS : ∀ P ∈ galIntervalPrimes F N u k, P.Monic ∧ Irreducible P := fun _ hP ↦
    let h := mem_galIntervalPrimes_spec hP; ⟨h.1, h.2.1⟩
  rw [monic_squarefree_eq_prod_filter_dvd hS h1.1 h1.2.1 h1.2.2,
    monic_squarefree_eq_prod_filter_dvd hS h2.1 h2.2.1 h2.2.2]
  congr 1; ext P; simp only [Finset.mem_filter, and_congr_right_iff]; intro hP
  rw [← dvd_prod_galIntervalBlock_iff hu hf₁ hk hP, heq,
    dvd_prod_galIntervalBlock_iff hu hf₂ hk hP]

/-- Every polynomial in `galIntervalResonatorSet F N u c γ` is monic and squarefree when `1 ≤ u`. -/
theorem galIntervalResonatorSet_monic_squarefree (N : ℕ) {u : ℝ} (hu : 1 ≤ u) (c γ : ℝ) :
    ∀ H ∈ galIntervalResonatorSet F N u c γ, H.Monic ∧ Squarefree H := by
  classical
  intro H hH; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hH
  let s := Finset.Icc 1 (galKMax N γ)
  let T : {k // k ∈ s} → Finset F[X] :=
    fun k ↦ (galIntervalPrimes F N u k.1).filter (· ∣ f k.1 k.2)
  have hdisj : (s.attach : Set {x // x ∈ s}).PairwiseDisjoint T := fun a _ b _ hne ↦ by
    have hne' : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    exact (disjoint_galIntervalPrimes hu hne').mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hprod_eq : ∏ k ∈ s.attach, f k.1 k.2 = ∏ P ∈ s.attach.biUnion T, P := by
    rw [Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk := galIntervalBlockSet_monic_squarefree (Finset.mem_pi.mp hf k.1 k.2)
    exact monic_squarefree_eq_prod_filter_dvd
      (fun _ hP ↦ let h := mem_galIntervalPrimes_spec hP; ⟨h.1, h.2.1⟩) hk.1 hk.2.1 hk.2.2
  obtain ⟨hm, hsq, _⟩ := monic_squarefree_prod_monic_irred' (T := s.attach.biUnion T) fun _ hP ↦ by
    obtain ⟨k, _, hPk⟩ := Finset.mem_biUnion.mp hP
    have h := mem_galIntervalPrimes_spec (Finset.mem_filter.mp hPk).1; exact ⟨h.1, h.2.1⟩
  change (∏ k ∈ s.attach, f k.1 k.2).Monic ∧ Squarefree (∏ k ∈ s.attach, f k.1 k.2)
  rw [hprod_eq]; exact ⟨hm, hsq⟩

/-- Exact cardinality factorization `|R| = ∏_{k=1}^K |R_k|` for the general interval resonator
when `1 ≤ u` (matching equation `(\ref{|R|})` of `New_version.tex`). -/
theorem card_galIntervalResonatorSet_eq_prod (N : ℕ) {u : ℝ} (hu : 1 ≤ u) (c γ : ℝ) :
    (galIntervalResonatorSet F N u c γ).card =
      ∏ k ∈ Finset.Icc 1 (galKMax N γ), (galIntervalBlockSet F N u c k).card := by
  classical
  rw [galIntervalResonatorSet, Finset.card_image_of_injOn (prod_galIntervalBlock_injOn N hu c γ),
    Finset.card_pi]

private lemma card_galIntervalPrimes_le {N k : ℕ} {u : ℝ} (hu : 1 < u)
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 2 * Real.log (Nat.card F : ℝ) ≤ Real.log (Real.log N))
    (hL₂_gt1 : 1 < Real.log (Real.log N)) :
    ((galIntervalPrimes F N u k).card : ℝ) ≤
      (2 * (Nat.card F : ℝ) * Real.log (Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1) * u) *
        u ^ k * Real.log (N : ℝ) := by
  classical
  set q : ℝ := (Nat.card F : ℝ)
  have hq : 1 < q := by dsimp [q]; exact_mod_cast Finite.one_lt_card (α := F)
  have hlq : 0 < Real.log q := Real.log_pos hq
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁
  set i₁ := galIntervalCutoff F N u k
  set i₂ := galIntervalCutoff F N u (k + 1)
  have hlogL₁_nn : 0 ≤ Real.logb q L₁ := Real.logb_nonneg hq hL₁.le
  have hlogL₂_nn : 0 ≤ Real.logb q L₂ := Real.logb_nonneg hq hL₂_gt1.le
  have hlogu_nn : 0 ≤ Real.logb q u := Real.logb_nonneg hq hu.le
  have hi₁_low : L₂ / (2 * Real.log q) ≤ (i₁ : ℝ) := by
    have hfl : (k : ℝ) * Real.logb q u + Real.logb q L₁ + Real.logb q L₂ - 1 < (i₁ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hlogL₁_eq : Real.logb q L₁ = L₂ / Real.log q := rfl
    have h1 : 1 ≤ L₂ / (2 * Real.log q) := by
      rw [one_le_div (by positivity)]; exact hL₂
    have hku : 0 ≤ (k : ℝ) * Real.logb q u := mul_nonneg (Nat.cast_nonneg _) hlogu_nn
    linarith [show L₂ / Real.log q = L₂ / (2 * Real.log q) + L₂ / (2 * Real.log q) by ring]
  have hi₁_pos : (0 : ℝ) < (i₁ : ℝ) := lt_of_lt_of_le (by positivity) hi₁_low
  have hqi₂_le : q ^ i₂ ≤ u ^ (k + 1) * L₁ * L₂ := by
    have hfl : (i₂ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.logb q u + Real.logb q L₁ + Real.logb q L₂ :=
      Nat.floor_le (by positivity)
    rw [← Real.rpow_natCast q i₂]
    refine (Real.rpow_le_rpow_of_exponent_le hq.le hfl).trans_eq ?_
    rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith),
      mul_comm ((k + 1 : ℕ) : ℝ), Real.rpow_mul (by linarith),
      Real.rpow_logb (by linarith) hq.ne' (by linarith),
      Real.rpow_natCast, Real.rpow_logb (by linarith) hq.ne' (by linarith),
      Real.rpow_logb (by linarith) hq.ne' (by linarith)]
  have hcard_eq : ((galIntervalPrimes F N u k).card : ℝ) =
      ∑ d ∈ Finset.Ioc i₁ i₂, (Polynomial.monicIrreducibleCount F d : ℝ) := by
    rw [galIntervalPrimes, Finset.card_biUnion
        (fun _ _ _ _ hne ↦ Polynomial.disjoint_monicIrreduciblesFinset hne), Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [Polynomial.card_monicIrreduciblesFinset]
  have hsum_le : ∑ d ∈ Finset.Ioc i₁ i₂, (Polynomial.monicIrreducibleCount F d : ℝ) ≤
      (1 / (i₁ : ℝ)) * ∑ d ∈ Finset.Ioc i₁ i₂, q ^ d := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_gt : i₁ < d := (Finset.mem_Ioc.mp hd).1
    have hd_pos : 0 < d := by omega
    have hcnt : (Polynomial.monicIrreducibleCount F d : ℝ) ≤ q ^ d / (d : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h : (d : ℝ) * (Polynomial.monicIrreducibleCount F d : ℝ) ≤ q ^ d := by
        dsimp [q]; exact_mod_cast Polynomial.mul_monicIrreducibleCount_le_natCard_pow F hd_pos
      linarith
    refine hcnt.trans ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) hi₁_pos (by exact_mod_cast hd_gt.le)
  have hgeom : ∑ d ∈ Finset.Ioc i₁ i₂, q ^ d ≤ q / (q - 1) * q ^ i₂ := by
    calc ∑ d ∈ Finset.Ioc i₁ i₂, q ^ d
        ≤ ∑ d ∈ Finset.range (i₂ + 1), q ^ d := Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd ↦ Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hd).2; omega))
          (fun _ _ _ ↦ by positivity)
      _ = (q ^ (i₂ + 1) - 1) / (q - 1) := geom_sum_eq hq.ne' (i₂ + 1)
      _ ≤ q ^ (i₂ + 1) / (q - 1) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = q / (q - 1) * q ^ i₂ := by rw [pow_succ']; ring
  have hinv_i₁ : 1 / (i₁ : ℝ) ≤ 2 * Real.log q / L₂ := by
    rw [div_le_div_iff₀ hi₁_pos (by linarith)]
    linarith [(div_le_iff₀ (by positivity)).mp hi₁_low]
  rw [hcard_eq]
  calc ∑ d ∈ Finset.Ioc i₁ i₂, (Polynomial.monicIrreducibleCount F d : ℝ)
      ≤ (1 / (i₁ : ℝ)) * (q / (q - 1) * q ^ i₂) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ ≤ (2 * Real.log q / L₂) * (q / (q - 1) * (u ^ (k + 1) * L₁ * L₂)) := by gcongr
    _ = (2 * q * Real.log q / (q - 1) * u) * u ^ k * L₁ := by
        rw [pow_succ]; field_simp [(by linarith : L₂ ≠ 0), (by linarith : q - 1 ≠ 0)]

/-- **Verbatim Lemma 3.2 (`arXiv:2609.18452v3`, `New_version.tex`, Section 3.1, lines 710–713)**:
for every finite field `F` and parameters `u > 1` (in particular `u ∈ (1, e]`), `c > 0`,
`0 < γ < 1` satisfying `c * γ * ln u < 1`, the interval resonator satisfies
`|(galIntervalResonatorSet F N u c γ)| ≤ N` for all sufficiently large `N`. -/
theorem lemma_3_2 (F : Type*) [Field F] [Finite F]
    {u c γ : ℝ} (hu : 1 < u) (hc : 0 < c) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hcg : c * γ * Real.log u < 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (galIntervalResonatorSet F N u c γ).card ≤ N := by
  set q : ℝ := (Nat.card F : ℝ)
  have hq : 1 < q := by dsimp [q]; exact_mod_cast Finite.one_lt_card (α := F)
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hlu : 0 < Real.log u := Real.log_pos hu
  set C₀ : ℝ := max (2 * q * Real.log q / (q - 1) * u) c + 1
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ max (2 * q * Real.log q / (q - 1) * u) c := le_trans hc.le (le_max_right _ _)
    linarith
  set B : ℝ := |Real.log ((C₀ + 1) / c) + 1| + 1
  set E : ℝ := c * Real.log u + c * (12 + 2 * B)
  obtain ⟨N₀, hN₀⟩ := exists_large_N (max (2 * Real.log q) ((E / (1 - c * γ * Real.log u)) ^ 2))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨_, hL₁, hL₂, hL₃, hexpL₃, _, hexpL₁⟩ := hN₀ N hN
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂; set K := galKMax N γ
  have hL₃_ge2 : 2 ≤ L₃ := (le_max_right _ _).trans hL₃
  have hL₃_le : L₃ ≤ L₂ := by have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; linarith
  have hL₂_2lq : 2 * Real.log q ≤ L₂ :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans hL₃)).trans hL₃_le
  have hL₃_M₂ : (E / (1 - c * γ * Real.log u)) ^ 2 ≤ L₃ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hL₃)
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hL₂.le hγ0.le)
  have hK_le : (K : ℝ) ≤ L₂ ^ γ := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  let Θ : ℕ → ℝ := fun k ↦ c * L₁ / ((k : ℝ) ^ 2 * L₃)
  let M : ℕ → ℕ := fun k ↦ Nat.ceil (C₀ * u ^ k * L₁)
  have hΘ_pos : ∀ k ∈ Finset.Icc 1 K, 0 < Θ k := fun k hk ↦ by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    dsimp only [Θ]; positivity
  have hP_le_M : ∀ k ∈ Finset.Icc 1 K, (galIntervalPrimes F N u k).card ≤ M k := fun k _ ↦ by
    refine (Nat.cast_le (α := ℝ)).mp ((card_galIntervalPrimes_le hu hL₁ hL₂_2lq hL₂).trans ?_)
    have hC_ge : 2 * q * Real.log q / (q - 1) * u ≤ C₀ :=
      (le_max_left _ _).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith) k))
      (by linarith)).trans (Nat.le_ceil _)
  have hΘ_le_M : ∀ k ∈ Finset.Icc 1 K, Θ k ≤ (M k : ℝ) := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hΘ_le : Θ k ≤ c * L₁ := by
      dsimp only [Θ]
      exact div_le_self (by positivity)
        (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hk1) |>.trans' (by linarith))
    have hc_le : c ≤ C₀ := (le_max_right _ _).trans (by linarith)
    have hu_ge1 : (1 : ℝ) ≤ u ^ k := one_le_pow₀ hu.le
    have hmul : c * L₁ ≤ C₀ * u ^ k * L₁ := by
      have : c ≤ C₀ * u ^ k := hc_le.trans (le_mul_of_one_le_right hC₀_pos.le hu_ge1)
      exact mul_le_mul_of_nonneg_right this (by linarith)
    exact (hΘ_le.trans hmul).trans (Nat.le_ceil _)
  have hM_up : ∀ k ∈ Finset.Icc 1 K, (M k : ℝ) ≤ (C₀ + 1) * u ^ k * L₁ := fun k _ ↦ by
    have hlt : (M k : ℝ) < C₀ * u ^ k * L₁ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ u ^ k * L₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu.le) hL₁.le
    linarith
  have hcard_exp : ((galIntervalResonatorSet F N u c γ).card : ℝ) ≤
      Real.exp (∑ k ∈ Finset.Icc 1 K, Θ k * (Real.log ((M k : ℝ) / Θ k) + 1)) := by
    have h1 : ((galIntervalResonatorSet F N u c γ).card : ℝ) =
        ∏ k ∈ Finset.Icc 1 K, ∑ r ∈ Finset.range (Nat.floor (Θ k) + 1),
          ((galIntervalPrimes F N u k).card.choose r : ℝ) := by
      rw [card_galIntervalResonatorSet_eq_prod N hu.le c γ, Nat.cast_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [card_galIntervalBlockSet, Nat.cast_sum]; rfl
    rw [h1, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      fun k hk ↦ ?_
    have hmono : ∑ r ∈ Finset.range (Nat.floor (Θ k) + 1),
          ((galIntervalPrimes F N u k).card.choose r : ℝ) ≤
        ∑ r ∈ Finset.range (Nat.floor (Θ k) + 1), ((M k).choose r : ℝ) :=
      Finset.sum_le_sum fun r _ ↦ by exact_mod_cast Nat.choose_le_choose r (hP_le_M k hk)
    exact hmono.trans (sum_choose_le_exp (hΘ_pos k hk) (hΘ_le_M k hk))
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      Θ k * (Real.log ((M k : ℝ) / Θ k) + 1) ≤
        (c * Real.log u * L₁ / L₃) * ((k : ℝ))⁻¹ +
        (c * L₁ / L₃) * (2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2) +
          (Real.log L₃ + B) * ((k : ℝ) ^ 2)⁻¹) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hrat : (M k : ℝ) / Θ k ≤ ((C₀ + 1) / c) * u ^ k * (k : ℝ) ^ 2 * L₃ :=
      (div_le_div_of_nonneg_right (hM_up k hk) (hΘ_pos k hk).le).trans_eq (by
        dsimp only [Θ]; field_simp [hc.ne', (by linarith : L₁ ≠ 0), hk_pos.ne',
          (by linarith : L₃ ≠ 0)])
    have hlog := Real.log_le_log (div_pos (lt_of_lt_of_le (hΘ_pos k hk) (hΘ_le_M k hk))
      (hΘ_pos k hk)) hrat
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (pow_pos hk_pos 2).ne',
      Real.log_mul (by positivity) (pow_pos (by linarith : (0 : ℝ) < u) k).ne',
      Real.log_pow, Real.log_pow] at hlog
    have hB : Real.log ((C₀ + 1) / c) + 1 ≤ B := by
      dsimp only [B]; linarith [le_abs_self (Real.log ((C₀ + 1) / c) + 1)]
    refine (mul_le_mul_of_nonneg_left (by push_cast at hlog; linarith :
      Real.log ((M k : ℝ) / Θ k) + 1 ≤
        (k : ℝ) * Real.log u + 2 * Real.log (k : ℝ) + (Real.log L₃ + B))
      (hΘ_pos k hk).le).trans_eq ?_
    dsimp only [Θ]; field_simp [hk_pos.ne', (by linarith : L₃ ≠ 0)]; ring
  have hinv_sum : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ ≤ γ * L₃ + 1 := by
    have := (Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) hK_le).trans_eq
      (Real.log_rpow (by linarith) γ)
    linarith [sum_Icc_inv_le_log_add_one hK1]
  have hinv_L₃ : L₃⁻¹ ≤ (Real.sqrt L₃)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  have hlog_div : Real.log L₃ / L₃ ≤ 2 / Real.sqrt L₃ :=
    (div_le_div_of_nonneg_right (log_le_two_sqrt (by linarith)) (by linarith)).trans_eq (by
      have := Real.mul_self_sqrt (by linarith : 0 ≤ L₃)
      field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < L₃)).ne', (by linarith : L₃ ≠ 0)]
      nlinarith)
  have hE_le : E / Real.sqrt L₃ ≤ 1 - c * γ * Real.log u := by
    have hgap : 0 < 1 - c * γ * Real.log u := by linarith
    have hE_pos : 0 < E := by dsimp only [E, B]; positivity
    have hsq : E / (1 - c * γ * Real.log u) ≤ Real.sqrt L₃ := by
      rw [← Real.sqrt_sq (div_nonneg hE_pos.le hgap.le)]; exact Real.sqrt_le_sqrt hL₃_M₂
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]; linarith [(div_le_iff₀ hgap).mp hsq]
  have hB_nn : 0 ≤ B := by positivity
  have hsplit : ∑ k ∈ Finset.Icc 1 K, Θ k * (Real.log ((M k : ℝ) / Θ k) + 1) ≤
      L₁ * (c * γ * Real.log u + (c * Real.log u + c * (8 + 2 * B)) * L₃⁻¹ +
        2 * c * (Real.log L₃ / L₃)) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 K, ((c * Real.log u * L₁ / L₃) * ((k : ℝ))⁻¹ +
            (c * L₁ / L₃) * (2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2) +
              (Real.log L₃ + B) * ((k : ℝ) ^ 2)⁻¹)) := Finset.sum_le_sum hterm
      _ = (c * Real.log u * L₁ / L₃) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) +
          (c * L₁ / L₃) * (2 * ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 +
            (Real.log L₃ + B) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (c * Real.log u * L₁ / L₃) * (γ * L₃ + 1) +
          (c * L₁ / L₃) * (8 + 2 * Real.log L₃ + 2 * B) :=
          add_le_add (mul_le_mul_of_nonneg_left hinv_sum (by positivity))
            (mul_le_mul_of_nonneg_left (by
              have := sum_Icc_log_div_sq_le_four K; have := sum_Icc_inv_sq_le_two K
              have : 0 ≤ Real.log L₃ := Real.log_nonneg (by linarith); nlinarith) (by positivity))
      _ = _ := by field_simp [(by linarith : L₃ ≠ 0)]; ring
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, Θ k * (Real.log ((M k : ℝ) / Θ k) + 1) ≤ L₁ := by
    have h1 := mul_le_mul_of_nonneg_left hinv_L₃
      (by positivity : 0 ≤ c * Real.log u + c * (8 + 2 * B))
    have h2 := mul_le_mul_of_nonneg_left hlog_div (by positivity : 0 ≤ 2 * c)
    have h3 : E / Real.sqrt L₃ =
        (c * Real.log u + c * (8 + 2 * B)) * (Real.sqrt L₃)⁻¹ +
          2 * c * (2 / Real.sqrt L₃) := by dsimp only [E]; ring
    exact hsplit.trans
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans_eq (mul_one L₁))
  exact (Nat.cast_le (α := ℝ)).mp ((hcard_exp.trans (Real.exp_le_exp.mpr hsum_le)).trans_eq hexpL₁)

end VerbatimLemma32

end Papers.arxiv_2609_18452
