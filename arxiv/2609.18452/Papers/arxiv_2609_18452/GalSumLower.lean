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

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2609_18452.GalSumMatrix

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Sharp Lower Bound for Squarefree Gál Sums over $\mathbb{F}_q[t]$ (Repaired Section 3)

Formalizes the single-degree block resonator construction ($u = q$), the $u = q$ specialization of
Lemma 3.2 (`card_galResonatorSet_le`, whereas Lemma 3.2 in `New_version.tex` uses $u \in (1, e]$),
the resonator degree bound (`natDegree_le_of_mem_galResonatorSet`), and the sharp repaired
Proposition 3.1 at $\sigma = 1/2$ (`prop31_repaired`, `gammaSupSqf_ge_exp`) with the exact
constant `2` matching `GalSumUpper.lean`, for Section 3 of Hossain
(`arXiv:2609.18452v3`, `New_version.tex`).
-/

public section

open Polynomial

namespace Papers.arxiv_2609_18452

/-! ### 1. Single-Degree Block Resonator Construction and Structural API -/

/-- Base degree $m_0 = \lfloor \log_q(\ln N \ln_2 N) \rfloor$ for the Gál-sum resonator. -/
@[expose] noncomputable def galBaseDeg (F : Type*) (N : ℕ) : ℕ :=
  Nat.floor (Real.logb (Nat.card F) (Real.log N * Real.log (Real.log N)))

/-- Maximum block index $K = \lfloor (\ln_2 N)^\gamma \rfloor$. -/
@[expose] noncomputable def galKMax (N : ℕ) (γ : ℝ) : ℕ :=
  Nat.floor ((Real.log (Real.log N)) ^ γ)

/-- Single-degree prime block $\mathcal{I}_k \cap \mathcal{P} = \mathcal{P}_{m_0 + k + 1}$. -/
@[expose] noncomputable def galBlockPrimes (F : Type*) [Field F] [Finite F] (N k : ℕ) :
    Finset F[X] :=
  Polynomial.monicIrreduciblesFinset F (galBaseDeg F N + k + 1)

/-- Multiplicity cap $J_k = \lfloor c \ln N / (k^2 \ln_3 N) \rfloor$ in block $k$. -/
@[expose] noncomputable def galJk (N : ℕ) (c : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (c * Real.log N / ((k : ℝ) ^ 2 * Real.log (Real.log (Real.log N))))

/-- Block resonator $\mathfrak{R}_k$: products of at most $J_k$ distinct primes from block $k$. -/
@[expose] noncomputable def galBlockSet (F : Type*) [Field F] [Finite F]
    (N : ℕ) (c : ℝ) (k : ℕ) : Finset F[X] := by
  classical
  exact ((galBlockPrimes F N k).powerset.filter (fun T ↦ T.card ≤ galJk N c k)).image
    (fun T ↦ ∏ P ∈ T, P)

/-- Full resonator $\mathfrak{R} = \prod_{k=1}^K \mathfrak{R}_k$ of monic squarefree polynomials. -/
@[expose] noncomputable def galResonatorSet (F : Type*) [Field F] [Finite F]
    (N : ℕ) (c γ : ℝ) : Finset F[X] := by
  classical
  exact ((Finset.Icc 1 (galKMax N γ)).pi (galBlockSet F N c)).image
    (fun f ↦ ∏ k ∈ (Finset.Icc 1 (galKMax N γ)).attach, f k.1 k.2)

/-- Cardinality of the prime block `galBlockPrimes F N k`. -/
theorem card_galBlockPrimes (F : Type*) [Field F] [Finite F] (N k : ℕ) :
    (galBlockPrimes F N k).card = Polynomial.monicIrreducibleCount F (galBaseDeg F N + k + 1) :=
  Polynomial.card_monicIrreduciblesFinset F _

/-- Image characterization of `galBlockSet F N c k`. -/
theorem galBlockSet_eq_image (F : Type*) [Field F] [Finite F] [DecidableEq F[X]]
    (N : ℕ) (c : ℝ) (k : ℕ) :
    galBlockSet F N c k =
      ((galBlockPrimes F N k).powerset.filter (fun T ↦ T.card ≤ galJk N c k)).image
        (fun T ↦ ∏ P ∈ T, P) := by
  unfold galBlockSet; convert rfl

/-- Image characterization of `galResonatorSet F N c γ`. -/
theorem galResonatorSet_eq_image (F : Type*) [Field F] [Finite F] [DecidableEq F[X]]
    (N : ℕ) (c γ : ℝ) :
    galResonatorSet F N c γ =
      ((Finset.Icc 1 (galKMax N γ)).pi (galBlockSet F N c)).image
        (fun f ↦ ∏ k ∈ (Finset.Icc 1 (galKMax N γ)).attach, f k.1 k.2) := by
  unfold galResonatorSet; convert rfl

section StructuralAPI

private lemma monic_irred_eq_of_dvd {F : Type*} [Field F] {P Q : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hd : P ∣ Q) : P = Q := by
  obtain ⟨c, hc⟩ := hd
  exact (hQi.isUnit_or_isUnit hc).elim (fun h ↦ (hPi.not_isUnit h).elim)
    fun h ↦ Polynomial.eq_of_monic_of_associated hPm hQm ⟨h.unit, by rw [h.unit_spec, ← hc]⟩

private lemma irred_dvd_finset_prod {F : Type*} [Field F] {ι : Type*} {s : Finset ι}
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

private lemma dvd_prod_monic_irred_iff {F : Type*} [Field F] {S T : Finset F[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hTS : T ⊆ S) {P : F[X]} (hP : P ∈ S) :
    P ∣ (∏ Q ∈ T, Q) ↔ P ∈ T :=
  ⟨fun hd ↦ by
    obtain ⟨Q, hQT, hPQ⟩ := irred_dvd_finset_prod (hS P hP).2 hd
    exact (monic_irred_eq_of_dvd (hS P hP).1 (hS P hP).2 (hS Q (hTS hQT)).1
      (hS Q (hTS hQT)).2 hPQ) ▸ hQT, fun hPT ↦ Finset.dvd_prod_of_mem _ hPT⟩

private lemma prod_injOn_powerset_monic_irred {F : Type*} [Field F] {S : Finset F[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    Set.InjOn (fun T : Finset F[X] ↦ ∏ P ∈ T, P) (S.powerset : Set (Finset F[X])) := by
  intro T₁ hT₁ T₂ hT₂ heq; dsimp only at heq; rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
  ext P
  exact ⟨fun h ↦ (dvd_prod_monic_irred_iff hS hT₂ (hT₁ h)).mp (heq ▸ Finset.dvd_prod_of_mem _ h),
    fun h ↦ (dvd_prod_monic_irred_iff hS hT₁ (hT₂ h)).mp (heq.symm ▸ Finset.dvd_prod_of_mem _ h)⟩

private lemma squarefree_mul_irreducible {F : Type*} [Field F] {P H : F[X]} (hPi : Irreducible P)
    (hHs : Squarefree H) (hndvd : ¬ P ∣ H) : Squarefree (P * H) := fun x hxx ↦ by
  by_cases hPx : P ∣ x
  · exact (hndvd ((mul_dvd_mul_iff_left hPi.ne_zero).mp ((mul_dvd_mul hPx hPx).trans hxx))).elim
  · exact hHs x (((hPi.coprime_iff_not_dvd.mpr hPx).mul_right
      (hPi.coprime_iff_not_dvd.mpr hPx)).symm.dvd_of_dvd_mul_left hxx)

private lemma monic_squarefree_prod_monic_irred {F : Type*} [Field F] {T : Finset F[X]}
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
      refine squarefree_mul_irreducible hP.2 (ih hU) fun hPd ↦ hPU ?_
      obtain ⟨Q, hQU, hPQ⟩ := irred_dvd_finset_prod hP.2 hPd
      exact (monic_irred_eq_of_dvd hP.1 hP.2 (hU Q hQU).1 (hU Q hQU).2 hPQ) ▸ hQU
  · obtain ⟨P, hPT, hQP⟩ := irred_dvd_finset_prod hQi hd
    exact (monic_irred_eq_of_dvd hQm hQi (hT P hPT).1 (hT P hPT).2 hQP) ▸ hPT

variable {F : Type*} [Field F] [Finite F]

private lemma mem_galBlockPrimes_spec {N k : ℕ} {P : F[X]} (hP : P ∈ galBlockPrimes F N k) :
    P.Monic ∧ Irreducible P :=
  ⟨(Polynomial.mem_monicIrreduciblesFinset.mp hP).1,
    (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.1⟩

/-- Every element of `galBlockSet F N c k` is monic, squarefree, and factors in block `k`. -/
theorem galBlockSet_monic_squarefree {N k : ℕ} {c : ℝ} {H : F[X]}
    (hH : H ∈ galBlockSet F N c k) :
    H.Monic ∧ Squarefree H ∧
      ∀ P : F[X], P.Monic → Irreducible P → P ∣ H → P ∈ galBlockPrimes F N k := by
  classical
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hH
  have hTsub : T ⊆ galBlockPrimes F N k := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  obtain ⟨hm, hs, hf⟩ := monic_squarefree_prod_monic_irred fun _ hP ↦
    mem_galBlockPrimes_spec (hTsub hP)
  exact ⟨hm, hs, fun P hPm hPi hd ↦ hTsub (hf P hPm hPi hd)⟩

/-- `1` belongs to every block resonator `galBlockSet F N c k`. -/
theorem one_mem_galBlockSet (N : ℕ) (c : ℝ) (k : ℕ) : (1 : F[X]) ∈ galBlockSet F N c k := by
  classical
  exact Finset.mem_image.mpr ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩, by simp⟩

/-- Exact cardinality of a single block resonator: `|R_k| = ∑_{r ≤ J_k} C(|P_k|, r)`. -/
theorem card_galBlockSet (N : ℕ) (c : ℝ) (k : ℕ) :
    (galBlockSet F N c k).card =
      ∑ r ∈ Finset.range (galJk N c k + 1), (galBlockPrimes F N k).card.choose r := by
  classical
  have hinj := (prod_injOn_powerset_monic_irred (S := galBlockPrimes F N k) fun _ ↦
    mem_galBlockPrimes_spec).mono
    (Finset.coe_subset.mpr (Finset.filter_subset (fun T : Finset F[X] ↦ T.card ≤ galJk N c k) _))
  rw [galBlockSet, Finset.card_image_of_injOn hinj]
  have hpart : (galBlockPrimes F N k).powerset.filter (fun T ↦ T.card ≤ galJk N c k) =
      (Finset.range (galJk N c k + 1)).biUnion (fun r ↦ (galBlockPrimes F N k).powersetCard r) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨h, hl⟩ ↦ ⟨T.card, by omega, h, rfl⟩, fun ⟨_, hr, h, hc⟩ ↦ ⟨h, by omega⟩⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun r _ ↦ Finset.card_powersetCard r _
  · exact fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

private lemma dvd_prod_galBlock_iff {N : ℕ} {c γ : ℝ}
    {f : ∀ k ∈ Finset.Icc 1 (galKMax N γ), F[X]}
    (hf : f ∈ (Finset.Icc 1 (galKMax N γ)).pi (galBlockSet F N c))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (galKMax N γ)) {P : F[X]} (hP : P ∈ galBlockPrimes F N k) :
    P ∣ (∏ j ∈ (Finset.Icc 1 (galKMax N γ)).attach, f j.1 j.2) ↔ P ∣ f k hk := by
  have hp := Polynomial.mem_monicIrreduciblesFinset.mp hP
  refine ⟨fun hd ↦ ?_, fun hd ↦ hd.trans (Finset.dvd_prod_of_mem
    (fun j : {x // x ∈ Finset.Icc 1 (galKMax N γ)} ↦ f j.1 j.2) (Finset.mem_attach _ ⟨k, hk⟩))⟩
  obtain ⟨⟨j, hj⟩, _, hPj⟩ := irred_dvd_finset_prod hp.2.1 hd
  have hdeg := (Polynomial.mem_monicIrreduciblesFinset.mp
    ((galBlockSet_monic_squarefree (Finset.mem_pi.mp hf j hj)).2.2 P hp.1 hp.2.1 hPj)).2.2
  have hjk : j = k := by omega
  subst hjk; exact hPj

private lemma prod_galBlock_injOn (N : ℕ) (c γ : ℝ) :
    Set.InjOn (fun f : ∀ k ∈ Finset.Icc 1 (galKMax N γ), F[X] ↦
        ∏ k ∈ (Finset.Icc 1 (galKMax N γ)).attach, f k.1 k.2)
      (((Finset.Icc 1 (galKMax N γ)).pi (galBlockSet F N c) : Set _)) := by
  classical
  intro f₁ hf₁ f₂ hf₂ heq; dsimp only at heq; rw [Finset.mem_coe] at hf₁ hf₂; funext k hk
  have h1 := galBlockSet_monic_squarefree (Finset.mem_pi.mp hf₁ k hk)
  have h2 := galBlockSet_monic_squarefree (Finset.mem_pi.mp hf₂ k hk)
  have hS : ∀ P ∈ galBlockPrimes F N k, P.Monic ∧ Irreducible P := fun _ ↦ mem_galBlockPrimes_spec
  rw [monic_squarefree_eq_prod_filter_dvd hS h1.1 h1.2.1 h1.2.2,
    monic_squarefree_eq_prod_filter_dvd hS h2.1 h2.2.1 h2.2.2]
  congr 1; ext P; simp only [Finset.mem_filter, and_congr_right_iff]; intro hP
  rw [← dvd_prod_galBlock_iff hf₁ hk hP, heq, dvd_prod_galBlock_iff hf₂ hk hP]

private lemma prod_galBlock_monic_squarefree [DecidableEq F[X]] {N : ℕ} {c γ : ℝ}
    {f : ∀ k ∈ Finset.Icc 1 (galKMax N γ), F[X]}
    (hf : f ∈ (Finset.Icc 1 (galKMax N γ)).pi (galBlockSet F N c)) :
    (∏ k ∈ (Finset.Icc 1 (galKMax N γ)).attach, f k.1 k.2).Monic ∧
      Squarefree (∏ k ∈ (Finset.Icc 1 (galKMax N γ)).attach, f k.1 k.2) ∧
      ∀ P : F[X], P.Monic → Irreducible P →
        P ∣ (∏ k ∈ (Finset.Icc 1 (galKMax N γ)).attach, f k.1 k.2) →
        P ∈ (Finset.Icc 1 (galKMax N γ)).biUnion (galBlockPrimes F N) := by
  classical
  let s := Finset.Icc 1 (galKMax N γ)
  let T : {k // k ∈ s} → Finset F[X] := fun k ↦ (galBlockPrimes F N k.1).filter (· ∣ f k.1 k.2)
  have hdisj : (s.attach : Set {x // x ∈ s}).PairwiseDisjoint T := fun a _ b _ hne ↦ by
    have hne' : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    exact (Polynomial.disjoint_monicIrreduciblesFinset (by omega)).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hprod_eq : ∏ k ∈ s.attach, f k.1 k.2 = ∏ P ∈ s.attach.biUnion T, P := by
    rw [Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk := galBlockSet_monic_squarefree (Finset.mem_pi.mp hf k.1 k.2)
    exact monic_squarefree_eq_prod_filter_dvd (fun _ ↦ mem_galBlockPrimes_spec) hk.1 hk.2.1 hk.2.2
  have hUsub : s.attach.biUnion T ⊆ s.biUnion (galBlockPrimes F N) := fun P hP ↦ by
    obtain ⟨k, _, hPk⟩ := Finset.mem_biUnion.mp hP
    exact Finset.mem_biUnion.mpr ⟨k.1, k.2, (Finset.mem_filter.mp hPk).1⟩
  obtain ⟨hm, hsq, hfac⟩ := monic_squarefree_prod_monic_irred fun _ hP ↦ by
    obtain ⟨_, _, hPk⟩ := Finset.mem_biUnion.mp (hUsub hP); exact mem_galBlockPrimes_spec hPk
  change (∏ k ∈ s.attach, f k.1 k.2).Monic ∧ Squarefree (∏ k ∈ s.attach, f k.1 k.2) ∧ _
  rw [hprod_eq]; exact ⟨hm, hsq, fun P hPm hPi hd ↦ hUsub (hfac P hPm hPi hd)⟩

/-- `1` belongs to `galResonatorSet F N c γ`. -/
theorem one_mem_galResonatorSet (N : ℕ) (c γ : ℝ) : (1 : F[X]) ∈ galResonatorSet F N c γ := by
  classical
  exact Finset.mem_image.mpr ⟨fun _ _ ↦ 1,
    Finset.mem_pi.mpr fun k _ ↦ one_mem_galBlockSet N c k, by simp⟩

/-- Every polynomial in `galResonatorSet F N c γ` is monic and squarefree. -/
theorem galResonatorSet_monic_squarefree (N : ℕ) (c γ : ℝ) :
    ∀ H ∈ galResonatorSet F N c γ, H.Monic ∧ Squarefree H := by
  classical
  intro H hH; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hH
  exact ⟨(prod_galBlock_monic_squarefree hf).1, (prod_galBlock_monic_squarefree hf).2.1⟩

/-- Exact cardinality factorization `|R| = ∏_{k=1}^K |R_k|`. -/
theorem card_galResonatorSet_eq_prod (N : ℕ) (c γ : ℝ) :
    (galResonatorSet F N c γ).card =
      ∏ k ∈ Finset.Icc 1 (galKMax N γ), (galBlockSet F N c k).card := by
  classical
  rw [galResonatorSet, Finset.card_image_of_injOn (prod_galBlock_injOn N c γ), Finset.card_pi]

/-- Exact multiplicative factorization `galSum R = ∏_{k=1}^K galSum R_k`. -/
theorem galSum_galResonatorSet_eq_prod (N : ℕ) (c γ : ℝ) :
    galSum (galResonatorSet F N c γ) =
      ∏ k ∈ Finset.Icc 1 (galKMax N γ), galSum (galBlockSet F N c k) := by
  classical
  let s := Finset.Icc 1 (galKMax N γ)
  have hS : ∀ P ∈ s.biUnion (galBlockPrimes F N), P.Monic ∧ Irreducible P := fun _ hP ↦ by
    obtain ⟨_, _, hPk⟩ := Finset.mem_biUnion.mp hP; exact mem_galBlockPrimes_spec hPk
  have hdisj : (s : Set ℕ).PairwiseDisjoint (galBlockPrimes F N) := fun _ _ _ _ hne ↦
    Polynomial.disjoint_monicIrreduciblesFinset (by omega)
  let Φ : (∀ k ∈ s, F[X]) → F[X] := fun f ↦ ∏ k ∈ s.attach, f k.1 k.2
  let w : F[X] → F[X] → ℝ := fun A B ↦
    Real.sqrt ((Polynomial.polyNorm (gcd A B) : ℝ) / (Polynomial.polyNorm (lcm A B) : ℝ))
  have hker : ∀ f ∈ s.pi (galBlockSet F N c), ∀ g ∈ s.pi (galBlockSet F N c),
      w (Φ f) (Φ g) = ∏ k ∈ s.attach, w (f k.1 k.2) (g k.1 k.2) := fun f hf g hg ↦ by
    have hfm := prod_galBlock_monic_squarefree hf; have hgm := prod_galBlock_monic_squarefree hg
    dsimp only [w]
    rw [sqrt_polyNorm_gcd_div_lcm_eq_prod hS hfm.1 hfm.2.1 hfm.2.2 hgm.1 hgm.2.1 hgm.2.2,
      Finset.prod_biUnion hdisj, ← Finset.prod_attach]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hfk := galBlockSet_monic_squarefree (Finset.mem_pi.mp hf k.1 k.2)
    have hgk := galBlockSet_monic_squarefree (Finset.mem_pi.mp hg k.1 k.2)
    rw [sqrt_polyNorm_gcd_div_lcm_eq_prod (fun _ ↦ mem_galBlockPrimes_spec)
      hfk.1 hfk.2.1 hfk.2.2 hgk.1 hgk.2.1 hgk.2.2]
    exact Finset.prod_congr rfl fun P hP ↦ by
      rw [dvd_prod_galBlock_iff hf k.2 hP, dvd_prod_galBlock_iff hg k.2 hP]
  rw [galSum_def, galResonatorSet, Finset.sum_image (prod_galBlock_injOn N c γ)]
  have hlhs : ∑ f ∈ s.pi (galBlockSet F N c), ∑ B ∈ (s.pi (galBlockSet F N c)).image Φ, w (Φ f) B =
      ∑ f ∈ s.pi (galBlockSet F N c), ∑ g ∈ s.pi (galBlockSet F N c),
        ∏ k ∈ s.attach, w (f k.1 k.2) (g k.1 k.2) := Finset.sum_congr rfl fun f hf ↦ by
    rw [Finset.sum_image (prod_galBlock_injOn N c γ)]
    exact Finset.sum_congr rfl fun g hg ↦ hker f hf g hg
  rw [show (∑ f ∈ s.pi (galBlockSet F N c),
      ∑ B ∈ (s.pi (galBlockSet F N c)).image Φ, w (Φ f) B) = _ from hlhs]; symm
  calc ∏ k ∈ s, galSum (galBlockSet F N c k)
    _ = ∏ k ∈ s, ∑ A ∈ galBlockSet F N c k, ∑ B ∈ galBlockSet F N c k, w A B :=
        Finset.prod_congr rfl fun k _ ↦ galSum_def (galBlockSet F N c k)
    _ = ∑ f ∈ s.pi (galBlockSet F N c),
          ∏ k ∈ s.attach, ∑ B ∈ galBlockSet F N c k.1, w (f k.1 k.2) B :=
        Finset.prod_sum s (galBlockSet F N c) (fun _ A ↦ ∑ B ∈ galBlockSet F N c _, w A B)
    _ = ∑ f ∈ s.pi (galBlockSet F N c), ∑ g ∈ s.pi (galBlockSet F N c),
          ∏ k ∈ s.attach, w (f k.1 k.2) (g k.1 k.2) := Finset.sum_congr rfl fun f _ ↦ by
        have hstep : ∏ k ∈ s.attach, ∑ B ∈ galBlockSet F N c k.1, w (f k.1 k.2) B =
            ∏ k ∈ s, ∑ B ∈ galBlockSet F N c k, if hk : k ∈ s then w (f k hk) B else 0 := by
          rw [← Finset.prod_attach s fun k ↦
            ∑ B ∈ galBlockSet F N c k, if hk : k ∈ s then w (f k hk) B else 0]
          exact Finset.prod_congr rfl fun k _ ↦ by simp [k.2]
        rw [hstep, Finset.prod_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun k _ ↦ by simp [k.2]

end StructuralAPI

/-! ### 2. Lemma 3.2 (`|R| ≤ N`) and Resonator Degree Bound -/

section Lemma32AndDegree

private lemma pow_le_mul_exp {n : ℕ} {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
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

private lemma gal_qm_ge {F : Type*} [Field F] [Finite F] {N k : ℕ}
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ))) :
    Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤
      (Nat.card F : ℝ) ^ (galBaseDeg F N + k + 1) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  set x : ℝ := Real.logb (Nat.card F) (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))
  have hlt : x < (galBaseDeg F N : ℝ) + 1 := Nat.lt_floor_add_one x
  calc Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) = (Nat.card F : ℝ) ^ x :=
        (Real.rpow_logb (by linarith) hq.ne' (by nlinarith)).symm
    _ ≤ (Nat.card F : ℝ) ^ ((galBaseDeg F N + k + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hq.le (by push_cast; linarith)
    _ = (Nat.card F : ℝ) ^ (galBaseDeg F N + k + 1) := Real.rpow_natCast _ _

private lemma galBaseDeg_add_le {F : Type*} [Field F] [Finite F] {N k K : ℕ}
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_le : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)))
    (hK_le : (K : ℝ) ≤ Real.log (Real.log (N : ℝ))) (hk : k ≤ K) :
    ((galBaseDeg F N + k + 1 : ℕ) : ℝ) ≤
      (2 / Real.log (Nat.card F) + 2) * Real.log (Real.log (N : ℝ)) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  have hfl : (galBaseDeg F N : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) / Real.log (Nat.card F) :=
    (Nat.floor_le (Real.logb_pos hq (by nlinarith)).le).trans (by
      dsimp only [Real.logb]; rw [Real.log_mul (by linarith) (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) hlq.le)
  have hk_r : (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    (by exact_mod_cast hk : (k : ℝ) ≤ (K : ℝ)).trans hK_le
  push_cast
  linarith [show (2 / Real.log (Nat.card F) + 2) * Real.log (Real.log (N : ℝ)) =
    2 * Real.log (Real.log (N : ℝ)) / Real.log (Nat.card F) + 2 * Real.log (Real.log (N : ℝ))
    by ring]

private lemma galBlockPrimes_card_lower {F : Type*} [Field F] [Finite F] {N k K : ℕ}
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_le : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)))
    (hK_le : (K : ℝ) ≤ Real.log (Real.log (N : ℝ))) (hk : k ≤ K) :
    Real.log (N : ℝ) / (4 / Real.log (Nat.card F) + 4) ≤ ((galBlockPrimes F N k).card : ℝ) := by
  have hlq : 0 < Real.log (Nat.card F) :=
    Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := F))
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set m := galBaseDeg F N + k + 1
  have hM_low : (Nat.card F : ℝ) ^ m / (2 * (m : ℝ)) ≤ ((galBlockPrimes F N k).card : ℝ) := by
    rw [galBlockPrimes, Polynomial.card_monicIrreduciblesFinset, div_le_iff₀ (by positivity)]
    have : (Nat.card F : ℝ) ^ m ≤ 2 * (m : ℝ) * (Polynomial.monicIrreducibleCount F m : ℝ) := by
      exact_mod_cast Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount F (by omega)
    linarith
  have h1 : L₁ * L₂ / (2 * ((2 / Real.log (Nat.card F) + 2) * L₂)) ≤
      (Nat.card F : ℝ) ^ m / (2 * (m : ℝ)) :=
    div_le_div₀ (by positivity) (gal_qm_ge hL₁ hL₂) (by positivity)
      (by have := galBaseDeg_add_le (F := F) hL₁ hL₂ hL₃_le hK_le hk; linarith)
  have h2 : L₁ * L₂ / (2 * ((2 / Real.log (Nat.card F) + 2) * L₂)) =
      L₁ / (4 / Real.log (Nat.card F) + 4) := by field_simp [(by linarith : L₂ ≠ 0), hlq.ne']; ring
  linarith

private lemma card_galBlockPrimes_le {F : Type*} [Field F] [Finite F] {N k : ℕ}
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ))) :
    ((galBlockPrimes F N k).card : ℝ) ≤
      Real.log (Nat.card F) * (Nat.card F : ℝ) ^ (k + 1) * Real.log (N : ℝ) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Finite.one_lt_card (α := F)
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set m := galBaseDeg F N + k + 1
  have hlq := Real.log_pos hq; set x := Real.logb (Nat.card F) (L₁ * L₂)
  have hqx := Real.rpow_logb (by linarith : (0 : ℝ) < _) hq.ne' (by nlinarith : 0 < L₁ * L₂)
  have hfl : (galBaseDeg F N : ℝ) ≤ x := Nat.floor_le (Real.logb_pos hq (by nlinarith)).le
  have hlt : x < (galBaseDeg F N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hqm : (Nat.card F : ℝ) ^ m ≤ (Nat.card F : ℝ) ^ (k + 1) * (L₁ * L₂) := by
    rw [← Real.rpow_natCast, ← hqx, ← Real.rpow_natCast _ (k + 1), ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by simp only [m]; push_cast; linarith)
  have hm_gt : L₂ / Real.log (Nat.card F) < (m : ℝ) := by
    have := Real.log_pos hL₂; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hx_gt : L₂ / Real.log (Nat.card F) < x := by
      dsimp only [x, Real.logb]; rw [Real.log_mul (by linarith) (by linarith)]
      exact div_lt_div_of_pos_right (by linarith) hlq
    simp only [m]; push_cast; linarith
  have hle : ((galBlockPrimes F N k).card : ℝ) ≤ (Nat.card F : ℝ) ^ m / m :=
    card_galBlockPrimes F N k ▸ Polynomial.monicIrreducibleCount_le_div (by omega)
  exact (hle.trans (div_le_div₀ (by positivity) hqm (div_pos (by linarith) hlq) hm_gt.le)).trans_eq
    (by field_simp [hlq.ne', (by linarith : L₂ ≠ 0)])

private lemma galBlock_log_term_le {F : Type*} [Field F] [Finite F] {N k : ℕ} {c : ℝ}
    (hc : 0 < c) (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃ : 2 ≤ Real.log (Real.log (Real.log (N : ℝ)))) (hk : 1 ≤ k)
    (hΘM : c * Real.log (N : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log (Real.log (N : ℝ)))) ≤
      ((galBlockPrimes F N k).card : ℝ)) :
    (c * Real.log (N : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log (Real.log (N : ℝ))))) *
        (Real.log (((galBlockPrimes F N k).card : ℝ) /
          (c * Real.log (N : ℝ) / ((k : ℝ) ^ 2 * Real.log (Real.log (Real.log (N : ℝ)))))) + 1) ≤
      (c * Real.log (Nat.card F) * Real.log (N : ℝ) / Real.log (Real.log (Real.log (N : ℝ)))) *
        ((k : ℝ))⁻¹ +
      (c * Real.log (N : ℝ) / Real.log (Real.log (Real.log (N : ℝ)))) *
        (2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2) +
          (Real.log (Real.log (Real.log (Real.log (N : ℝ)))) +
            (|Real.log (Real.log (Nat.card F) * (Nat.card F : ℝ) / c) + 1| + 1)) *
            ((k : ℝ) ^ 2)⁻¹) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set L₁ := Real.log (N : ℝ); set L₃ := Real.log (Real.log L₁)
  set Θ := c * L₁ / ((k : ℝ) ^ 2 * L₃)
  set B := |Real.log (Real.log (Nat.card F) * (Nat.card F : ℝ) / c) + 1| + 1
  have hΘ_pos : 0 < Θ := by positivity
  have hrat : ((galBlockPrimes F N k).card : ℝ) / Θ ≤
      (Real.log (Nat.card F) * (Nat.card F : ℝ) / c) * (Nat.card F : ℝ) ^ k * (k : ℝ) ^ 2 * L₃ :=
    (div_le_div_of_nonneg_right (card_galBlockPrimes_le (F := F) hL₁ hL₂) hΘ_pos.le).trans_eq
      (by dsimp only [Θ, L₁]; rw [pow_succ]
          field_simp [hc.ne', (by linarith : Real.log (N : ℝ) ≠ 0), hk_pos.ne',
            (by linarith : L₃ ≠ 0)])
  have hlog := Real.log_le_log (div_pos (lt_of_lt_of_le hΘ_pos hΘM) hΘ_pos) hrat
  rw [Real.log_mul (by positivity) (by linarith),
    Real.log_mul (by positivity) (pow_pos hk_pos 2).ne',
    Real.log_mul (by positivity) (pow_pos (by linarith : (0 : ℝ) < Nat.card F) k).ne',
    Real.log_pow, Real.log_pow] at hlog
  have hB : Real.log (Real.log (Nat.card F) * (Nat.card F : ℝ) / c) + 1 ≤ B :=
    by dsimp only [B]; linarith [le_abs_self (Real.log (Real.log (Nat.card F) *
      (Nat.card F : ℝ) / c) + 1)]
  refine (mul_le_mul_of_nonneg_left (by push_cast at hlog; linarith :
    Real.log (((galBlockPrimes F N k).card : ℝ) / Θ) + 1 ≤
      (k : ℝ) * Real.log (Nat.card F) + 2 * Real.log (k : ℝ) + (Real.log L₃ + B))
    hΘ_pos.le).trans_eq ?_
  dsimp only [Θ]; field_simp [hk_pos.ne', (by linarith : L₃ ≠ 0)]; ring

/-- **Lemma 3.2**: for `0 < c`, `0 < γ < 1`, and `c * γ * ln q < 1`, the single-degree block
resonator satisfies `(galResonatorSet F N c γ).card ≤ N` for all sufficiently large `N`. -/
theorem card_galResonatorSet_le (F : Type*) [Field F] [Finite F]
    {c γ : ℝ} (hc : 0 < c) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hcg : c * γ * Real.log (Nat.card F) < 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (galResonatorSet F N c γ).card ≤ N := by
  have hlq : 0 < Real.log (Nat.card F) :=
    Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := F))
  let B : ℝ := |Real.log (Real.log (Nat.card F) * (Nat.card F : ℝ) / c) + 1| + 1
  let E : ℝ := c * Real.log (Nat.card F) + c * (12 + 2 * B)
  obtain ⟨N₀, hN₀⟩ := exists_large_N (max (c * (4 / Real.log (Nat.card F) + 4))
    ((E / (1 - c * γ * Real.log (Nat.card F))) ^ 2))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨_, hL₁, hL₂, hL₃, hexpL₃, _, hexpL₁⟩ := hN₀ N hN
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂; set K := galKMax N γ
  have hL₃_M₁ : c * (4 / Real.log (Nat.card F) + 4) ≤ L₃ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hL₃)
  have hL₃_M₂ : (E / (1 - c * γ * Real.log (Nat.card F))) ^ 2 ≤ L₃ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hL₃)
  have hL₃_ge2 : 2 ≤ L₃ := (le_max_right _ _).trans hL₃
  have hL₃_le : L₃ ≤ L₂ := by have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; linarith
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hL₂.le hγ0.le)
  have hK_le : (K : ℝ) ≤ L₂ ^ γ := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hK_le_L₂ : (K : ℝ) ≤ L₂ :=
    hK_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL₂.le hγ1.le)
  let Θ : ℕ → ℝ := fun k ↦ c * L₁ / ((k : ℝ) ^ 2 * L₃)
  have hΘ_pos : ∀ k ∈ Finset.Icc 1 K, 0 < Θ k := fun k hk ↦ by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    dsimp only [Θ]; positivity
  have hΘ_le_M : ∀ k ∈ Finset.Icc 1 K, Θ k ≤ ((galBlockPrimes F N k).card : ℝ) := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hΘ_up : Θ k ≤ c * L₁ / L₃ :=
      div_le_div_of_nonneg_left (by positivity) (by linarith)
        (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hk1))
    have hcmp : c * L₁ / L₃ ≤ L₁ / (4 / Real.log (Nat.card F) + 4) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hL₃_M₁ (by linarith : 0 ≤ L₁)]
    exact (hΘ_up.trans hcmp).trans
      (galBlockPrimes_card_lower hL₁ hL₂ hL₃_le hK_le_L₂ (Finset.mem_Icc.mp hk).2)
  have hcard_exp : ((galResonatorSet F N c γ).card : ℝ) ≤
      Real.exp (∑ k ∈ Finset.Icc 1 K,
        Θ k * (Real.log (((galBlockPrimes F N k).card : ℝ) / Θ k) + 1)) := by
    have h1 : ((galResonatorSet F N c γ).card : ℝ) =
        ∏ k ∈ Finset.Icc 1 K, ∑ r ∈ Finset.range (Nat.floor (Θ k) + 1),
          ((galBlockPrimes F N k).card.choose r : ℝ) := by
      rw [card_galResonatorSet_eq_prod, Nat.cast_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [card_galBlockSet, Nat.cast_sum]; rfl
    rw [h1, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      fun k hk ↦ sum_choose_le_exp (hΘ_pos k hk) (hΘ_le_M k hk)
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
  have hE_le : E / Real.sqrt L₃ ≤ 1 - c * γ * Real.log (Nat.card F) := by
    have hgap : 0 < 1 - c * γ * Real.log (Nat.card F) := by linarith
    have hE_pos : 0 < E := by dsimp only [E, B]; positivity
    have hsq : E / (1 - c * γ * Real.log (Nat.card F)) ≤ Real.sqrt L₃ := by
      rw [← Real.sqrt_sq (div_nonneg hE_pos.le hgap.le)]; exact Real.sqrt_le_sqrt hL₃_M₂
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]; linarith [(div_le_iff₀ hgap).mp hsq]
  have hB_nn : 0 ≤ B := by positivity
  have hsplit : ∑ k ∈ Finset.Icc 1 K,
        Θ k * (Real.log (((galBlockPrimes F N k).card : ℝ) / Θ k) + 1) ≤
      L₁ * (c * γ * Real.log (Nat.card F) +
        (c * Real.log (Nat.card F) + c * (8 + 2 * B)) * L₃⁻¹ + 2 * c * (Real.log L₃ / L₃)) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 K, ((c * Real.log (Nat.card F) * L₁ / L₃) * ((k : ℝ))⁻¹ +
            (c * L₁ / L₃) * (2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2) +
              (Real.log L₃ + B) * ((k : ℝ) ^ 2)⁻¹)) :=
          Finset.sum_le_sum fun k hk ↦
            galBlock_log_term_le hc hL₁ hL₂ hL₃_ge2 (Finset.mem_Icc.mp hk).1 (hΘ_le_M k hk)
      _ = (c * Real.log (Nat.card F) * L₁ / L₃) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) +
          (c * L₁ / L₃) * (2 * ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 +
            (Real.log L₃ + B) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (c * Real.log (Nat.card F) * L₁ / L₃) * (γ * L₃ + 1) +
          (c * L₁ / L₃) * (8 + 2 * Real.log L₃ + 2 * B) :=
          add_le_add (mul_le_mul_of_nonneg_left hinv_sum (by positivity))
            (mul_le_mul_of_nonneg_left (by
              have := sum_Icc_log_div_sq_le_four K; have := sum_Icc_inv_sq_le_two K
              have : 0 ≤ Real.log L₃ := Real.log_nonneg (by linarith); nlinarith) (by positivity))
      _ = _ := by field_simp [(by linarith : L₃ ≠ 0)]; ring
  have hsum_le : ∑ k ∈ Finset.Icc 1 K,
      Θ k * (Real.log (((galBlockPrimes F N k).card : ℝ) / Θ k) + 1) ≤ L₁ := by
    have h1 := mul_le_mul_of_nonneg_left hinv_L₃
      (by positivity : 0 ≤ c * Real.log (Nat.card F) + c * (8 + 2 * B))
    have h2 := mul_le_mul_of_nonneg_left hlog_div (by positivity : 0 ≤ 2 * c)
    have h3 : E / Real.sqrt L₃ =
        (c * Real.log (Nat.card F) + c * (8 + 2 * B)) * (Real.sqrt L₃)⁻¹ +
          2 * c * (2 / Real.sqrt L₃) := by dsimp only [E]; ring
    exact hsplit.trans
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans_eq (mul_one L₁))
  exact (Nat.cast_le (α := ℝ)).mp ((hcard_exp.trans (Real.exp_le_exp.mpr hsum_le)).trans_eq hexpL₁)

/-- **Degree bound on `galResonatorSet`**: every `H ∈ galResonatorSet F N c γ` satisfies
`H.natDegree ≤ C * ln N * ln_2 N` and every irreducible factor `P` of `H` has
`P.natDegree ≤ galBaseDeg F N + galKMax N γ + 1`. -/
theorem natDegree_le_of_mem_galResonatorSet (F : Type*) [Field F] [Finite F]
    {c γ : ℝ} (hc : 0 < c) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H ∈ galResonatorSet F N c γ,
      (H.natDegree : ℝ) ≤ C * Real.log N * Real.log (Real.log N) ∧
        ∀ P : F[X], Irreducible P → P ∣ H → P.natDegree ≤ galBaseDeg F N + galKMax N γ + 1 := by
  classical
  have hlq : 0 < Real.log (Nat.card F) :=
    Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := F))
  obtain ⟨N₀, hN₀⟩ := exists_large_N 2
  refine ⟨2 * c * (2 / Real.log (Nat.card F) + 2), by positivity, N₀, fun N hN H hH ↦ ?_⟩
  obtain ⟨_, hL₁, hL₂, hL₃, hexpL₃, _, _⟩ := hN₀ N hN
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂; set K := galKMax N γ
  have hL₃_ge2 : 2 ≤ L₃ := (le_max_right _ _).trans hL₃
  have hL₃_le : L₃ ≤ L₂ := by have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; linarith
  have hK_le : (K : ℝ) ≤ L₂ := (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hL₂.le hγ1.le)
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hH
  constructor
  · rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦
        (galBlockSet_monic_squarefree (Finset.mem_pi.mp hf k.1 k.2)).1, Nat.cast_sum]
    have hbd : ∀ k : {x // x ∈ Finset.Icc 1 K}, ((f k.1 k.2).natDegree : ℝ) ≤
        (c * L₁ / (k.1 : ℝ) ^ 2) * ((2 / Real.log (Nat.card F) + 2) * L₂) := fun k ↦ by
      obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp (Finset.mem_pi.mp hf k.1 k.2)
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hTd : (f k.1 k.2).natDegree = T.card * (galBaseDeg F N + k.1 + 1) := by
        rw [← hTeq, Polynomial.natDegree_prod_of_monic _ _ fun P hP ↦
            (Polynomial.mem_monicIrreduciblesFinset.mp (hT.1 hP)).1,
          Finset.sum_congr rfl fun P hP ↦ (Polynomial.mem_monicIrreduciblesFinset.mp (hT.1 hP)).2.2,
          Finset.sum_const, smul_eq_mul]
      have hk1 : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp k.2).1
      have hcard_le : (T.card : ℝ) ≤ c * L₁ / (k.1 : ℝ) ^ 2 :=
        ((by exact_mod_cast hT.2 : (T.card : ℝ) ≤ (galJk N c k.1 : ℝ)).trans
          (Nat.floor_le (by positivity))).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_mul_of_one_le_right (sq_nonneg _) (by linarith)))
      rw [hTd, Nat.cast_mul]
      exact mul_le_mul hcard_le
        (galBaseDeg_add_le hL₁ hL₂ hL₃_le hK_le (Finset.mem_Icc.mp k.2).2)
        (Nat.cast_nonneg _) (by positivity)
    calc ∑ k ∈ (Finset.Icc 1 K).attach, ((f k.1 k.2).natDegree : ℝ)
      _ ≤ ∑ k ∈ (Finset.Icc 1 K).attach,
            (c * L₁ / (k.1 : ℝ) ^ 2) * ((2 / Real.log (Nat.card F) + 2) * L₂) :=
          Finset.sum_le_sum fun k _ ↦ hbd k
      _ = (c * L₁ * ((2 / Real.log (Nat.card F) + 2) * L₂)) *
            ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_attach (Finset.Icc 1 K) fun k ↦
            (c * L₁ / (k : ℝ) ^ 2) * ((2 / Real.log (Nat.card F) + 2) * L₂), Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (c * L₁ * ((2 / Real.log (Nat.card F) + 2) * L₂)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two K) (by positivity)
      _ = 2 * c * (2 / Real.log (Nat.card F) + 2) * L₁ * L₂ := by ring
  · intro P hPi hPd
    have hmem := (prod_galBlock_monic_squarefree hf).2.2 (normalize P)
      (Polynomial.monic_normalize hPi.ne_zero) ((normalize_associated P).irreducible_iff.mpr hPi)
      ((normalize_associated P).dvd_iff_dvd_left.mpr hPd)
    obtain ⟨k, hk, hPk⟩ := Finset.mem_biUnion.mp hmem
    rw [Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated (normalize_associated P).symm),
      (Polynomial.mem_monicIrreduciblesFinset.mp hPk).2.2]
    have := (Finset.mem_Icc.mp hk).2; omega

end Lemma32AndDegree

/-! ### 3. Combinatorial Single-Block Lower Bound and Stirling Estimate -/

section SingleBlockLower

private lemma sum_choose_le_two_mul_choose {P m : ℕ} (hm : 3 * m ≤ P + 1) :
    ∑ r ∈ Finset.range (m + 1), P.choose r ≤ 2 * P.choose m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]; have hih := ih (by omega)
    have hrec := Nat.choose_succ_right_eq P k
    have h2 := Nat.mul_le_mul_left (P.choose k) (by omega : 2 * (k + 1) ≤ P - k)
    have : 2 * P.choose k ≤ P.choose (k + 1) := by nlinarith
    omega

private lemma choose_mul_pow_le_choose_sub {P J j : ℕ} (hjJ : j ≤ J) :
    P.choose J * (J - j) ^ j ≤ P.choose (J - j) * P ^ j := by
  have haux : ∀ t ≤ j, P.choose J * (J - j) ^ t ≤ P.choose (J - t) * P ^ t := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ s ih =>
      set r := J - (s + 1); have hr1 : r + 1 = J - s := by omega
      have hstep : P.choose (r + 1) * (J - j) ≤ P.choose r * P := by
        have hrec := Nat.choose_succ_right_eq P r
        have h1 := Nat.mul_le_mul_left (P.choose (r + 1)) (by omega : J - j ≤ r + 1)
        have h2 := Nat.mul_le_mul_left (P.choose r) (Nat.sub_le P r); linarith
      rw [pow_succ, pow_succ, ← mul_assoc]
      calc P.choose J * (J - j) ^ s * (J - j)
        _ ≤ P.choose (J - s) * P ^ s * (J - j) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = (P.choose (r + 1) * (J - j)) * P ^ s := by rw [hr1]; ring
        _ ≤ (P.choose r * P) * P ^ s := Nat.mul_le_mul_right _ hstep
        _ = P.choose (J - (s + 1)) * (P ^ s * P) := by ring
  exact haux j le_rfl

private lemma sub_pow_le_factorial_mul_choose (M j : ℕ) :
    (M - j) ^ j ≤ j.factorial * M.choose j := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.descFactorial_succ]
    calc (M - (k + 1)) ^ k * (M - (k + 1))
      _ ≤ (M - k) ^ k * (M - k) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) k) (by omega)
      _ ≤ M.descFactorial k * (M - k) := Nat.mul_le_mul_right _ ih
      _ = (M - k) * M.descFactorial k := mul_comm _ _

private lemma factorial_le_stirling {j : ℕ} (hj : 1 ≤ j) :
    (j.factorial : ℝ) ≤ (j : ℝ) * Real.exp 1 * ((j : ℝ) / Real.exp 1) ^ j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have h1_le : (1 : ℝ) ≤ Real.log ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1)) := by
      rw [Real.log_pow, Real.log_div hk1_pos.ne' hk_pos.ne']
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      have hmul := mul_le_mul_of_nonneg_left (show 1 / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) by linarith) hk1_pos.le
      rwa [mul_one_div_cancel hk1_pos.ne'] at hmul
    have hexp_le : Real.exp 1 ≤ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) :=
      (Real.exp_le_exp.mpr h1_le).trans_eq (Real.exp_log (pow_pos (div_pos hk1_pos hk_pos) _))
    rw [div_pow, le_div_iff₀ (pow_pos hk_pos _)] at hexp_le
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)
      _ ≤ ((k + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ = ((k + 1 : ℕ) : ℝ) * ((Real.exp 1 * (k : ℝ) ^ (k + 1)) / (Real.exp 1) ^ k) := by
          rw [div_pow, pow_succ]; field_simp [he_pos.ne']
      _ ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) ^ (k + 1) / (Real.exp 1) ^ k) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ) * Real.exp 1 * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
          rw [div_pow, pow_succ (Real.exp 1)]; field_simp [he_pos.ne']

private lemma galSum_galBlockSet_lower {F : Type*} [Field F] [Finite F]
    {N k j : ℕ} {c : ℝ} (hj : j ≤ galJk N c k) (hJP : galJk N c k ≤ (galBlockPrimes F N k).card) :
    ((galBlockPrimes F N k).card.choose (galJk N c k - j) : ℝ) *
        ((((galBlockPrimes F N k).card - galJk N c k).choose j : ℝ) ^ 2) *
        (((Nat.card F : ℝ) ^ (galBaseDeg F N + k + 1))⁻¹ ^ j) ≤
      galSum (galBlockSet F N c k) := by
  classical
  set S := galBlockPrimes F N k; set P := S.card; set J := galJk N c k
  set m := galBaseDeg F N + k + 1; set F_J := S.powerset.filter (fun T ↦ T.card ≤ J)
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun _ ↦ mem_galBlockPrimes_spec
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Nat.card_pos (α := F)
  have hprod_inj : Set.InjOn (fun T : Finset F[X] ↦ ∏ p ∈ T, p) (F_J : Set (Finset F[X])) :=
    (prod_injOn_powerset_monic_irred hS).mono
      (Finset.coe_subset.mpr (Finset.filter_subset (fun T : Finset F[X] ↦ T.card ≤ J) _))
  let Ω := (S.powersetCard (J - j)).sigma fun D ↦
    ((S \ D).powersetCard j).sigma fun E₁ ↦ ((S \ D) \ E₁).powersetCard j
  let ψ : (Σ _ : Finset F[X], Σ _ : Finset F[X], Finset F[X]) → Finset F[X] × Finset F[X] :=
    fun x ↦ (x.1 ∪ x.2.1, x.1 ∪ x.2.2)
  have hψ_mem : ∀ x ∈ Ω, ψ x ∈ F_J ×ˢ F_J := by
    rintro ⟨D, E₁, E₂⟩ hx; simp only [Ω, Finset.mem_sigma, Finset.mem_powersetCard] at hx
    obtain ⟨⟨hDS, hDc⟩, ⟨hE₁, hE₁c⟩, ⟨hE₂, hE₂c⟩⟩ := hx
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hDS (hE₁.trans Finset.sdiff_subset)), ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hDS (hE₂.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))), ?_⟩⟩
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hE₁), hDc, hE₁c]; omega
    · rw [Finset.card_union_of_disjoint
        (Finset.disjoint_sdiff.mono_right (hE₂.trans Finset.sdiff_subset)), hDc, hE₂c]; omega
  have hψ_inj : Set.InjOn ψ (Ω : Set _) := by
    rintro ⟨D, E₁, E₂⟩ hx ⟨D', E₁', E₂'⟩ hx' heq
    simp only [Finset.mem_coe, Ω, Finset.mem_sigma, Finset.mem_powersetCard] at hx hx'
    have h1 : D ∪ E₁ = D' ∪ E₁' := congrArg Prod.fst heq
    have h2 : D ∪ E₂ = D' ∪ E₂' := congrArg Prod.snd heq
    have hD : D = D' := by
      ext p; have := Finset.ext_iff.mp h1 p; have := Finset.ext_iff.mp h2 p
      have := fun (h : p ∈ E₁) ↦
        Finset.disjoint_left.mp (Finset.disjoint_sdiff.mono_right hx.2.2.1) h
      have := fun (h : p ∈ E₁') ↦
        Finset.disjoint_left.mp (Finset.disjoint_sdiff.mono_right hx'.2.2.1) h
      simp only [Finset.mem_union] at *; tauto
    subst hD
    have hE₁ : E₁ = E₁' := by
      ext p; have := Finset.ext_iff.mp h1 p
      have := fun (h : p ∈ E₁) ↦
        Finset.disjoint_right.mp (Finset.disjoint_sdiff.mono_right hx.2.1.1) h
      have := fun (h : p ∈ E₁') ↦
        Finset.disjoint_right.mp (Finset.disjoint_sdiff.mono_right hx'.2.1.1) h
      simp only [Finset.mem_union] at *; tauto
    have hE₂ : E₂ = E₂' := by
      ext p; have := Finset.ext_iff.mp h2 p
      have := fun (h : p ∈ E₂) ↦ Finset.disjoint_right.mp
        (Finset.disjoint_sdiff.mono_right (hx.2.2.1.trans Finset.sdiff_subset)) h
      have := fun (h : p ∈ E₂') ↦ Finset.disjoint_right.mp
        (Finset.disjoint_sdiff.mono_right (hx'.2.2.1.trans Finset.sdiff_subset)) h
      simp only [Finset.mem_union] at *; tauto
    subst hE₁; subst hE₂; rfl
  let K : Finset F[X] × Finset F[X] → ℝ := fun p ↦
    Real.sqrt ((Polynomial.polyNorm (gcd (∏ q ∈ p.1, q) (∏ q ∈ p.2, q)) : ℝ) /
      (Polynomial.polyNorm (lcm (∏ q ∈ p.1, q) (∏ q ∈ p.2, q)) : ℝ))
  have hK_eval : ∀ x ∈ Ω, K (ψ x) = ((Nat.card F : ℝ) ^ m)⁻¹ ^ j := by
    rintro ⟨D, E₁, E₂⟩ hx; simp only [Ω, Finset.mem_sigma, Finset.mem_powersetCard] at hx
    obtain ⟨⟨hDS, _⟩, ⟨hE₁, hE₁c⟩, ⟨hE₂, hE₂c⟩⟩ := hx
    have hT₁ : D ∪ E₁ ⊆ S := Finset.union_subset hDS (hE₁.trans Finset.sdiff_subset)
    have hT₂ : D ∪ E₂ ⊆ S :=
      Finset.union_subset hDS (hE₂.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
    have h1 := monic_squarefree_prod_monic_irred fun p hp ↦ hS p (hT₁ hp)
    have h2 := monic_squarefree_prod_monic_irred fun p hp ↦ hS p (hT₂ hp)
    have hE₁₂ : Disjoint E₁ E₂ := Finset.disjoint_sdiff.mono_right hE₂
    have hfilt : S.filter (fun p ↦ ¬(p ∣ ∏ q ∈ D ∪ E₁, q ↔ p ∣ ∏ q ∈ D ∪ E₂, q)) = E₁ ∪ E₂ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      by_cases hpS : p ∈ S
      · rw [dvd_prod_monic_irred_iff hS hT₁ hpS, dvd_prod_monic_irred_iff hS hT₂ hpS,
          Finset.mem_union, Finset.mem_union]
        have := fun (h : p ∈ E₁) ↦ Finset.disjoint_right.mp (Finset.disjoint_sdiff.mono_right hE₁) h
        have := fun (h : p ∈ E₂) ↦ Finset.disjoint_right.mp
          (Finset.disjoint_sdiff.mono_right (hE₂.trans Finset.sdiff_subset)) h
        have := fun (h : p ∈ E₁) ↦ Finset.disjoint_left.mp hE₁₂ h; tauto
      · exact ⟨fun h ↦ (hpS h.1).elim, fun h ↦ (hpS (h.elim (fun h₁ ↦ Finset.sdiff_subset (hE₁ h₁))
          fun h₂ ↦ Finset.sdiff_subset (Finset.sdiff_subset (hE₂ h₂)))).elim⟩
    dsimp only [K, ψ]
    rw [sqrt_polyNorm_gcd_div_lcm_eq_prod hS h1.1 h1.2.1 (fun p hm hi hd ↦ hT₁ (h1.2.2 p hm hi hd))
      h2.1 h2.2.1 (fun p hm hi hd ↦ hT₂ (h2.2.2 p hm hi hd)),
      show (∏ p ∈ S, if (p ∣ ∏ q ∈ D ∪ E₁, q ↔ p ∣ ∏ q ∈ D ∪ E₂, q) then (1 : ℝ) else
          (Polynomial.polyNorm p : ℝ) ^ (-(1 / 2 : ℝ))) =
        ∏ p ∈ S.filter (fun p ↦ ¬(p ∣ ∏ q ∈ D ∪ E₁, q ↔ p ∣ ∏ q ∈ D ∪ E₂, q)),
          (Polynomial.polyNorm p : ℝ) ^ (-(1 / 2 : ℝ)) by
        rw [Finset.prod_filter]; exact Finset.prod_congr rfl fun _ _ ↦ by split_ifs <;> simp_all,
      hfilt, Finset.prod_congr rfl fun p hp ↦ by
        have hpm := Polynomial.mem_monicIrreduciblesFinset.mp
          ((Finset.union_subset (hE₁.trans Finset.sdiff_subset)
            (hE₂.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))) hp)
        rw [hpm.1.polyNorm, hpm.2.2, Nat.cast_pow],
      Finset.prod_const, Finset.card_union_of_disjoint hE₁₂, hE₁c, hE₂c,
      show j + j = 2 * j by omega, pow_mul, ← Real.rpow_natCast (((Nat.card F : ℝ) ^ m) ^ _),
      ← Real.rpow_mul (pow_nonneg hq_pos.le m), show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hΩ_card : P.choose (J - j) * ((P - J).choose j) ^ 2 ≤ Ω.card := by
    have hinner : ∀ D ∈ S.powersetCard (J - j),
        (((S \ D).powersetCard j).sigma fun E₁ ↦ ((S \ D) \ E₁).powersetCard j).card =
          (P - (J - j)).choose j * (P - J).choose j := fun D hD ↦ by
      rw [Finset.mem_powersetCard] at hD
      have hSD : (S \ D).card = P - (J - j) := by rw [Finset.card_sdiff_of_subset hD.1, hD.2]
      have hsub : ∀ E₁ ∈ (S \ D).powersetCard j,
          (((S \ D) \ E₁).powersetCard j).card = (P - J).choose j := fun E₁ hE₁ ↦ by
        rw [Finset.mem_powersetCard] at hE₁
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hE₁.1, hSD, hE₁.2]
        exact congrArg (fun n ↦ n.choose j) (by omega : P - (J - j) - j = P - J)
      rw [Finset.card_sigma, Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_powersetCard,
        hSD, smul_eq_mul]
    rw [Finset.card_sigma, Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      smul_eq_mul, sq, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.choose_le_choose j (by omega : P - J ≤ P - (J - j))))
  rw [show galSum (galBlockSet F N c k) = ∑ p ∈ F_J ×ˢ F_J, K p by
    rw [galSum_def, galBlockSet, Finset.sum_image hprod_inj, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image hprod_inj]
  calc (P.choose (J - j) : ℝ) * (((P - J).choose j : ℝ) ^ 2) * (((Nat.card F : ℝ) ^ m)⁻¹ ^ j)
    _ ≤ (Ω.card : ℝ) * (((Nat.card F : ℝ) ^ m)⁻¹ ^ j) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΩ_card) (by positivity)
    _ = ∑ p ∈ Ω.image ψ, K p := by
        rw [Finset.sum_image hψ_inj, Finset.sum_congr rfl hK_eval, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ F_J ×ˢ F_J, K p := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hψ_mem) fun _ _ _ ↦ Real.sqrt_nonneg _

private lemma galSum_galBlockSet_ratio_lower {F : Type*} [Field F] [Finite F]
    {N k j : ℕ} {c : ℝ} (hj1 : 1 ≤ j) (hjJ : j ≤ galJk N c k)
    (h3J : 3 * galJk N c k ≤ (galBlockPrimes F N k).card) :
    (1 / (2 * ((j : ℝ) * Real.exp 1) ^ 2)) *
        ((((galJk N c k - j : ℕ) : ℝ) * Real.exp 1 ^ 2 *
          (((galBlockPrimes F N k).card - galJk N c k - j : ℕ) : ℝ) ^ 2) /
          (((galBlockPrimes F N k).card : ℝ) * (j : ℝ) ^ 2 *
            (Nat.card F : ℝ) ^ (galBaseDeg F N + k + 1))) ^ j ≤
      galSum (galBlockSet F N c k) / ((galBlockSet F N c k).card : ℝ) := by
  set P := (galBlockPrimes F N k).card; set J := galJk N c k; set m := galBaseDeg F N + k + 1
  have hJP : J ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Nat.card_pos (α := F)
  have hcard_pos : (0 : ℝ) < ((galBlockSet F N c k).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, one_mem_galBlockSet N c k⟩
  have hcard_le : ((galBlockSet F N c k).card : ℝ) ≤ 2 * (P.choose J : ℝ) := by
    rw [card_galBlockSet]; exact_mod_cast sum_choose_le_two_mul_choose (by omega : 3 * J ≤ P + 1)
  have hC_pos : (0 : ℝ) < (P.choose J : ℝ) := by exact_mod_cast Nat.choose_pos hJP
  have hrat1 : (((J - j : ℕ) : ℝ) / (P : ℝ)) ^ j ≤ (P.choose (J - j) : ℝ) / (P.choose J : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hP_pos j) hC_pos, mul_comm]
    exact_mod_cast choose_mul_pow_le_choose_sub hjJ
  have hrat2 : (Real.exp 1 * (((P - J - j : ℕ) : ℝ) / (j : ℝ))) ^ j / ((j : ℝ) * Real.exp 1) ≤
      ((P - J).choose j : ℝ) := by
    have hnat : (((P - J - j : ℕ) : ℝ)) ^ j ≤ (j.factorial : ℝ) * ((P - J).choose j : ℝ) := by
      exact_mod_cast sub_pow_le_factorial_mul_choose (P - J) j
    have hmul := hnat.trans (mul_le_mul_of_nonneg_right (factorial_le_stirling hj1)
      (Nat.cast_nonneg _))
    rw [div_le_iff₀ (mul_pos hj_pos he_pos),
      show (Real.exp 1 * (((P - J - j : ℕ) : ℝ) / (j : ℝ))) ^ j =
        (((P - J - j : ℕ) : ℝ)) ^ j / ((j : ℝ) / Real.exp 1) ^ j by
        rw [div_pow, mul_pow, div_pow]; field_simp [hj_pos.ne', he_pos.ne'],
      div_le_iff₀ (pow_pos (div_pos hj_pos he_pos) j)]
    linarith [show ((P - J).choose j : ℝ) * ((j : ℝ) * Real.exp 1) * ((j : ℝ) / Real.exp 1) ^ j =
      ((j : ℝ) * Real.exp 1 * ((j : ℝ) / Real.exp 1) ^ j) * ((P - J).choose j : ℝ) by ring]
  have hdiv : (1 / 2 : ℝ) * ((P.choose (J - j) : ℝ) / (P.choose J : ℝ)) *
        (((P - J).choose j : ℝ) ^ 2) * (((Nat.card F : ℝ) ^ m)⁻¹ ^ j) ≤
      galSum (galBlockSet F N c k) / ((galBlockSet F N c k).card : ℝ) := by
    rw [show (1 / 2 : ℝ) * ((P.choose (J - j) : ℝ) / (P.choose J : ℝ)) *
          (((P - J).choose j : ℝ) ^ 2) * (((Nat.card F : ℝ) ^ m)⁻¹ ^ j) =
        (P.choose (J - j) : ℝ) * (((P - J).choose j : ℝ) ^ 2) *
          (((Nat.card F : ℝ) ^ m)⁻¹ ^ j) / (2 * (P.choose J : ℝ)) by ring]
    exact (div_le_div_of_nonneg_left (by positivity) hcard_pos hcard_le).trans
      (div_le_div_of_nonneg_right (galSum_galBlockSet_lower hjJ hJP) hcard_pos.le)
  refine (le_of_eq ?_).trans ((by gcongr :
      (1 / 2 : ℝ) * ((((J - j : ℕ) : ℝ) / (P : ℝ)) ^ j) *
          ((Real.exp 1 * (((P - J - j : ℕ) : ℝ) / (j : ℝ))) ^ j / ((j : ℝ) * Real.exp 1)) ^ 2 *
          (((Nat.card F : ℝ) ^ m)⁻¹ ^ j) ≤
        (1 / 2 : ℝ) * ((P.choose (J - j) : ℝ) / (P.choose J : ℝ)) *
          (((P - J).choose j : ℝ) ^ 2) * (((Nat.card F : ℝ) ^ m)⁻¹ ^ j)).trans hdiv)
  simp only [div_pow, mul_pow, inv_pow, ← pow_mul]; rw [show j * 2 = 2 * j by ring]
  field_simp [hP_pos.ne', hj_pos.ne', he_pos.ne', (pow_pos hq_pos m).ne']

end SingleBlockLower

/-! ### 4. Sharp Lower Bound on `galSum (galResonatorSet F N c γ)` -/

section SharpResonatorLower

private lemma exp_neg_ten_mul_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    Real.exp (-10 * δ) ≤ (1 - δ) ^ 5 := by
  have h1m : 0 < 1 - δ := by linarith
  have hlog : Real.log ((1 - δ)⁻¹) ≤ 2 * δ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m)
    have h2 : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by field_simp [h1m.ne']; ring
    have h3 : δ / (1 - δ) ≤ 2 * δ := (div_le_iff₀ h1m).mpr (by nlinarith)
    linarith
  rw [Real.log_inv] at hlog
  exact (Real.exp_le_exp.mpr (by rw [Real.log_pow]; push_cast; linarith)).trans_eq
    (Real.exp_log (pow_pos h1m 5))

private lemma block_prime_density_lower {F : Type*} [Field F] [Finite F] {N k K : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20) (hL₁ : 1 < Real.log (N : ℝ))
    (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hexpL₃ : Real.exp (Real.log (Real.log (Real.log (N : ℝ)))) = Real.log (Real.log (N : ℝ)))
    (hexpL₂ : Real.exp (Real.log (Real.log (N : ℝ))) = Real.log (N : ℝ))
    (h12 : 12 / δ ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (h6 : 6 * Real.log (Nat.card F) / δ ^ 2 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hK_le : (K : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ (1 - δ)) (hk : k ≤ K) :
    (1 - δ) * Real.log (Nat.card F) / Real.log (Real.log (N : ℝ)) ≤
      ((galBlockPrimes F N k).card : ℝ) / (Nat.card F : ℝ) ^ (galBaseDeg F N + k + 1) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set m := galBaseDeg F N + k + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hL₃_pos : 0 < L₃ := lt_of_lt_of_le (by positivity) h12
  have hL₃_le : L₃ ≤ L₂ := by have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; linarith
  have hL₂_le : L₂ ≤ L₁ := by have := Real.add_one_le_exp L₂; rw [hexpL₂] at this; linarith
  have hqhalf : L₂ ≤ (Nat.card F : ℝ) ^ ((m : ℝ) / 2) := by
    have h2 := Real.sqrt_le_sqrt (by nlinarith [gal_qm_ge (F := F) (k := k) hL₁ hL₂] :
      L₂ ^ 2 ≤ (Nat.card F : ℝ) ^ m)
    rwa [Real.sqrt_sq (by linarith), Real.sqrt_eq_rpow, ← Real.rpow_natCast (Nat.card F : ℝ) m,
      ← Real.rpow_mul (by linarith), mul_one_div] at h2
  have hP_ge : (1 - δ / 2) / (m : ℝ) ≤
      ((galBlockPrimes F N k).card : ℝ) / (Nat.card F : ℝ) ^ m := by
    have hlo := (abs_le.mp (Polynomial.abs_monicIrreducibleCount_sub_div_le (F := F) (n := m)
      (by omega))).1
    have herr1 : 2 / (Nat.card F : ℝ) ^ ((m : ℝ) / 2) ≤ δ / 2 :=
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) hqhalf).trans
        ((div_le_div_of_nonneg_left (by norm_num) hL₃_pos hL₃_le).trans (by
          rw [div_le_div_iff₀ hL₃_pos two_pos]; linarith [(div_le_iff₀ hδ0).mp h12]))
    have hsq : (Nat.card F : ℝ) ^ ((m : ℝ) / 2) * (Nat.card F : ℝ) ^ ((m : ℝ) / 2) =
        (Nat.card F : ℝ) ^ m := by
      rw [← Real.rpow_add (by linarith), show (m : ℝ) / 2 + (m : ℝ) / 2 = (m : ℝ) by ring,
        Real.rpow_natCast]
    rw [galBlockPrimes, Polynomial.card_monicIrreduciblesFinset,
      le_div_iff₀ (pow_pos (by linarith) m)]
    have hrew : (Nat.card F : ℝ) ^ m / (m : ℝ) * (1 - 2 / (Nat.card F : ℝ) ^ ((m : ℝ) / 2)) =
        (Nat.card F : ℝ) ^ m / (m : ℝ) - 2 * (Nat.card F : ℝ) ^ ((m : ℝ) / 2) / (m : ℝ) := by
      field_simp [hm_pos.ne', (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < Nat.card F) _).ne']
      nlinarith
    have hstep : (1 - δ / 2) / (m : ℝ) * (Nat.card F : ℝ) ^ m ≤
        (Nat.card F : ℝ) ^ m / (m : ℝ) * (1 - 2 / (Nat.card F : ℝ) ^ ((m : ℝ) / 2)) := by
      rw [show (1 - δ / 2) / (m : ℝ) * (Nat.card F : ℝ) ^ m =
        (Nat.card F : ℝ) ^ m / (m : ℝ) * (1 - δ / 2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hm_up : (m : ℝ) ≤ (1 + δ / 2) * (L₂ / Real.log (Nat.card F)) := by
    have h6' : 6 * Real.log (Nat.card F) ≤ L₃ * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ0)).mp h6
    have hL₃_div : L₃ / L₂ ≤ δ / 6 := by
      have h := pow_le_mul_exp (n := 1) (a := δ / 6) (by positivity) hL₃_pos.le (by
        rw [show ((1 + 1 : ℕ).factorial : ℝ) / (δ / 6) = 12 / δ by norm_num; ring]; exact h12)
      rw [pow_one, hexpL₃] at h; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hlq_div : Real.log (Nat.card F) / L₂ ≤ δ / 6 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [show δ ^ 2 ≤ δ by nlinarith]
    have hpow_div : Real.log (Nat.card F) * L₂ ^ (1 - δ) / L₂ ≤ δ / 6 := by
      have hrew : L₂ ^ (1 - δ) / L₂ = Real.exp (-δ * L₃) := by
        conv_lhs => rw [Real.rpow_def_of_pos (by linarith : 0 < L₂), ← hexpL₃]
        rw [← Real.exp_sub, Real.log_exp]; congr 1; ring
      rw [mul_div_assoc, hrew, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_left hlq.le (mul_pos hδ0 hL₃_pos)
        (by linarith [Real.add_one_le_exp (δ * L₃)])).trans
        (by rw [div_le_div_iff₀ (mul_pos hδ0 hL₃_pos) (by norm_num)]; nlinarith)
    have hfl : (galBaseDeg F N : ℝ) ≤ (L₂ + L₃) / Real.log (Nat.card F) :=
      (Nat.floor_le (Real.logb_pos hq (by nlinarith : 1 < L₁ * L₂)).le).trans_eq (by
        dsimp only [Real.logb]; rw [Real.log_mul (by linarith) (by linarith)])
    have hk_r : (k : ℝ) ≤ L₂ ^ (1 - δ) := (by exact_mod_cast hk : (k : ℝ) ≤ (K : ℝ)).trans hK_le
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith : L₃ / L₂ + Real.log (Nat.card F) * L₂ ^ (1 - δ) / L₂ +
        Real.log (Nat.card F) / L₂ ≤ δ / 2) (by positivity : 0 ≤ L₂ / Real.log (Nat.card F))
    rw [show (L₃ / L₂ + Real.log (Nat.card F) * L₂ ^ (1 - δ) / L₂ +
          Real.log (Nat.card F) / L₂) * (L₂ / Real.log (Nat.card F)) =
        L₃ / Real.log (Nat.card F) + L₂ ^ (1 - δ) + 1 by
      field_simp [hlq.ne', (by linarith : L₂ ≠ 0)]] at hmul
    simp only [m]; push_cast; linarith [add_div L₂ L₃ (Real.log (Nat.card F))]
  refine (le_trans ?_ (div_le_div_of_nonneg_left (by linarith) hm_pos hm_up)).trans hP_ge
  rw [div_le_div_iff₀ (by linarith) (by positivity),
    show (1 - δ) * Real.log (Nat.card F) * ((1 + δ / 2) * (L₂ / Real.log (Nat.card F))) =
      (1 - δ) * (1 + δ / 2) * L₂ by field_simp [hlq.ne']]
  nlinarith

private lemma galBlock_params_bounds {F : Type*} [Field F] [Finite F] {N k K : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20) (hL₁ : 1 < Real.log (N : ℝ))
    (hL₂ : 1 < Real.log (Real.log (N : ℝ))) (hL₃_ge2 : 2 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hL₃_le : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)))
    (hL2_3 : (Real.log (Real.log (N : ℝ))) ^ 3 ≤
      δ * (Real.log (Nat.card F))⁻¹ * Real.log (N : ℝ))
    (hL2_4 : (Real.log (Real.log (N : ℝ))) ^ 4 ≤ Real.log (N : ℝ))
    (hL2_2 : (Real.log (Real.log (N : ℝ))) ^ 2 ≤
      (δ * (Real.log (Nat.card F))⁻¹ / 2) ^ 2 * Real.log (N : ℝ))
    (hT3 : 2 * (Real.log (Nat.card F))⁻¹ * (4 / Real.log (Nat.card F) + 4) / δ ≤
      Real.log (Real.log (Real.log (N : ℝ))))
    (hK_le : (K : ℝ) ≤ Real.log (Real.log (N : ℝ))) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    let c := (Real.log (Nat.card F))⁻¹
    let L₁ := Real.log (N : ℝ); let L₂ := Real.log L₁; let L₃ := Real.log L₂
    let j := Nat.floor ((1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃)))
    (1 - δ) * (c * L₁ / ((k : ℝ) ^ 2 * L₃)) ≤ (galJk N c k : ℝ) ∧
      1 ≤ j ∧ (j : ℝ) ≤ δ * (galJk N c k : ℝ) ∧
      (galJk N c k : ℝ) + (j : ℝ) ≤ δ * ((galBlockPrimes F N k).card : ℝ) := by
  have hlq : 0 < Real.log (Nat.card F) :=
    Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := F))
  set c : ℝ := (Real.log (Nat.card F))⁻¹; have hc : 0 < c := inv_pos.mpr hlq
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set Θ := c * L₁ / ((k : ℝ) ^ 2 * L₃)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_le_L₂ : (k : ℝ) ≤ L₂ := (by exact_mod_cast hkK : (k : ℝ) ≤ (K : ℝ)).trans hK_le
  have hk2_L₃ : (k : ℝ) ^ 2 * L₃ ≤ L₂ ^ 3 :=
    (mul_le_mul (pow_le_pow_left₀ hk_pos.le hk_le_L₂ 2) hL₃_le
      (by linarith) (sq_nonneg L₂)).trans_eq (by ring)
  have hJ_ge : (1 - δ) * Θ ≤ (galJk N c k : ℝ) := by
    have h1 : 1 ≤ δ * Θ := by
      dsimp only [Θ]; rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
    have hlt : Θ - 1 < (galJk N c k : ℝ) := Nat.sub_one_lt_floor Θ
    linarith
  have hj_ge1 : 1 ≤ Nat.floor ((1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃))) := by
    refine Nat.le_floor ?_
    have hsq : (k : ℝ) ^ 2 ≤ L₁ / (L₂ * L₃) := by
      rw [le_div_iff₀ (by positivity)]
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hk2_L₃
        (by linarith : 0 ≤ L₂)).trans ((le_of_eq (by ring)).trans hL2_4))
    have hsr := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq hk_pos.le] at hsr
    rwa [Nat.cast_one, one_div_mul_eq_div, one_le_div hk_pos]
  have hj_le : (Nat.floor ((1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃))) : ℝ) ≤
      (1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃)) := Nat.floor_le (by positivity)
  have hj_le_δJ : (Nat.floor ((1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃))) : ℝ) ≤
      δ * (galJk N c k : ℝ) := by
    have hsq : ((1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃))) ^ 2 ≤ (δ * ((1 / 2) * Θ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_div, inv_pow,
        show ((k : ℝ) ^ 2)⁻¹ * (L₁ / (L₂ * L₃)) = L₁ / ((k : ℝ) ^ 2 * L₂ * L₃) by ring,
        show (δ * (1 / 2 * Θ)) ^ 2 = ((δ * c / 2) ^ 2 * L₁ ^ 2) / ((k : ℝ) ^ 2 * L₃) ^ 2 by
          dsimp only [Θ]; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (k : ℝ) ^ 2 * L₃ ≤ (δ * c / 2) ^ 2 * L₁ * L₂ :=
        hk2_L₃.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hL2_2 (by linarith)))
      exact (le_of_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ L₁ * ((k : ℝ) ^ 2 * L₃))).trans_eq
          (by ring))
    have hlin := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hlin
    exact hj_le.trans (hlin.trans (mul_le_mul_of_nonneg_left (by nlinarith) hδ0.le))
  have hJj_le_δP : (galJk N c k : ℝ) +
      (Nat.floor ((1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃))) : ℝ) ≤
      δ * ((galBlockPrimes F N k).card : ℝ) := by
    have hP_low := galBlockPrimes_card_lower (F := F) hL₁ hL₂ hL₃_le hK_le hkK
    have hJ_up : (galJk N c k : ℝ) ≤ c * L₁ / L₃ := (Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith)
        (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by exact_mod_cast hk1))))
    have h2J : 2 * (c * L₁ / L₃) ≤ δ * (L₁ / (4 / Real.log (Nat.card F) + 4)) := by
      have hT3' : 2 * c * (4 / Real.log (Nat.card F) + 4) ≤ L₃ * δ := (div_le_iff₀ hδ0).mp hT3
      rw [show 2 * (c * L₁ / L₃) = (2 * c * L₁) / L₃ by ring,
        show δ * (L₁ / (4 / Real.log (Nat.card F) + 4)) =
          (δ * L₁) / (4 / Real.log (Nat.card F) + 4) by ring,
        div_le_div_iff₀ (by linarith) (by positivity)]
      exact (le_of_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right hT3' (by linarith : 0 ≤ L₁)).trans_eq (by ring))
    have hP_mul := mul_le_mul_of_nonneg_left hP_low hδ0.le
    linarith [mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg (α := ℝ) (galJk N c k))]
  exact ⟨hJ_ge, hj_ge1, hj_le_δJ, hJj_le_δP⟩

private lemma galBlock_ratio_exp_lower {F : Type*} [Field F] [Finite F] {N k : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20) (hL₁ : 1 < Real.log (N : ℝ))
    (hL₂ : 1 < Real.log (Real.log (N : ℝ))) (hL₃_ge2 : 2 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (hexpL₂ : Real.exp (Real.log (Real.log (N : ℝ))) = Real.log (N : ℝ)) (hk1 : 1 ≤ k)
    (hJ_ge : (1 - δ) * ((Real.log (Nat.card F))⁻¹ * Real.log (N : ℝ) /
      ((k : ℝ) ^ 2 * Real.log (Real.log (Real.log (N : ℝ))))) ≤
      (galJk N (Real.log (Nat.card F))⁻¹ k : ℝ))
    (hj_ge1 : 1 ≤ Nat.floor ((1 / (k : ℝ)) * Real.sqrt (Real.log (N : ℝ) /
      (Real.log (Real.log (N : ℝ)) * Real.log (Real.log (Real.log (N : ℝ)))))))
    (hj_le_δJ : (Nat.floor ((1 / (k : ℝ)) * Real.sqrt (Real.log (N : ℝ) /
      (Real.log (Real.log (N : ℝ)) * Real.log (Real.log (Real.log (N : ℝ)))))) : ℝ) ≤
      δ * (galJk N (Real.log (Nat.card F))⁻¹ k : ℝ))
    (hJj_le_δP : (galJk N (Real.log (Nat.card F))⁻¹ k : ℝ) +
      (Nat.floor ((1 / (k : ℝ)) * Real.sqrt (Real.log (N : ℝ) /
        (Real.log (Real.log (N : ℝ)) * Real.log (Real.log (Real.log (N : ℝ)))))) : ℝ) ≤
      δ * ((galBlockPrimes F N k).card : ℝ))
    (hdens : (1 - δ) * Real.log (Nat.card F) / Real.log (Real.log (N : ℝ)) ≤
      ((galBlockPrimes F N k).card : ℝ) / (Nat.card F : ℝ) ^ (galBaseDeg F N + k + 1)) :
    Real.exp ((2 - 10 * δ) * (Nat.floor ((1 / (k : ℝ)) *
        Real.sqrt (Real.log (N : ℝ) /
          (Real.log (Real.log (N : ℝ)) * Real.log (Real.log (Real.log (N : ℝ)))))) : ℝ) -
        (3 + 2 * Real.log (Real.log (N : ℝ)))) ≤
      galSum (galBlockSet F N (Real.log (Nat.card F))⁻¹ k) /
        ((galBlockSet F N (Real.log (Nat.card F))⁻¹ k).card : ℝ) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  have h1δ : 0 < 1 - δ := by linarith
  set c : ℝ := (Real.log (Nat.card F))⁻¹
  have hclq : c * Real.log (Nat.card F) = 1 := inv_mul_cancel₀ hlq.ne'
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set P := (galBlockPrimes F N k).card; set J := galJk N c k
  set j := Nat.floor ((1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃)))
  set m := galBaseDeg F N + k + 1
  have hj_le : (j : ℝ) ≤ (1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃)) := Nat.floor_le (by positivity)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_ge1
  have hjJ : j ≤ J := (Nat.cast_le (α := ℝ)).mp
    (hj_le_δJ.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) J]))
  have hJjP : J + j ≤ P := (Nat.cast_le (α := ℝ)).mp
    (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) P])
  have h3J : 3 * J ≤ P := (Nat.cast_le (α := ℝ)).mp
    (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) P])
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hbase : Real.exp (2 - 10 * δ) ≤
      (((J - j : ℕ) : ℝ) * Real.exp 1 ^ 2 * (((P - J - j : ℕ) : ℝ) ^ 2)) /
        ((P : ℝ) * (j : ℝ) ^ 2 * (Nat.card F : ℝ) ^ m) := by
    have hJm : (1 - δ) * (J : ℝ) ≤ ((J - j : ℕ) : ℝ) := by rw [Nat.cast_sub hjJ]; linarith
    have hPm : (1 - δ) * (P : ℝ) ≤ ((P - J - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; linarith
    have hPm_sq : (1 - δ) ^ 2 * (P : ℝ) ^ 2 ≤ (((P - J - j : ℕ) : ℝ)) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hPm 2
    have hJP_rat : (1 - δ) ^ 2 ≤ (J : ℝ) * (P : ℝ) / ((j : ℝ) ^ 2 * (Nat.card F : ℝ) ^ m) := by
      have hj2 : (j : ℝ) ^ 2 ≤ L₁ / ((k : ℝ) ^ 2 * L₂ * L₃) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hj_le 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
      have hnum : (1 - δ) ^ 2 * (L₁ / ((k : ℝ) ^ 2 * L₂ * L₃)) ≤
          (J : ℝ) * ((P : ℝ) / (Nat.card F : ℝ) ^ m) :=
        (le_of_eq (by
          rw [show (1 - δ) * (c * L₁ / ((k : ℝ) ^ 2 * L₃)) *
              ((1 - δ) * Real.log (Nat.card F) / L₂) =
            (1 - δ) ^ 2 * (c * Real.log (Nat.card F)) * (L₁ / ((k : ℝ) ^ 2 * L₂ * L₃)) by ring,
            hclq, mul_one])).trans (mul_le_mul hJ_ge hdens (by positivity) (by positivity))
      rw [show (J : ℝ) * (P : ℝ) / ((j : ℝ) ^ 2 * (Nat.card F : ℝ) ^ m) =
        (J : ℝ) * ((P : ℝ) / (Nat.card F : ℝ) ^ m) / (j : ℝ) ^ 2 by ring,
        le_div_iff₀ (sq_pos_of_pos hj_pos)]
      exact (mul_le_mul_of_nonneg_left hj2 (sq_nonneg _)).trans hnum
    rw [show Real.exp (2 - 10 * δ) = Real.exp 1 ^ 2 * Real.exp (-10 * δ) by
      rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]; norm_num]
    calc Real.exp 1 ^ 2 * Real.exp (-10 * δ)
      _ ≤ Real.exp 1 ^ 2 * (1 - δ) ^ 5 :=
          mul_le_mul_of_nonneg_left (exp_neg_ten_mul_le hδ0 (by linarith)) (sq_nonneg _)
      _ = (1 - δ) ^ 3 * Real.exp 1 ^ 2 * (1 - δ) ^ 2 := by ring
      _ ≤ (1 - δ) ^ 3 * Real.exp 1 ^ 2 *
            ((J : ℝ) * (P : ℝ) / ((j : ℝ) ^ 2 * (Nat.card F : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_left hJP_rat (by positivity)
      _ = ((1 - δ) * (J : ℝ) * Real.exp 1 ^ 2 * ((1 - δ) ^ 2 * (P : ℝ) ^ 2)) /
            ((P : ℝ) * (j : ℝ) ^ 2 * (Nat.card F : ℝ) ^ m) := by
          field_simp [hP_pos.ne', hj_pos.ne', (pow_pos (by linarith : (0 : ℝ) < Nat.card F) m).ne']
      _ ≤ _ := by gcongr
  have hpre : Real.exp (-(3 + 2 * L₂)) ≤ 1 / (2 * ((j : ℝ) * Real.exp 1) ^ 2) := by
    have hj_le_L₁ : (j : ℝ) ≤ L₁ := by
      have h1 : (1 / (k : ℝ)) ≤ 1 := by
        rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hk1)
      have h3 : Real.sqrt (L₁ / (L₂ * L₃)) ≤ L₁ :=
        (Real.sqrt_le_sqrt (div_le_self (by linarith) (by nlinarith))).trans
          (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
      exact hj_le.trans (by nlinarith [Real.sqrt_nonneg (L₁ / (L₂ * L₃))])
    rw [Real.exp_neg, ← one_div]; refine one_div_le_one_div_of_le (by positivity) ?_
    rw [show Real.exp (3 + 2 * L₂) = Real.exp 1 * Real.exp 1 ^ 2 * L₁ ^ 2 by
      rw [Real.exp_add, show (2 : ℝ) * L₂ = (2 : ℕ) * L₂ by norm_num, Real.exp_nat_mul, hexpL₂,
        show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul, pow_succ'],
      mul_pow, show 2 * ((j : ℝ) ^ 2 * Real.exp 1 ^ 2) = 2 * Real.exp 1 ^ 2 * (j : ℝ) ^ 2 by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)])
      (sq_nonneg _)) (pow_le_pow_left₀ (Nat.cast_nonneg _) hj_le_L₁ 2) (sq_nonneg _) (by positivity)
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase j
  rw [← Real.exp_nat_mul, mul_comm (j : ℝ)] at hpow
  calc Real.exp ((2 - 10 * δ) * (j : ℝ) - (3 + 2 * L₂))
    _ = Real.exp (-(3 + 2 * L₂)) * Real.exp ((2 - 10 * δ) * (j : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (1 / (2 * ((j : ℝ) * Real.exp 1) ^ 2)) * _ ^ j :=
        mul_le_mul hpre hpow (Real.exp_pos _).le (by positivity)
    _ ≤ galSum (galBlockSet F N c k) / ((galBlockSet F N c k).card : ℝ) :=
        galSum_galBlockSet_ratio_lower hj_ge1 hjJ h3J

/-- **Sharp lower bound on `galSum (galResonatorSet F N c γ) / |galResonatorSet F N c γ|`**:
for every `ε > 0`, there exist `c > 0`, `γ ∈ (0, 1)` with `c * γ * ln q < 1`, and `N₀` such that
for all `N ≥ N₀`, the resonator has `1 ≤ |R| ≤ N` and achieves the sharp constant `2 - ε`. -/
theorem galSum_galResonatorSet_ratio_lower (F : Type*) [Field F] [Finite F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ c * γ * Real.log (Nat.card F) < 1 ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (galResonatorSet F N c γ).card ≤ N ∧
        1 ≤ (galResonatorSet F N c γ).card ∧
        Real.exp ((2 - ε) *
          Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
            Real.log (Real.log N))) ≤
          galSum (galResonatorSet F N c γ) / ((galResonatorSet F N c γ).card : ℝ) := by
  have hlq : 0 < Real.log (Nat.card F) :=
    Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := F))
  set δ : ℝ := min (ε / 20) (1 / 20)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 20 := min_le_right _ _
  have h20δ : 20 * δ ≤ ε := by linarith [min_le_left (ε / 20) (1 / 20)]
  set c : ℝ := (Real.log (Nat.card F))⁻¹; set γ : ℝ := 1 - δ
  have hc : 0 < c := inv_pos.mpr hlq
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ < 1 := by linarith
  have hcg : c * γ * Real.log (Nat.card F) < 1 := by
    rw [show c * γ * Real.log (Nat.card F) = γ * (c * Real.log (Nat.card F)) by ring,
      inv_mul_cancel₀ hlq.ne', mul_one]; exact hγ1
  obtain ⟨N₁, hN₁⟩ := card_galResonatorSet_le F hc hγ0 hγ1 hcg
  let T₁ : ℝ := max (12 / δ) (6 * Real.log (Nat.card F) / δ ^ 2)
  let T₂ : ℝ := max (24 * Real.log (Nat.card F) / δ)
    (max 120 (24 * (Real.log (Nat.card F) / δ) ^ 2))
  let T₃ : ℝ := max (2 * c * (4 / Real.log (Nat.card F) + 4) / δ) (720 * (7 / δ) ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_large_N (max T₁ (max T₂ T₃))
  refine ⟨c, hc, γ, hγ0, hγ1, hcg, max N₁ N₂, fun N hN ↦
    ⟨hN₁ N ((le_max_left _ _).trans hN),
      Finset.card_pos.mpr ⟨1, one_mem_galResonatorSet N c γ⟩, ?_⟩⟩
  obtain ⟨_, hL₁, hL₂, hL₃, hexpL₃, hexpL₂, _⟩ := hN₂ N ((le_max_right _ _).trans hN)
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set K := galKMax N γ; set Q := Real.sqrt (L₁ * L₃ / L₂)
  have hL₃_ge2 : 2 ≤ L₃ := (le_max_right _ _).trans hL₃
  have hL₃_T₁ : T₁ ≤ L₃ := (le_max_left _ _).trans ((le_max_left _ _).trans hL₃)
  have hL₃_T₂ : T₂ ≤ L₃ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL₃))
  have hL₃_T₃ : T₃ ≤ L₃ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL₃))
  have hL₃_le : L₃ ≤ L₂ := by have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; linarith
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hL₂.le hγ0.le)
  have hK_le : (K : ℝ) ≤ L₂ ^ γ := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hK_le_L₂ : (K : ℝ) ≤ L₂ :=
    hK_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL₂.le hγ1.le)
  have hL2_3 : L₂ ^ 3 ≤ δ * c * L₁ := by
    have h := pow_le_mul_exp (n := 3) (a := δ * c) (mul_pos hδ0 hc) (by linarith : 0 ≤ L₂) (by
      rw [show ((3 + 1 : ℕ).factorial : ℝ) / (δ * c) = 24 * Real.log (Nat.card F) / δ by
        dsimp only [c]; norm_num; field_simp]
      exact ((le_max_left _ _).trans hL₃_T₂).trans hL₃_le)
    rwa [hexpL₂] at h
  have hL2_4 : L₂ ^ 4 ≤ L₁ := by
    have h := pow_le_mul_exp (n := 4) (a := 1) one_pos (by linarith : 0 ≤ L₂) (by
      rw [show ((4 + 1 : ℕ).factorial : ℝ) / 1 = 120 by norm_num]
      exact ((le_max_left _ _).trans ((le_max_right _ _).trans hL₃_T₂)).trans hL₃_le)
    rwa [one_mul, hexpL₂] at h
  have hL2_2 : L₂ ^ 2 ≤ (δ * c / 2) ^ 2 * L₁ := by
    have h := pow_le_mul_exp (n := 2) (a := (δ * c / 2) ^ 2) (by positivity)
      (by linarith : 0 ≤ L₂) (by
        rw [show ((2 + 1 : ℕ).factorial : ℝ) / (δ * c / 2) ^ 2 =
          24 * (Real.log (Nat.card F) / δ) ^ 2 by dsimp only [c]; norm_num; field_simp; ring]
        exact ((le_max_right _ _).trans ((le_max_right _ _).trans hL₃_T₂)).trans hL₃_le)
    rwa [hexpL₂] at h
  let jOf : ℕ → ℕ := fun k ↦ Nat.floor ((1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃)))
  have hprod : Real.exp (∑ k ∈ Finset.Icc 1 K, ((2 - 10 * δ) * (jOf k : ℝ) - (3 + 2 * L₂))) ≤
      galSum (galResonatorSet F N c γ) / ((galResonatorSet F N c γ).card : ℝ) := by
    rw [galSum_galResonatorSet_eq_prod, card_galResonatorSet_eq_prod, Nat.cast_prod,
      ← Finset.prod_div_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun k hk ↦ ?_
    obtain ⟨hJ_ge, hj_ge1, hj_le_δJ, hJj_le_δP⟩ := galBlock_params_bounds (F := F) hδ0 hδ1 hL₁ hL₂
      hL₃_ge2 hL₃_le hL2_3 hL2_4 hL2_2 ((le_max_left _ _).trans hL₃_T₃) hK_le_L₂
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    exact galBlock_ratio_exp_lower hδ0 hδ1 hL₁ hL₂ hL₃_ge2 hexpL₂ (Finset.mem_Icc.mp hk).1
      hJ_ge hj_ge1 hj_le_δJ hJj_le_δP (block_prime_density_lower (F := F) hδ0 hδ1 hL₁ hL₂ hexpL₃
        hexpL₂ ((le_max_left _ _).trans hL₃_T₁) ((le_max_right _ _).trans hL₃_T₁) hK_le
        (Finset.mem_Icc.mp hk).2)
  refine (Real.exp_le_exp.mpr ?_).trans hprod
  have hharm : γ * L₃ ≤ ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ := by
    have h1 := log_add_two_le_sum_Icc_inv (K - 1)
    rw [Nat.sub_add_cancel hK1, show K - 1 + 2 = K + 1 by omega] at h1
    have hlt : L₂ ^ γ < ((K + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (L₂ ^ γ)
    exact ((Real.log_rpow (by linarith : 0 < L₂) γ).symm.trans_le
      (Real.log_le_log (Real.rpow_pos_of_pos (by linarith) γ) hlt.le)).trans h1
  have hsum_j : γ * Q - (K : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, (jOf k : ℝ) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.Icc 1 K) ↦
      (by have hlt := Nat.sub_one_lt_floor ((1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃)))
          have heq : (1 / (k : ℝ)) * Real.sqrt (L₁ / (L₂ * L₃)) =
            ((k : ℝ))⁻¹ * Real.sqrt (L₁ / (L₂ * L₃)) := by rw [one_div]
          dsimp only [jOf]; linarith :
        ((k : ℝ))⁻¹ * Real.sqrt (L₁ / (L₂ * L₃)) - 1 ≤ (jOf k : ℝ))
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at h1
    have hQ_eq : L₃ * Real.sqrt (L₁ / (L₂ * L₃)) = Q := by
      dsimp only [Q]; conv_lhs => arg 1; rw [← Real.sqrt_sq (by linarith : 0 ≤ L₃)]
      rw [← Real.sqrt_mul (sq_nonneg L₃)]
      congr 1; field_simp [(by linarith : L₂ ≠ 0), (by linarith : L₃ ≠ 0)]
    have h2 : γ * Q ≤ (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) * Real.sqrt (L₁ / (L₂ * L₃)) := by
      rw [← hQ_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hharm (Real.sqrt_nonneg _)
    linarith
  have herr_Q : 7 * L₂ ^ 2 ≤ δ * Q := by
    have hL1_ge : L₂ ^ 5 ≤ (δ / 7) ^ 2 * L₁ := by
      have h := pow_le_mul_exp (n := 5) (a := (δ / 7) ^ 2) (by positivity) (by linarith : 0 ≤ L₂)
        (by rw [show ((5 + 1 : ℕ).factorial : ℝ) / (δ / 7) ^ 2 = 720 * (7 / δ) ^ 2 by
              norm_num; field_simp [hδ0.ne']]
            exact ((le_max_right _ _).trans hL₃_T₃).trans hL₃_le)
      rwa [hexpL₂] at h
    have hsq : (7 * L₂ ^ 2) ^ 2 ≤ (δ * Q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', le_div_iff₀ (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left (hL1_ge.trans (le_mul_of_one_le_right (by positivity)
        (by linarith : 1 ≤ L₃))) (by norm_num : (0 : ℝ) ≤ 49)
      exact (le_of_eq (by ring)).trans (hmul.trans_eq (by ring))
    have hsr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsr
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  have hmain := mul_le_mul_of_nonneg_left hsum_j (by linarith : 0 ≤ 2 - 10 * δ)
  have hloss : (2 - 10 * δ) * (K : ℝ) + (K : ℝ) * (3 + 2 * L₂) ≤ 7 * L₂ ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hcoef : (2 - ε) * Q ≤ ((2 - 10 * δ) * γ - δ) * Q :=
    mul_le_mul_of_nonneg_right (by dsimp only [γ]; nlinarith [sq_nonneg δ]) (Real.sqrt_nonneg _)
  linarith

end SharpResonatorLower

/-! ### 5. Exact-Cardinality Sharp Repaired Proposition 3.1 -/

section RepairedProp31

private lemma galSum_image_mul {F : Type*} [Field F] [Finite F] [DecidableEq F[X]]
    {Q : F[X]} (hQ : Q ≠ 0) (R : Finset F[X]) : galSum (R.image (Q * ·)) = galSum R := by
  classical
  have hinj : Set.InjOn (Q * ·) (R : Set F[X]) := (mul_right_injective₀ hQ).injOn
  rw [galSum_def, galSum_def, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun A _ ↦ by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hg : Associated (gcd (Q * A) (Q * B)) (Q * gcd A B) := associated_of_dvd_dvd
      (by obtain ⟨d, hd⟩ := dvd_gcd (dvd_mul_right Q A) (dvd_mul_right Q B); rw [hd]
          exact mul_dvd_mul_left Q (dvd_gcd
            ((mul_dvd_mul_iff_left hQ).mp (hd ▸ gcd_dvd_left (Q * A) (Q * B)))
            ((mul_dvd_mul_iff_left hQ).mp (hd ▸ gcd_dvd_right (Q * A) (Q * B)))))
      (dvd_gcd (mul_dvd_mul_left Q (gcd_dvd_left A B)) (mul_dvd_mul_left Q (gcd_dvd_right A B)))
    have hl : Associated (lcm (Q * A) (Q * B)) (Q * lcm A B) := associated_of_dvd_dvd
      (lcm_dvd (mul_dvd_mul_left Q (dvd_lcm_left A B)) (mul_dvd_mul_left Q (dvd_lcm_right A B)))
      (by obtain ⟨d, hd⟩ := (dvd_mul_right Q A).trans (dvd_lcm_left (Q * A) (Q * B)); rw [hd]
          exact mul_dvd_mul_left Q (lcm_dvd
            ((mul_dvd_mul_iff_left hQ).mp (hd ▸ dvd_lcm_left (Q * A) (Q * B)))
            ((mul_dvd_mul_iff_left hQ).mp (hd ▸ dvd_lcm_right (Q * A) (Q * B)))))
    have hQn : (Polynomial.polyNorm Q : ℝ) ≠ 0 := by
      exact_mod_cast (Polynomial.polyNorm_pos_iff.mpr hQ).ne'
    rw [Polynomial.polyNorm_associated hg, Polynomial.polyNorm_associated hl,
      Polynomial.polyNorm_mul, Polynomial.polyNorm_mul, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ hQn]

private lemma exists_large_irred_deg (F : Type*) [Field F] [Finite F] (D₀ M : ℕ) :
    ∃ D ≥ D₀, M ≤ (Polynomial.monicIrreduciblesFinset F D).card ∧
      M ≤ (Polynomial.monicIrreduciblesFinset F (D + 1)).card := by
  have hpow : ∀ n ≥ 4, n ^ 2 ≤ 2 ^ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih => have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
                      rw [pow_succ 2 k]; omega
  have hcnt : ∀ n, max 4 (2 * M) ≤ n → M ≤ (Polynomial.monicIrreduciblesFinset F n).card := by
    intro n hn; rw [Polynomial.card_monicIrreduciblesFinset]
    have h1 := Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount F (by omega : 0 < n)
    have h2 : 2 ^ n ≤ Nat.card F ^ n := Nat.pow_le_pow_left Finite.one_lt_card n
    have h3 : n ^ 2 ≤ 2 ^ n := hpow n (by omega)
    have h4 : 2 * n * M ≤ n ^ 2 := (le_of_eq (by ring)).trans
      ((Nat.mul_le_mul_left n (by omega : 2 * M ≤ n)).trans_eq (sq n).symm)
    exact Nat.le_of_mul_le_mul_left (by omega : 2 * n * M ≤ 2 * n * _) (by omega)
  exact ⟨max D₀ (max 4 (2 * M)), le_max_left _ _, hcnt _ (le_max_right _ _),
    hcnt _ ((le_max_right _ _).trans (Nat.le_succ _))⟩

private lemma exists_exact_card_pad {F : Type*} [Field F] [Finite F]
    {N : ℕ} {R : Finset F[X]} (hR : ∀ H ∈ R, H.Monic ∧ Squarefree H)
    (hR1 : 1 ≤ R.card) (hRN : R.card ≤ N) :
    ∃ M : Finset F[X], (∀ A ∈ M, A.Monic ∧ Squarefree A) ∧ M.card = N ∧
      ((N : ℝ) / 2) * (galSum R / (R.card : ℝ)) ≤ galSum M := by
  classical
  set m := N / R.card
  have hm1 : 1 ≤ m := Nat.div_pos hRN hR1
  have hmR_le : m * R.card ≤ N := Nat.div_mul_le_self N R.card
  have hN_le_2mR : N ≤ 2 * (m * R.card) := by
    have hlt : N < m * R.card + R.card := Nat.lt_div_mul_add (a := N) (b := R.card) (by omega)
    have : R.card ≤ m * R.card := Nat.le_mul_of_pos_left R.card hm1; omega
  obtain ⟨D, hD_ge, hD_card, hD1_card⟩ :=
    exists_large_irred_deg F (R.sup Polynomial.natDegree + 1) N
  obtain ⟨Q_set, hQ_sub, hQ_card⟩ :=
    Finset.exists_subset_card_eq ((Nat.div_le_self N R.card).trans hD_card)
  obtain ⟨Pad, hPad_sub, hPad_card⟩ :=
    Finset.exists_subset_card_eq ((Nat.sub_le N (m * R.card)).trans hD1_card)
  set R' := Q_set.biUnion (fun Q ↦ R.image (Q * ·))
  have hQ_sp : ∀ Q ∈ Q_set, Q.Monic ∧ Irreducible Q ∧ Q.natDegree = D := fun _ hQ ↦
    Polynomial.mem_monicIrreduciblesFinset.mp (hQ_sub hQ)
  have hPad_sp : ∀ P ∈ Pad, P.Monic ∧ Irreducible P ∧ P.natDegree = D + 1 := fun _ hP ↦
    Polynomial.mem_monicIrreduciblesFinset.mp (hPad_sub hP)
  have hH_deg : ∀ H ∈ R, H.natDegree < D := fun _ hH ↦
    Nat.lt_of_le_of_lt (Finset.le_sup (f := Polynomial.natDegree) hH) (by omega)
  have hdisj_Q : (Q_set : Set F[X]).PairwiseDisjoint (fun Q ↦ R.image (Q * ·)) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne; refine Finset.disjoint_left.mpr fun _ hA₁ hA₂ ↦ hne ?_
    obtain ⟨H₁, _, rfl⟩ := Finset.mem_image.mp hA₁; obtain ⟨H₂, hH₂, heq⟩ := Finset.mem_image.mp hA₂
    obtain ⟨hQ₁m, hQ₁i, _⟩ := hQ_sp Q₁ hQ₁; obtain ⟨hQ₂m, hQ₂i, _⟩ := hQ_sp Q₂ hQ₂
    rcases hQ₁i.prime.dvd_or_dvd ⟨H₁, heq⟩ with h12 | h1H
    · exact monic_irred_eq_of_dvd hQ₁m hQ₁i hQ₂m hQ₂i h12
    · have := Polynomial.natDegree_le_of_dvd h1H (hR H₂ hH₂).1.ne_zero
      have := hH_deg H₂ hH₂; omega
  have hdisj_pad : Disjoint R' Pad := Finset.disjoint_left.mpr fun _ hA hApad ↦ by
    obtain ⟨Q, hQ, hAQ⟩ := Finset.mem_biUnion.mp hA; obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hAQ
    obtain ⟨hQm, hQi, _⟩ := hQ_sp Q hQ; obtain ⟨_, hAi, _⟩ := hPad_sp (Q * H) hApad
    rcases hAi.isUnit_or_isUnit rfl with hQu | hHu
    · exact hQi.not_isUnit hQu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hHu
      have := Polynomial.natDegree_mul hQm.ne_zero (hR H hH).1.ne_zero; omega
  refine ⟨R' ∪ Pad, fun A hA ↦ ?_, ?_, ?_⟩
  · rcases Finset.mem_union.mp hA with hAR' | hAP
    · obtain ⟨Q, hQ, hAQ⟩ := Finset.mem_biUnion.mp hAR'
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hAQ
      obtain ⟨hQm, hQi, _⟩ := hQ_sp Q hQ; obtain ⟨hHm, hHs⟩ := hR H hH
      refine ⟨hQm.mul hHm, squarefree_mul_irreducible hQi hHs fun hQH ↦ ?_⟩
      have := Polynomial.natDegree_le_of_dvd hQH hHm.ne_zero; have := hH_deg H hH; omega
    · obtain ⟨hPm, hPi, _⟩ := hPad_sp A hAP; exact ⟨hPm, hPi.squarefree⟩
  · rw [Finset.card_union_of_disjoint hdisj_pad, hPad_card, Finset.card_biUnion hdisj_Q,
      Finset.sum_congr rfl fun Q hQ ↦ Finset.card_image_of_injective R
        (mul_right_injective₀ (hQ_sp Q hQ).1.ne_zero),
      Finset.sum_const, hQ_card, smul_eq_mul, Nat.add_sub_of_le hmR_le]
  · have hsum_R' : (m : ℝ) * galSum R ≤ galSum R' := by
      calc (m : ℝ) * galSum R = ∑ _Q ∈ Q_set, galSum R := by
            rw [Finset.sum_const, hQ_card, nsmul_eq_mul]
        _ = ∑ Q ∈ Q_set, galSum (R.image (Q * ·)) :=
            Finset.sum_congr rfl fun Q hQ ↦ (galSum_image_mul (hQ_sp Q hQ).1.ne_zero R).symm
        _ ≤ galSum R' := by
            simp_rw [galSum_def]; rw [Finset.sum_biUnion hdisj_Q]
            exact Finset.sum_le_sum fun Q hQ ↦ Finset.sum_le_sum fun _ _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_biUnion_of_mem (fun Q' ↦ R.image (Q' * ·)) hQ)
                fun _ _ _ ↦ Real.sqrt_nonneg _
    have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR1
    have hhalf : (N : ℝ) / 2 ≤ (m : ℝ) * (R.card : ℝ) := by
      have : (N : ℝ) ≤ 2 * ((m : ℝ) * (R.card : ℝ)) := by exact_mod_cast hN_le_2mR
      linarith
    calc ((N : ℝ) / 2) * (galSum R / (R.card : ℝ))
      _ ≤ ((m : ℝ) * (R.card : ℝ)) * (galSum R / (R.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hhalf (div_nonneg (galSum_nonneg R) hR_pos.le)
      _ = (m : ℝ) * galSum R := by field_simp [hR_pos.ne']
      _ ≤ galSum R' := hsum_R'
      _ ≤ galSum (R' ∪ Pad) := galSum_mono Finset.subset_union_left

/-- **Sharp Repaired Proposition 3.1**: for every finite field `F` and `ε > 0`, for all
sufficiently large `N`, there exists a family `M` of `N` monic squarefree polynomials in `F[X]`
with `galSum M ≥ N * exp((2 - ε) * √(ln N ln_3 N / ln_2 N))`. -/
theorem prop31_repaired {F : Type*} [Field F] [Finite F] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ M : Finset F[X],
      (∀ A ∈ M, A.Monic ∧ Squarefree A) ∧ M.card = N ∧
      (N : ℝ) * Real.exp ((2 - ε) *
        Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
          Real.log (Real.log N))) ≤ galSum M := by
  obtain ⟨c, _, γ, _, _, _, N₁, hN₁⟩ := galSum_galResonatorSet_ratio_lower F (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_large_N (2 * (2 * Real.log 2 / ε) ^ 2)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  obtain ⟨hRN, hR1, hratio⟩ := hN₁ N ((le_max_left _ _).trans hN)
  obtain ⟨_, hL₁, hL₂, hL₃, hexpL₃, hexpL₂, _⟩ := hN₂ N ((le_max_right _ _).trans hN)
  obtain ⟨M, hM, hcard, hgal⟩ :=
    exists_exact_card_pad (galResonatorSet_monic_squarefree N c γ) hR1 hRN
  refine ⟨M, hM, hcard, ?_⟩
  set L₁ := Real.log (N : ℝ); set L₂ := Real.log L₁; set L₃ := Real.log L₂
  set Q := Real.sqrt (L₁ * L₃ / L₂)
  have hlog2_le : Real.log 2 ≤ (ε / 2) * Q := by
    have h2 := Real.pow_div_factorial_le_exp L₂ (by linarith) 2
    rw [hexpL₂, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at h2
    have hL₃_le : L₃ ≤ L₂ := by have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; linarith
    have h1 : L₂ / 2 ≤ L₁ / L₂ := by rw [div_le_div_iff₀ two_pos (by linarith)]; nlinarith
    have hsq : (2 * Real.log 2 / ε) ^ 2 ≤ L₁ * L₃ / L₂ := by
      have hL₃_ge : 2 * (2 * Real.log 2 / ε) ^ 2 ≤ L₃ := (le_max_left _ _).trans hL₃
      have hL₃_ge2 : 2 ≤ L₃ := (le_max_right _ _).trans hL₃
      rw [show L₁ * L₃ / L₂ = (L₁ / L₂) * L₃ by ring]; nlinarith
    have hsr := Real.sqrt_le_sqrt hsq; rw [Real.sqrt_sq (by positivity)] at hsr
    have hmul := mul_le_mul_of_nonneg_left hsr (by positivity : 0 ≤ ε / 2)
    rwa [show (ε / 2) * (2 * Real.log 2 / ε) = Real.log 2 by field_simp [hε.ne']] at hmul
  have hexp_half : Real.exp ((2 - ε) * Q) ≤ (1 / 2 : ℝ) * Real.exp ((2 - ε / 2) * Q) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log two_pos, one_div], ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (N : ℝ) * Real.exp ((2 - ε) * Q)
    _ ≤ ((N : ℝ) / 2) * Real.exp ((2 - ε / 2) * Q) := by
        have := mul_le_mul_of_nonneg_left hexp_half (Nat.cast_nonneg N); linarith
    _ ≤ ((N : ℝ) / 2) *
          (galSum (galResonatorSet F N c γ) / ((galResonatorSet F N c γ).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ galSum M := hgal

/-- Supremum version of `prop31_repaired` for `gammaSupSqf`, matching `gammaSupSqf_le_exp`. -/
theorem gammaSupSqf_ge_exp {F : Type*} [Field F] [Finite F] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Real.exp ((2 - ε) *
        Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
          Real.log (Real.log N))) ≤ gammaSupSqf F N := by
  classical
  obtain ⟨N₀, hN₀⟩ := prop31_repaired (F := F) hε
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  obtain ⟨M, hM, hcard, hgal⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by have := (le_max_right N₀ 1).trans hN; omega)
  have hbdd : BddAbove {x : ℝ | ∃ M' : Finset F[X], (∀ A ∈ M', A.Monic ∧ Squarefree A) ∧
      M'.card = N ∧ x = galSum M' / (N : ℝ)} := ⟨(N : ℝ), by
    rintro x ⟨M', hM', hcard', rfl⟩
    refine (div_le_iff₀ hN_pos).mpr (by
      rw [galSum_def]
      calc ∑ A ∈ M', ∑ B ∈ M', Real.sqrt ((Polynomial.polyNorm (gcd A B) : ℝ) /
              (Polynomial.polyNorm (lcm A B) : ℝ))
        _ ≤ ∑ _A ∈ M', ∑ _B ∈ M', (1 : ℝ) :=
            Finset.sum_le_sum fun A hA ↦ Finset.sum_le_sum fun B hB ↦ by
              have hA0 := (hM' A hA).1.ne_zero; have hB0 := (hM' B hB).1.ne_zero
              have hg0 : gcd A B ≠ 0 := fun h0 ↦ hA0 (zero_dvd_iff.mp (h0 ▸ gcd_dvd_left A B))
              have hl0 : lcm A B ≠ 0 := fun h0 ↦
                mul_ne_zero hA0 hB0 ((gcd_mul_lcm A B).eq_zero_iff.mp (by simp [h0]))
              have hnorm : Polynomial.polyNorm (gcd A B) ≤ Polynomial.polyNorm (lcm A B) := by
                rw [Polynomial.polyNorm_of_ne_zero hg0, Polynomial.polyNorm_of_ne_zero hl0]
                exact Nat.pow_le_pow_right Nat.card_pos
                  (Polynomial.natDegree_le_of_dvd ((gcd_dvd_left A B).trans (dvd_lcm_left A B)) hl0)
              have hl_pos : (0 : ℝ) < (Polynomial.polyNorm (lcm A B) : ℝ) := by
                exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hl0
              exact (Real.sqrt_le_sqrt ((div_le_one hl_pos).mpr
                (by exact_mod_cast hnorm))).trans_eq Real.sqrt_one
        _ = (N : ℝ) * (N : ℝ) := by simp [hcard'])⟩
  exact ((le_div_iff₀' hN_pos).mpr hgal).trans (le_csSup hbdd ⟨M, hM, hcard, rfl⟩)

end RepairedProp31

end Papers.arxiv_2609_18452
