module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00499.TupleEncoding
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Finset.Card
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Chain
public import TauCeti.GroupTheory.Schreier

import Mathlib.GroupTheory.OrderOfElement

/-!
# Schreier–Sims Algorithm, Subgroup Adequacy, and Witnessed Accessibility

This module formalizes the group-theoretic Schreier–Sims framework and accessibility definitions
from Section 2 of Anatole Dahan, *Subgroup Accessibility in Group Order Logic*
(`arXiv:2609.00499`, `prelim.tex:120-232`):

1. **Left-coset transversals and Strong Generating Sets (`IsLeftTransversal`,
   `IsNormalizedLeftTransversal`, `IsSGS`)**: unique factorization (`isSGS_unique_factorization`),
   order product formula (`isSGS_card_eq_prod`), and canonical bridges from `TauCeti`'s
   `Subgroup.IsPredecessorTransversal` and `Subgroup.stabilizerChain`.
2. **Sifting procedure (`SiftResult`, `sift`)**: formalization of Algorithm 1 (`alg:sift`) with
   loop invariant, membership characterization (`sift_accepted_iff`), and partial-SGS failure
   specification (`sift_failed_spec`).
3. **Adequacy, Construction procedure (`alg:sgs_cons`), and Accessibility (`IsKAdequateChain`,
   `sgsCons`, `IsKAccessibleChain`, `accessible_chain_concat`)**: well-founded Schreier–Sims
   construction returning a verified SGS (`sgsCons_isSGS`), chain concatenation, and tail
   generation of an accessible subgroup (`isSGS_closure_tail_eq`).
4. **Witnessed accessibility (`WitnessesAccessibility`)**: definability of a bounded-index chain
   `(G_i)_{i = 0}^{n^k}` by a formula `φ_∈(μ, X)` over `sigExtendRel`, together with
   `witnessedAccessibility_chain` and `witnessedAccessibility_implies_isKAccessibleChain`
   (noting that `def:adequacy` requires strict length `m < n^k`, while `def:witnessed_accessibility`
   indexes `i = 0, ..., n^k` of length `m = n^k`, giving `m < n^(k + 1)` for `n ≥ 2`).

## Source correspondence

- `prelim.tex:120-125`: left transversals, Strong Generating Sets, unique factorization,
  order product formula.
- `prelim.tex:127-148`: `SiftResult`, `siftFrom`, `sift`,
  `sift_loop_invariant`, `sift_accepted_iff`, `sift_failed_spec`.
- `prelim.tex:150-158` (`def:adequacy`): `IsKAdequateChain`.
- `prelim.tex:161-196` (Algorithm 2 / `alg:sgs_cons`, Eq. (1) / `eqn:stab_adequate_chain`):
  `sgsCons`, `sgsCons_isSGS`, `stabilizerChain_isSGS`.
- `prelim.tex:199-205` (`def:accessibility`): `IsKAccessibleChain`,
  `concatChain`, `accessible_chain_concat`, `isSGS_closure_tail_eq`.
- `prelim.tex:219-232` (`def:witnessed_accessibility`):
  `WitnessesAccessibility`, `witnessedAccessibility_chain`,
  `witnessedAccessibility_implies_isKAccessibleChain`.
-/

public section

namespace Papers.arxiv_2609_00499

universe u v s

/-! ### Left-Coset Transversals and Strong Generating Sets -/

/-- `T` is a left-coset transversal of `K` in `L`: `T ⊆ L` and every `g ∈ L` admits a unique
`σ ∈ T` with `σ⁻¹ * g ∈ K` (`prelim.tex:122`). -/
@[expose]
def IsLeftTransversal {G : Type u} [Group G] (L K : Subgroup G) (T : Set G) : Prop :=
  T ⊆ L ∧ ∀ g ∈ L, ∃! σ ∈ T, σ⁻¹ * g ∈ K

lemma isLeftTransversal_def {G : Type u} [Group G] (L K : Subgroup G) (T : Set G) :
    IsLeftTransversal L K T = (T ⊆ L ∧ ∀ g ∈ L, ∃! σ ∈ T, σ⁻¹ * g ∈ K) := by rfl

/-- A left-coset transversal containing the identity element `1`. -/
@[expose]
def IsNormalizedLeftTransversal {G : Type u} [Group G] (L K : Subgroup G) (T : Set G) : Prop :=
  IsLeftTransversal L K T ∧ (1 : G) ∈ T

lemma isNormalizedLeftTransversal_def {G : Type u} [Group G] (L K : Subgroup G) (T : Set G) :
    IsNormalizedLeftTransversal L K T = (IsLeftTransversal L K T ∧ (1 : G) ∈ T) := by rfl

lemma isLeftTransversal_card_mul {G : Type u} [Group G] {L K : Subgroup G} {T : Set G}
    (hKL : K ≤ L) [Finite L] (hT : IsLeftTransversal L K T) :
    T.ncard * Nat.card K = Nat.card L := by
  have : Finite T := Finite.Set.subset (L : Set G) hT.1
  have : Finite K := Finite.Set.subset (L : Set G) hKL
  let f : T × K → L := fun p ↦ ⟨p.1.1 * p.2.1, L.mul_mem (hT.1 p.1.2) (hKL p.2.2)⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨t₁, ht₁⟩, ⟨k₁, hk₁⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨k₂, hk₂⟩⟩ heq
      have hmul : t₁ * k₁ = t₂ * k₂ := congrArg Subtype.val heq
      have hg : t₂ * k₂ ∈ L := L.mul_mem (hT.1 ht₂) (hKL hk₂)
      obtain ⟨_, _, huniq⟩ := hT.2 (t₂ * k₂) hg
      have ht₁_mem : t₁⁻¹ * (t₂ * k₂) ∈ K := by rw [← hmul]; simpa using hk₁
      have ht₂_mem : t₂⁻¹ * (t₂ * k₂) ∈ K := by simpa using hk₂
      have ht : t₁ = t₂ := (huniq t₁ ⟨ht₁, ht₁_mem⟩).trans (huniq t₂ ⟨ht₂, ht₂_mem⟩).symm
      subst ht
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext (mul_left_cancel hmul))
    · rintro ⟨g, hg⟩
      obtain ⟨σ, ⟨hσT, hσK⟩, _⟩ := hT.2 g hg
      exact ⟨(⟨σ, hσT⟩, ⟨σ⁻¹ * g, hσK⟩), Subtype.ext (mul_inv_cancel_left σ g)⟩
  have hcard : Nat.card (T × K) = Nat.card L := Nat.card_congr (Equiv.ofBijective f hbij)
  rw [Nat.card_prod, Nat.card_coe_set_eq] at hcard
  exact hcard

lemma isLeftTransversal_ncard_eq_relIndex {G : Type u} [Group G] {L K : Subgroup G} {T : Set G}
    (hKL : K ≤ L) [Finite L] (hT : IsLeftTransversal L K T) :
    T.ncard = K.relIndex L := by
  have : Finite K := Finite.Set.subset (L : Set G) hKL
  have h1 : T.ncard * Nat.card K = Nat.card L := isLeftTransversal_card_mul hKL hT
  have h2 : K.relIndex L * Nat.card K = Nat.card L := by
    have hinf : K ⊓ L = K := inf_eq_left.mpr hKL
    simpa [hinf] using Subgroup.relIndex_mul_card K L
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)

/-- Inverting a right predecessor transversal from `TauCeti.GroupTheory.Schreier` yields a
normalized left-coset transversal of `H` in `⊤`. -/
theorem isNormalizedLeftTransversal_of_isPredecessorTransversal {G : Type u} [Group G]
    {H : Subgroup G} {S R : Set G} (hR : H.IsPredecessorTransversal S R) :
    IsNormalizedLeftTransversal ⊤ H ((·⁻¹) '' R) := by
  refine ⟨⟨fun _ _ ↦ trivial, fun g _ ↦ ?_⟩, ⟨1, hR.one_mem, inv_one⟩⟩
  obtain ⟨⟨⟨k, hk⟩, ⟨r, hr⟩⟩, hkr⟩ := hR.isComplement.2 g⁻¹
  dsimp only at hkr
  refine ⟨r⁻¹, ⟨⟨r, hr, rfl⟩, ?_⟩, ?_⟩
  · have heq : (r⁻¹)⁻¹ * g = k⁻¹ := by
      rw [inv_inv]
      apply inv_injective
      rw [inv_inv, mul_inv_rev, ← hkr, mul_inv_cancel_right]
    rw [heq]
    exact H.inv_mem hk
  · rintro σ ⟨⟨r', hr', rfl⟩, hmem⟩
    have hk' : (r' * g)⁻¹ ∈ H := H.inv_mem (by simpa using hmem)
    have heq' : ((⟨(r' * g)⁻¹, hk'⟩ : H) : G) * (⟨r', hr'⟩ : R) = g⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    have hpair : ((⟨(r' * g)⁻¹, hk'⟩ : H), (⟨r', hr'⟩ : R)) = (⟨k, hk⟩, ⟨r, hr⟩) :=
      hR.isComplement.1 (heq'.trans hkr.symm)
    have hrr : r' = r := congrArg (fun p : H × R ↦ p.2.1) hpair
    dsimp only
    rw [hrr]

/-- Bridge from `TauCeti`'s `Subgroup.IsPredecessorTransversal` to `IsLeftTransversal`. -/
theorem isLeftTransversal_of_isPredecessorTransversal {G : Type u} [Group G]
    {H : Subgroup G} {S R : Set G} (hR : H.IsPredecessorTransversal S R) :
    IsLeftTransversal ⊤ H ((·⁻¹) '' R) :=
  (isNormalizedLeftTransversal_of_isPredecessorTransversal hR).1

/-- A Strong Generating Set (SGS) relative to a descending subgroup chain
`H 0 ≥ H 1 ≥ ... ≥ H m = ⊥` (`prelim.tex:121-122`). -/
@[expose]
def IsSGS {G : Type u} [Group G] {m : ℕ}
    (H : Fin (m + 1) → Subgroup G) (T : Fin m → Set G) : Prop :=
  Antitone H ∧ H ⟨m, Nat.lt_succ_self m⟩ = ⊥ ∧
    ∀ i : Fin m, IsLeftTransversal (H i.castSucc) (H i.succ) (T i)

lemma isSGS_def {G : Type u} [Group G] {m : ℕ}
    (H : Fin (m + 1) → Subgroup G) (T : Fin m → Set G) :
    IsSGS H T = (Antitone H ∧ H ⟨m, Nat.lt_succ_self m⟩ = ⊥ ∧
      ∀ i : Fin m, IsLeftTransversal (H i.castSucc) (H i.succ) (T i)) := by rfl

private lemma list_ofFn_prod_mem {G : Type u} [Group G] {m : ℕ} {K : Subgroup G}
    (f : Fin m → G) (hf : ∀ i, f i ∈ K) : (List.ofFn f).prod ∈ K := by
  induction m with
  | zero => simp [K.one_mem]
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact K.mul_mem (hf 0) (ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ))

/-- **Factorizing scheme (`prelim.tex:123`)**: every element `σ ∈ H 0` admits a unique
factorization as an ordered product of elements from `(T i)_{i < m}`. -/
theorem isSGS_unique_factorization {G : Type u} [Group G] :
    ∀ {m : ℕ} {H : Fin (m + 1) → Subgroup G} {T : Fin m → Set G},
      IsSGS H T → ∀ σ ∈ H 0,
        ∃! r : ∀ i : Fin m, T i, (List.ofFn (fun i ↦ (r i).1)).prod = σ
  | 0, H, T, ⟨_, hbot, _⟩, σ, hσ => by
    have hσ1 : σ = 1 := by
      have : H 0 = ⊥ := hbot
      rw [this, Subgroup.mem_bot] at hσ
      exact hσ
    exact ⟨fun i ↦ i.elim0, by simp [hσ1], fun r _ ↦ funext fun i ↦ i.elim0⟩
  | m + 1, H, T, ⟨hanti, hbot, hT⟩, σ, hσ => by
    let H' : Fin (m + 1) → Subgroup G := fun i ↦ H i.succ
    let T' : Fin m → Set G := fun i ↦ T i.succ
    have hSGS' : IsSGS H' T' :=
      ⟨fun i j hij ↦ hanti (Fin.succ_le_succ_iff.mpr hij), hbot, fun i ↦ hT i.succ⟩
    obtain ⟨t₀, ⟨ht₀T, ht₀H⟩, huniq₀⟩ := (hT 0).2 σ hσ
    obtain ⟨r', hr'prod, hr'uniq⟩ := isSGS_unique_factorization hSGS' (t₀⁻¹ * σ) ht₀H
    let r₀ : ∀ i : Fin (m + 1), T i := Fin.cases ⟨t₀, ht₀T⟩ r'
    refine ⟨r₀, ?_, ?_⟩
    · dsimp only
      rw [List.ofFn_succ, List.prod_cons]
      change t₀ * (List.ofFn (fun i ↦ (r' i).1)).prod = σ
      rw [hr'prod, mul_inv_cancel_left]
    · intro r hr
      rw [List.ofFn_succ, List.prod_cons] at hr
      have htail_mem : (List.ofFn (fun i : Fin m ↦ (r i.succ).1)).prod ∈ H 1 := by
        refine list_ofFn_prod_mem _ fun i ↦ ?_
        have hle : H i.succ.castSucc ≤ H 1 :=
          hanti (show (1 : Fin (m + 2)) ≤ i.succ.castSucc by change 1 ≤ i.val + 1; omega)
        exact hle ((hT i.succ).1 (r i.succ).2)
      have hr0_eq : (r 0).1 = t₀ :=
        huniq₀ (r 0).1 ⟨(r 0).2, by rw [← hr, inv_mul_cancel_left]; exact htail_mem⟩
      have htail_eq : (List.ofFn (fun i : Fin m ↦ (r i.succ).1)).prod = t₀⁻¹ * σ := by
        rw [← hr0_eq, ← hr, inv_mul_cancel_left]
      have hr_tail : (fun i : Fin m ↦ r i.succ) = r' := hr'uniq (fun i ↦ r i.succ) htail_eq
      funext i
      exact Fin.cases (Subtype.ext hr0_eq) (fun j ↦ congrFun hr_tail j) i

/-- **Order product formula (`prelim.tex:123`)**: `|H 0| = ∏ i, |T i|`. -/
theorem isSGS_card_eq_prod {G : Type u} [Group G] :
    ∀ {m : ℕ} {H : Fin (m + 1) → Subgroup G} {T : Fin m → Set G},
      IsSGS H T → [Finite (H 0)] → Nat.card (H 0) = ∏ i : Fin m, (T i).ncard
  | 0, H, _, ⟨_, hbot, _⟩, _ => by
    have : H 0 = ⊥ := hbot
    simp [this]
  | m + 1, H, T, ⟨hanti, hbot, hT⟩, _ => by
    let H' : Fin (m + 1) → Subgroup G := fun i ↦ H i.succ
    let T' : Fin m → Set G := fun i ↦ T i.succ
    have h10 : H 1 ≤ H 0 := hanti (Fin.zero_le 1)
    have : Finite (H' 0) := Finite.Set.subset (H 0 : Set G) h10
    have hSGS' : IsSGS H' T' :=
      ⟨fun i j hij ↦ hanti (Fin.succ_le_succ_iff.mpr hij), hbot, fun i ↦ hT i.succ⟩
    have hstep : (T 0).ncard * Nat.card (H 1) = Nat.card (H 0) :=
      isLeftTransversal_card_mul h10 (hT 0)
    have hih : Nat.card (H 1) = ∏ i : Fin m, (T i.succ).ncard :=
      isSGS_card_eq_prod hSGS'
    rw [Fin.prod_univ_succ, ← hih, hstep]

/-- Bridge to `TauCeti.GroupTheory.GroupAction.Stabilizer.Chain`: a family of orbit
representatives along `H.stabilizerChain b` forms an SGS when the `m`-th stabilizer is trivial
(`prelim.tex:193-195`). -/
theorem stabilizerChain_isSGS {G : Type u} [Group G] {α : Type v} [MulAction G α]
    (H : Subgroup G) (b : ℕ → α) {m : ℕ} (hm : H.stabilizerChain b m = ⊥)
    {T : Fin m → Set G}
    (hTle : ∀ i : Fin m, T i ⊆ H.stabilizerChain b i.val)
    (hTorbit : ∀ i : Fin m,
      MulAction.orbit (H.stabilizerChain b i.val) (b i.val) ⊆ (· • b i.val) '' T i)
    (hTinj : ∀ i : Fin m, Set.InjOn (· • b i.val) (T i)) :
    IsSGS (fun i : Fin (m + 1) ↦ H.stabilizerChain b i.val) T := by
  refine ⟨fun i j hij ↦ H.stabilizerChain_antitone b hij, hm, fun i ↦ ⟨hTle i, fun g hg ↦ ?_⟩⟩
  have horb : g • b i.val ∈ MulAction.orbit (H.stabilizerChain b i.val) (b i.val) :=
    ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨σ, hσT, hσeq⟩ := hTorbit i horb
  refine ⟨σ, ⟨hσT, ?_⟩, ?_⟩
  · exact (H.inv_mul_mem_stabilizerChain_succ_iff (hTle i hσT) hσeq).mpr hg
  · rintro σ' ⟨hσ'T, hσ'mem⟩
    dsimp only at hσ'mem
    rw [Fin.val_succ, Subgroup.stabilizerChain_succ] at hσ'mem
    have hact : σ' • b i.val = g • b i.val := by
      have h1 : (σ'⁻¹ * g) • b i.val = b i.val := hσ'mem.2
      rw [mul_smul] at h1
      simpa [smul_smul] using (congrArg (σ' • ·) h1).symm
    exact hTinj i hσ'T hσT (hact.trans hσeq.symm)

/-- Every terminating stabilizer chain `H.stabilizerChain b` admits a normalized SGS. -/
theorem stabilizerChain_exists_isSGS {G : Type u} [Group G] {α : Type v} [MulAction G α]
    (H : Subgroup G) (b : ℕ → α) {m : ℕ} (hm : H.stabilizerChain b m = ⊥) :
    ∃ T : Fin m → Set G,
      IsSGS (fun i : Fin (m + 1) ↦ H.stabilizerChain b i.val) T ∧
        ∀ i : Fin m, (1 : G) ∈ T i := by
  classical
  let pick : ∀ (i : Fin m), α → G := fun i x ↦
    if x = b i.val then 1
    else if h : ∃ g ∈ H.stabilizerChain b i.val, g • b i.val = x then h.choose else 1
  let T : Fin m → Set G := fun i ↦
    pick i '' MulAction.orbit (H.stabilizerChain b i.val) (b i.val)
  have hpick_mem : ∀ (i : Fin m) {x : α},
      x ∈ MulAction.orbit (H.stabilizerChain b i.val) (b i.val) →
      pick i x ∈ H.stabilizerChain b i.val ∧ pick i x • b i.val = x := by
    intro i x hx
    dsimp only [pick]
    split_ifs with hxb hex
    · exact ⟨(H.stabilizerChain b i.val).one_mem, by simp [hxb]⟩
    · exact hex.choose_spec
    · obtain ⟨⟨g, hg⟩, hgx⟩ := hx
      exact False.elim (hex ⟨g, hg, hgx⟩)
  refine ⟨T, stabilizerChain_isSGS H b hm ?_ ?_ ?_, ?_⟩
  · rintro i g ⟨x, hx, rfl⟩; exact (hpick_mem i hx).1
  · intro i x hx; exact ⟨pick i x, ⟨x, hx, rfl⟩, (hpick_mem i hx).2⟩
  · rintro i _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ heq
    dsimp only at heq
    have hx : x₁ = x₂ := by rw [← (hpick_mem i hx₁).2, ← (hpick_mem i hx₂).2, heq]
    rw [hx]
  · intro i; exact ⟨b i.val, MulAction.mem_orbit_self _, by simp [pick]⟩

/-! ### Sifting Procedure (`alg:sift`) and Partial SGS Invariants -/

/-- Output of the sifting procedure (`alg:sift`, `prelim.tex:127-148`). -/
inductive SiftResult (G : Type u) : Type u
  | accepted
  | failed (residue : G) (level : ℕ)
  deriving DecidableEq

/-- A partial SGS relative to a descending chain `H`: each `T i ⊆ H i` contains `1` and has
pairwise distinct `H (i + 1)`-cosets. -/
@[expose]
def IsPartialSGS {G : Type u} [Group G] {m : ℕ}
    (H : Fin (m + 1) → Subgroup G) (T : Fin m → Finset G) : Prop :=
  Antitone H ∧
    (∀ i : Fin m, (T i : Set G) ⊆ H i.castSucc) ∧
    (∀ i : Fin m, (1 : G) ∈ T i) ∧
    (∀ i : Fin m, ∀ σ₁ ∈ T i, ∀ σ₂ ∈ T i, σ₁⁻¹ * σ₂ ∈ H i.succ → σ₁ = σ₂)

lemma isPartialSGS_def {G : Type u} [Group G] {m : ℕ}
    (H : Fin (m + 1) → Subgroup G) (T : Fin m → Finset G) :
    IsPartialSGS H T = (Antitone H ∧
      (∀ i : Fin m, (T i : Set G) ⊆ H i.castSucc) ∧
      (∀ i : Fin m, (1 : G) ∈ T i) ∧
      (∀ i : Fin m, ∀ σ₁ ∈ T i, ∀ σ₂ ∈ T i, σ₁⁻¹ * σ₂ ∈ H i.succ → σ₁ = σ₂)) := by rfl

/-- Ordered suffix product `T_k · T_{k + 1} · ... · T_{m - 1}` (with `SuffixProdSet T m = {1}`). -/
@[expose]
def SuffixProdSet {G : Type u} [Group G] {m : ℕ}
    (T : Fin m → Finset G) (k : ℕ) : Set G :=
  if h : k < m then
    {g | ∃ t ∈ T ⟨k, h⟩, ∃ u ∈ SuffixProdSet T (k + 1), g = t * u}
  else
    {1}
termination_by m - k

lemma mem_suffixProdSet_of_lt {G : Type u} [Group G] {m : ℕ}
    {T : Fin m → Finset G} {k : ℕ} (h : k < m) {g : G} :
    g ∈ SuffixProdSet T k ↔ ∃ t ∈ T ⟨k, h⟩, ∃ u ∈ SuffixProdSet T (k + 1), g = t * u := by
  rw [SuffixProdSet]; simp [h]

lemma mem_suffixProdSet_of_ge {G : Type u} [Group G] {m : ℕ}
    {T : Fin m → Finset G} {k : ℕ} (h : m ≤ k) {g : G} :
    g ∈ SuffixProdSet T k ↔ g = 1 := by
  rw [SuffixProdSet]; simp [Nat.not_lt.mpr h]

lemma suffixProdSet_mono {G : Type u} [Group G] {m : ℕ}
    {T T' : Fin m → Finset G} (hsub : ∀ i, T i ⊆ T' i) :
    ∀ k, SuffixProdSet T k ⊆ SuffixProdSet T' k := by
  intro k g hg
  by_cases h : k < m
  · rw [mem_suffixProdSet_of_lt h] at hg ⊢
    rcases hg with ⟨t, ht, u, hu, rfl⟩
    exact ⟨t, hsub ⟨k, h⟩ ht, u, suffixProdSet_mono hsub (k + 1) hu, rfl⟩
  · rw [mem_suffixProdSet_of_ge (Nat.le_of_not_lt h)] at hg ⊢
    exact hg
termination_by k => m - k

lemma one_mem_suffixProdSet {G : Type u} [Group G] {m : ℕ}
    {T : Fin m → Finset G} (h1 : ∀ i, (1 : G) ∈ T i) :
    ∀ k, (1 : G) ∈ SuffixProdSet T k := by
  intro k
  by_cases h : k < m
  · rw [mem_suffixProdSet_of_lt h]
    exact ⟨1, h1 ⟨k, h⟩, 1, one_mem_suffixProdSet h1 (k + 1), (mul_one 1).symm⟩
  · rw [mem_suffixProdSet_of_ge (Nat.le_of_not_lt h)]
termination_by k => m - k

lemma suffixProdSet_subset_H {G : Type u} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G}
    (hanti : Antitone H) (hTle : ∀ i : Fin m, (T i : Set G) ⊆ H i.castSucc) :
    ∀ k (hk : k ≤ m), SuffixProdSet T k ⊆ H ⟨k, Nat.lt_succ_of_le hk⟩ := by
  intro k hk g hg
  by_cases h : k < m
  · rw [mem_suffixProdSet_of_lt h] at hg
    rcases hg with ⟨t, ht, u, hu, rfl⟩
    have hle : H ⟨k + 1, Nat.succ_lt_succ h⟩ ≤ H ⟨k, Nat.lt_succ_of_le hk⟩ :=
      hanti (show (⟨k, _⟩ : Fin (m + 1)) ≤ ⟨k + 1, _⟩ by change k ≤ k + 1; omega)
    exact (H _).mul_mem (hTle ⟨k, h⟩ ht) (hle (suffixProdSet_subset_H hanti hTle (k + 1) h hu))
  · rw [mem_suffixProdSet_of_ge (Nat.le_of_not_lt h)] at hg
    exact hg ▸ (H _).one_mem
termination_by k => m - k

lemma mem_suffixProdSet_of_mem_T {G : Type u} [Group G] {m : ℕ}
    {T : Fin m → Finset G} (h1 : ∀ i, (1 : G) ∈ T i) {j : Fin m} {t : G} (ht : t ∈ T j) :
    ∀ k, k ≤ j.val → t ∈ SuffixProdSet T k := by
  intro k hkj
  have hk : k < m := lt_of_le_of_lt hkj j.isLt
  rw [mem_suffixProdSet_of_lt hk]
  by_cases heq : k = j.val
  · subst heq
    exact ⟨t, ht, 1, one_mem_suffixProdSet h1 (j.val + 1), (mul_one t).symm⟩
  · exact ⟨1, h1 ⟨k, hk⟩, t, mem_suffixProdSet_of_mem_T h1 ht (k + 1) (by omega), (one_mul t).symm⟩
termination_by k => m - k

lemma mul_mem_suffixProdSet_of_lt {G : Type u} [Group G] {m : ℕ}
    {T : Fin m → Finset G} (h1 : ∀ i, (1 : G) ∈ T i)
    {a b : Fin m} (hab : a < b) {x y : G} (hx : x ∈ T a) (hy : y ∈ T b) :
    ∀ k, k ≤ a.val → x * y ∈ SuffixProdSet T k := by
  intro k hka
  have hk : k < m := lt_of_le_of_lt hka a.isLt
  rw [mem_suffixProdSet_of_lt hk]
  by_cases heq : k = a.val
  · subst heq
    exact ⟨x, hx, y, mem_suffixProdSet_of_mem_T h1 hy (a.val + 1) hab, rfl⟩
  · exact ⟨1, h1 ⟨k, hk⟩, x * y, mul_mem_suffixProdSet_of_lt h1 hab hx hy (k + 1) (by omega),
      (one_mul _).symm⟩
termination_by k => m - k

private def uniqueChoose {α : Type u} (s : Finset α) (hc : s.card = 1) : α :=
  s.choose (fun _ ↦ True) (by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    exact ⟨a, by simp [ha], fun b hb ↦ by rw [ha, Finset.mem_singleton] at hb; exact hb.1⟩)

private lemma uniqueChoose_mem {α : Type u} (s : Finset α) (hc : s.card = 1) :
    uniqueChoose s hc ∈ s :=
  Finset.choose_mem (fun _ ↦ True) s _

/-- Inner loop of the sifting procedure (`alg:sift`) starting from level `i ≤ m`. -/
def siftFrom {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    (T : Fin m → Finset G) (inH : Fin m → G → Bool)
    (i : ℕ) (_hi : i ≤ m) (g : G) : SiftResult G :=
  if h : i < m then
    let cands := (T ⟨i, h⟩).filter (fun σ ↦ inH ⟨i, h⟩ (σ⁻¹ * g) = true)
    if hc : cands.card = 1 then
      siftFrom T inH (i + 1) h ((uniqueChoose cands hc)⁻¹ * g)
    else
      .failed g i
  else
    if g = 1 then .accepted else .failed g m
termination_by m - i

lemma siftFrom_of_lt_eq_one {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    (T : Fin m → Finset G) (inH : Fin m → G → Bool) {i : ℕ} (hi : i ≤ m) (h : i < m)
    (g : G) {τ₀ : G}
    (hmem : τ₀ ∈ T ⟨i, h⟩) (hin : inH ⟨i, h⟩ (τ₀⁻¹ * g) = true)
    (huniq : ∀ τ ∈ T ⟨i, h⟩, inH ⟨i, h⟩ (τ⁻¹ * g) = true → τ = τ₀) :
    siftFrom T inH i hi g = siftFrom T inH (i + 1) h (τ₀⁻¹ * g) := by
  conv_lhs => unfold siftFrom
  have hc_eq : (T ⟨i, h⟩).filter (fun σ ↦ inH ⟨i, h⟩ (σ⁻¹ * g) = true) = {τ₀} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ huniq σ h1 h2, fun hσ ↦ hσ ▸ ⟨hmem, hin⟩⟩
  have hc : ((T ⟨i, h⟩).filter (fun σ ↦ inH ⟨i, h⟩ (σ⁻¹ * g) = true)).card = 1 := by
    rw [hc_eq]; exact Finset.card_singleton τ₀
  simp only [h, hc, ↓reduceDIte]
  have hm : uniqueChoose _ hc ∈ ({τ₀} : Finset G) := hc_eq ▸ uniqueChoose_mem _ hc
  rw [Finset.mem_singleton.mp hm]

lemma siftFrom_of_lt_card_ne_one {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    (T : Fin m → Finset G) (inH : Fin m → G → Bool) {i : ℕ} (hi : i ≤ m) (h : i < m)
    (g : G) (hc : ((T ⟨i, h⟩).filter (fun σ ↦ inH ⟨i, h⟩ (σ⁻¹ * g) = true)).card ≠ 1) :
    siftFrom T inH i hi g = .failed g i := by
  unfold siftFrom
  simp [h, hc]

lemma siftFrom_of_not_lt {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    (T : Fin m → Finset G) (inH : Fin m → G → Bool) {i : ℕ} (hi : i ≤ m) (h : ¬ i < m)
    (g : G) :
    siftFrom T inH i hi g = if g = 1 then .accepted else .failed g m := by
  unfold siftFrom
  simp [h]

/-- **Sifting procedure (`alg:sift`, `prelim.tex:127-148`)**: iteratively strips off the unique
matching coset representative `σ ∈ T_λ` with `σ⁻¹ * g ∈ H_{λ + 1}` for `λ = 0, ..., m - 1`,
returning `.accepted` iff the final residue is `1`, and `.failed g λ` otherwise. -/
@[expose]
def sift {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    (T : Fin m → Finset G) (inH : Fin m → G → Bool) (τ : G) : SiftResult G :=
  siftFrom T inH 0 (Nat.zero_le m) τ

private lemma siftFrom_accepted_mem_suffixProdSet {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    {T : Fin m → Finset G} {inH : Fin m → G → Bool} :
    ∀ (i : ℕ) (hi : i ≤ m) (g : G),
      siftFrom T inH i hi g = .accepted → g ∈ SuffixProdSet T i := by
  intro i hi g hacc
  unfold siftFrom at hacc
  by_cases h : i < m
  · simp only [h, ↓reduceDIte] at hacc
    set cands := (T ⟨i, h⟩).filter (fun σ ↦ inH ⟨i, h⟩ (σ⁻¹ * g) = true)
    by_cases hc : cands.card = 1
    · simp only [hc, ↓reduceDIte] at hacc
      set σ := uniqueChoose cands hc
      have hσT : σ ∈ T ⟨i, h⟩ := (Finset.mem_filter.mp (uniqueChoose_mem cands hc)).1
      have hu := siftFrom_accepted_mem_suffixProdSet (i + 1) h (σ⁻¹ * g) hacc
      rw [mem_suffixProdSet_of_lt h]
      exact ⟨σ, hσT, σ⁻¹ * g, hu, (mul_inv_cancel_left σ g).symm⟩
    · simp only [hc, ↓reduceDIte] at hacc
      cases hacc
  · simp only [h, ↓reduceDIte] at hacc
    by_cases hg1 : g = 1
    · rw [mem_suffixProdSet_of_ge (Nat.le_of_not_lt h)]
      exact hg1
    · simp only [hg1, ↓reduceIte] at hacc
      cases hacc
termination_by i => m - i

/-- If `sift` accepts `τ`, then `τ` belongs to the ordered product `T_0 · ... · T_{m - 1}`. -/
lemma sift_accepted_mem_suffixProdSet {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    {T : Fin m → Finset G} {inH : Fin m → G → Bool} {τ : G}
    (hacc : sift T inH τ = .accepted) : τ ∈ SuffixProdSet T 0 :=
  siftFrom_accepted_mem_suffixProdSet 0 (Nat.zero_le m) τ hacc

private lemma filter_card_le_one_of_partial {G : Type u} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} {inH : Fin m → G → Bool}
    (hpart : IsPartialSGS H T) (hinH : ∀ i g, inH i g = true ↔ g ∈ H i.succ)
    (i : Fin m) (g : G) :
    ((T i).filter (fun σ ↦ inH i (σ⁻¹ * g) = true)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro σ₁ h₁ σ₂ h₂
  rw [Finset.mem_filter] at h₁ h₂
  have hm₁ : σ₁⁻¹ * g ∈ H i.succ := (hinH i _).mp h₁.2
  have hm₂ : σ₂⁻¹ * g ∈ H i.succ := (hinH i _).mp h₂.2
  have hprod : σ₁⁻¹ * σ₂ ∈ H i.succ := by
    have heq : σ₁⁻¹ * σ₂ = (σ₁⁻¹ * g) * (σ₂⁻¹ * g)⁻¹ := by group
    rw [heq]
    exact (H i.succ).mul_mem hm₁ ((H i.succ).inv_mem hm₂)
  exact hpart.2.2.2 i σ₁ h₁.1 σ₂ h₂.1 hprod

private lemma siftFrom_failed_invariant {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} {inH : Fin m → G → Bool}
    (hpart : IsPartialSGS H T) (hinH : ∀ i g, inH i g = true ↔ g ∈ H i.succ) :
    ∀ (i : ℕ) (hi : i ≤ m) (g : G), g ∈ H ⟨i, Nat.lt_succ_of_le hi⟩ →
      ∀ (r : G) (lvl : ℕ), siftFrom T inH i hi g = .failed r lvl →
        (∃ hlvl : lvl < m,
          r ∈ H ⟨lvl, Nat.lt_succ_of_lt hlvl⟩ ∧
          (∀ σ ∈ T ⟨lvl, hlvl⟩, σ⁻¹ * r ∉ H ⟨lvl + 1, Nat.succ_lt_succ hlvl⟩) ∧
          g ∈ SuffixProdSet (Function.update T ⟨lvl, hlvl⟩ (insert r (T ⟨lvl, hlvl⟩))) i) ∨
        (lvl = m ∧ r ∈ H ⟨m, Nat.lt_succ_self m⟩ ∧ r ≠ 1) := by
  intro i hi g hg r lvl hfail
  unfold siftFrom at hfail
  by_cases h : i < m
  · simp only [h, ↓reduceDIte] at hfail
    set cands := (T ⟨i, h⟩).filter (fun σ ↦ inH ⟨i, h⟩ (σ⁻¹ * g) = true)
    by_cases hc : cands.card = 1
    · simp only [hc, ↓reduceDIte] at hfail
      set σ := uniqueChoose cands hc
      have hσc : σ ∈ cands := uniqueChoose_mem cands hc
      have hσT : σ ∈ T ⟨i, h⟩ := (Finset.mem_filter.mp hσc).1
      have hσH : σ⁻¹ * g ∈ H ⟨i + 1, Nat.succ_lt_succ h⟩ :=
        (hinH ⟨i, h⟩ _).mp (Finset.mem_filter.mp hσc).2
      rcases siftFrom_failed_invariant hpart hinH (i + 1) h (σ⁻¹ * g) hσH r lvl hfail with
          ⟨hlvl, hrH, hr_new, hprod⟩ | hbot_fail
      · refine Or.inl ⟨hlvl, hrH, hr_new, ?_⟩
        rw [mem_suffixProdSet_of_lt h]
        refine ⟨σ, ?_, σ⁻¹ * g, hprod, (mul_inv_cancel_left σ g).symm⟩
        by_cases heq : (⟨i, h⟩ : Fin m) = ⟨lvl, hlvl⟩
        · rw [heq, Function.update_self]
          exact Finset.mem_insert_of_mem (heq ▸ hσT)
        · rw [Function.update_of_ne heq]
          exact hσT
      · exact Or.inr hbot_fail
    · simp only [hc, ↓reduceDIte] at hfail
      injection hfail with hr_eq hlvl_eq
      subst hr_eq; subst hlvl_eq
      have hle : cands.card ≤ 1 := filter_card_le_one_of_partial hpart hinH ⟨i, h⟩ g
      have hempty : cands = ∅ := Finset.card_eq_zero.mp (by omega)
      refine Or.inl ⟨h, hg, ?_, ?_⟩
      · intro σ hσT hmem
        have : σ ∈ cands := Finset.mem_filter.mpr ⟨hσT, (hinH ⟨i, h⟩ _).mpr hmem⟩
        rw [hempty] at this
        exact Finset.notMem_empty σ this
      · rw [mem_suffixProdSet_of_lt h]
        refine ⟨g, by rw [Function.update_self]; exact Finset.mem_insert_self g _, 1, ?_,
          (mul_one g).symm⟩
        refine one_mem_suffixProdSet (fun j ↦ ?_) (i + 1)
        by_cases heq : j = ⟨i, h⟩
        · rw [heq, Function.update_self]; exact Finset.mem_insert_of_mem (hpart.2.2.1 _)
        · rw [Function.update_of_ne heq]; exact hpart.2.2.1 j
  · simp only [h, ↓reduceDIte] at hfail
    by_cases hg1 : g = 1
    · simp only [hg1, ↓reduceIte] at hfail; cases hfail
    · simp only [hg1, ↓reduceIte] at hfail
      injection hfail with hr_eq hlvl_eq
      subst hr_eq; subst hlvl_eq
      have him : i = m := Nat.le_antisymm hi (Nat.le_of_not_lt h)
      subst him
      exact Or.inr ⟨rfl, hg, hg1⟩
termination_by i => m - i

/-- **Sifting loop invariant (`alg:sift`, `prelim.tex:138`)**: for a full SGS `(H, T)`, if
`g ∈ H i` then `siftFrom` accepts `g`. -/
lemma sift_loop_invariant {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} {inH : Fin m → G → Bool}
    (hSGS : IsSGS H (fun i ↦ (T i : Set G))) (hinH : ∀ i g, inH i g = true ↔ g ∈ H i.succ) :
    ∀ (i : ℕ) (hi : i ≤ m) (g : G), g ∈ H ⟨i, Nat.lt_succ_of_le hi⟩ →
      siftFrom T inH i hi g = .accepted := by
  intro i hi g hg
  unfold siftFrom
  by_cases h : i < m
  · simp only [h, ↓reduceDIte]
    set cands := (T ⟨i, h⟩).filter (fun σ ↦ inH ⟨i, h⟩ (σ⁻¹ * g) = true)
    have hc : cands.card = 1 := by
      obtain ⟨σ, ⟨hσT, hσH⟩, huniq⟩ := (hSGS.2.2 ⟨i, h⟩).2 g hg
      rw [Finset.card_eq_one]
      refine ⟨σ, Finset.ext fun x ↦ ?_⟩
      simp only [cands, Finset.mem_filter, Finset.mem_singleton, hinH]
      exact ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ ⟨hσT, hσH⟩⟩
    simp only [hc, ↓reduceDIte]
    have hσH : (uniqueChoose cands hc)⁻¹ * g ∈ H ⟨i + 1, Nat.succ_lt_succ h⟩ :=
      (hinH ⟨i, h⟩ _).mp (Finset.mem_filter.mp (uniqueChoose_mem cands hc)).2
    exact sift_loop_invariant hSGS hinH (i + 1) h _ hσH
  · simp only [h, ↓reduceDIte]
    have him : i = m := Nat.le_antisymm hi (Nat.le_of_not_lt h)
    subst him
    rw [hSGS.2.1, Subgroup.mem_bot] at hg
    simp [hg]
termination_by i => m - i

/-- **Sifting correctness (`alg:sift`, `prelim.tex:132`)**: for a full SGS `(H, T)`,
`sift T inH τ = .accepted ↔ τ ∈ H 0`. -/
theorem sift_accepted_iff {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} {inH : Fin m → G → Bool}
    (hSGS : IsSGS H (fun i ↦ (T i : Set G))) (hinH : ∀ i g, inH i g = true ↔ g ∈ H i.succ)
    (τ : G) :
    sift T inH τ = .accepted ↔ τ ∈ H 0 :=
  ⟨fun hacc ↦ suffixProdSet_subset_H hSGS.1 (fun i ↦ (hSGS.2.2 i).1) 0 (Nat.zero_le m)
      (sift_accepted_mem_suffixProdSet hacc),
   fun hτ ↦ sift_loop_invariant hSGS hinH 0 (Nat.zero_le m) τ hτ⟩

/-- **Partial-SGS failure specification (`alg:sift`, `prelim.tex:132-147`)**: if `(H, T)` is a
partial SGS and `τ ∈ H 0`, then `sift T inH τ = .failed g λ` implies either `λ < m` with
`g ∈ H λ` representing a new `H (λ + 1)`-coset, or `λ = m` with `g ∈ H m` and `g ≠ 1`. -/
theorem sift_failed_spec {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} {inH : Fin m → G → Bool}
    (hpart : IsPartialSGS H T) (hinH : ∀ i g, inH i g = true ↔ g ∈ H i.succ)
    {τ g : G} (hτ : τ ∈ H 0) {lvl : ℕ} (hfail : sift T inH τ = .failed g lvl) :
    (∃ hlvl : lvl < m,
      g ∈ H ⟨lvl, Nat.lt_succ_of_lt hlvl⟩ ∧
      ∀ σ ∈ T ⟨lvl, hlvl⟩, σ⁻¹ * g ∉ H ⟨lvl + 1, Nat.succ_lt_succ hlvl⟩) ∨
    (lvl = m ∧ g ∈ H ⟨m, Nat.lt_succ_self m⟩ ∧ g ≠ 1) := by
  rcases siftFrom_failed_invariant hpart hinH 0 (Nat.zero_le m) τ hτ g lvl hfail with
      ⟨hlvl, hgH, hg_new, _⟩ | hbot_fail
  · exact Or.inl ⟨hlvl, hgH, hg_new⟩
  · exact Or.inr hbot_fail

/-! ### Adequacy, Construction Procedure (`alg:sgs_cons`), and Accessibility -/

/-- Structural part of **Definition (`def:adequacy`, `prelim.tex:150-158`)**: a descending chain
`H_0 ≥ H_1 ≥ ... ≥ H_m` with `m < n^k` and `[H_i : H_{i + 1}] ≤ n^k` for all `i < m`. -/
@[expose]
def IsKAdequateChain {G : Type u} [Group G] (n k : ℕ) {m : ℕ}
    (H : Fin (m + 1) → Subgroup G) : Prop :=
  Antitone H ∧ m < n ^ k ∧ ∀ i : Fin m, (H i.succ).relIndex (H i.castSucc) ≤ n ^ k

lemma isKAdequateChain_def {G : Type u} [Group G] (n k : ℕ) {m : ℕ}
    (H : Fin (m + 1) → Subgroup G) :
    IsKAdequateChain n k H =
      (Antitone H ∧ m < n ^ k ∧ ∀ i : Fin m, (H i.succ).relIndex (H i.castSucc) ≤ n ^ k) := by
  rfl

lemma mem_suffixProdSet_of_mem_H {G : Type u} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} (hpart : IsPartialSGS H T) :
    ∀ k (hk : k ≤ m) {g : G}, g ∈ SuffixProdSet T 0 → g ∈ H ⟨k, Nat.lt_succ_of_le hk⟩ →
      g ∈ SuffixProdSet T k
  | 0, _, _, hg, _ => hg
  | k + 1, hk, g, hg0, hgH => by
    have hk_lt : k < m := hk
    have hle : H ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ ≤ H ⟨k, Nat.lt_succ_of_lt hk_lt⟩ :=
      hpart.1 (show (⟨k, _⟩ : Fin (m + 1)) ≤ ⟨k + 1, _⟩ by change k ≤ k + 1; omega)
    have hgk := mem_suffixProdSet_of_mem_H hpart k (Nat.le_of_lt hk_lt) hg0 (hle hgH)
    rw [mem_suffixProdSet_of_lt hk_lt] at hgk
    rcases hgk with ⟨t, htT, u, hu, rfl⟩
    have huH : u ∈ H ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ :=
      suffixProdSet_subset_H hpart.1 hpart.2.1 (k + 1) hk_lt hu
    have ht1 : t⁻¹ * 1 ∈ H ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ := by
      have heq : t⁻¹ * 1 = u * (t * u)⁻¹ := by group
      rw [heq]; exact (H _).mul_mem huH ((H _).inv_mem hgH)
    have ht_eq : t = 1 := hpart.2.2.2 ⟨k, hk_lt⟩ t htT 1 (hpart.2.2.1 ⟨k, hk_lt⟩) ht1
    simpa [ht_eq] using hu

lemma suffixProdSet_mul_T_of_lt {G : Type u} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G}
    (hpart : IsPartialSGS H T)
    (hsat : ∀ a b : Fin m, ∀ x ∈ T a, ∀ y ∈ T b, x * y ∈ SuffixProdSet T 0)
    {k : ℕ} (hlt : k < m)
    (hih : ∀ u ∈ SuffixProdSet T (k + 1), ∀ v ∈ SuffixProdSet T (k + 1),
      u * v ∈ SuffixProdSet T (k + 1)) :
    ∀ r, r ≤ m → k < r →
      ∀ w ∈ SuffixProdSet T r, ∀ t ∈ T ⟨k, hlt⟩, w * t ∈ SuffixProdSet T k := by
  intro r _ hkr w hw t ht
  by_cases hrlt : r < m
  · rw [mem_suffixProdSet_of_lt hrlt] at hw
    rcases hw with ⟨s, hsT, w', hw', rfl⟩
    have hw't := suffixProdSet_mul_T_of_lt hpart hsat hlt hih (r + 1) hrlt (by omega) w' hw' t ht
    rw [mem_suffixProdSet_of_lt hlt] at hw't
    rcases hw't with ⟨t', ht'T, w'', hw'', heq⟩
    have hsH : s ∈ H ⟨k, Nat.lt_succ_of_lt hlt⟩ :=
      hpart.1 (show (⟨k, _⟩ : Fin (m + 1)) ≤ ⟨r, Nat.lt_succ_of_lt hrlt⟩ by
        change k ≤ r; omega) (hpart.2.1 ⟨r, hrlt⟩ hsT)
    have hst'k : s * t' ∈ SuffixProdSet T k :=
      mem_suffixProdSet_of_mem_H hpart k (Nat.le_of_lt hlt)
        (hsat ⟨r, hrlt⟩ ⟨k, hlt⟩ s hsT t' ht'T) ((H _).mul_mem hsH (hpart.2.1 ⟨k, hlt⟩ ht'T))
    rw [mem_suffixProdSet_of_lt hlt] at hst'k ⊢
    rcases hst'k with ⟨t'', ht''T, w''', hw''', hst_eq⟩
    refine ⟨t'', ht''T, w''' * w'', hih w''' hw''' w'' hw'', ?_⟩
    rw [mul_assoc, heq, ← mul_assoc, hst_eq, mul_assoc]
  · rw [mem_suffixProdSet_of_ge (Nat.le_of_not_lt hrlt)] at hw
    rw [hw, one_mul, mem_suffixProdSet_of_lt hlt]
    exact ⟨t, ht, 1, one_mem_suffixProdSet hpart.2.2.1 (k + 1), (mul_one t).symm⟩
termination_by r => m - r

lemma suffixProdSet_mul_closed {G : Type u} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G}
    (hpart : IsPartialSGS H T)
    (hsat : ∀ a b : Fin m, ∀ x ∈ T a, ∀ y ∈ T b, x * y ∈ SuffixProdSet T 0) :
    ∀ k, k ≤ m → ∀ u ∈ SuffixProdSet T k, ∀ v ∈ SuffixProdSet T k,
      u * v ∈ SuffixProdSet T k := by
  intro k hk
  by_cases hlt : k < m
  · have hih := suffixProdSet_mul_closed hpart hsat (k + 1) hlt
    have hright_k : ∀ z ∈ SuffixProdSet T k, ∀ t ∈ T ⟨k, hlt⟩, z * t ∈ SuffixProdSet T k := by
      intro z hz t ht
      rw [mem_suffixProdSet_of_lt hlt] at hz
      rcases hz with ⟨t', ht'T, w, hw, rfl⟩
      have hwt := suffixProdSet_mul_T_of_lt hpart hsat hlt hih (k + 1) hlt (Nat.lt_succ_self k)
        w hw t ht
      rw [mem_suffixProdSet_of_lt hlt] at hwt
      rcases hwt with ⟨t'', ht''T, w', hw', heq⟩
      have httk : t' * t'' ∈ SuffixProdSet T k :=
        mem_suffixProdSet_of_mem_H hpart k hk (hsat ⟨k, hlt⟩ ⟨k, hlt⟩ t' ht'T t'' ht''T)
          ((H _).mul_mem (hpart.2.1 ⟨k, hlt⟩ ht'T) (hpart.2.1 ⟨k, hlt⟩ ht''T))
      rw [mem_suffixProdSet_of_lt hlt] at httk ⊢
      rcases httk with ⟨t''', ht'''T, w'', hw'', htt_eq⟩
      refine ⟨t''', ht'''T, w'' * w', hih w'' hw'' w' hw', ?_⟩
      rw [mul_assoc, heq, ← mul_assoc, htt_eq, mul_assoc]
    intro u hu v hv
    rw [mem_suffixProdSet_of_lt hlt] at hv
    rcases hv with ⟨t, htT, w, hw, rfl⟩
    have hut := hright_k u hu t htT
    rw [mem_suffixProdSet_of_lt hlt] at hut ⊢
    rcases hut with ⟨t', ht'T, w', hw', heq⟩
    refine ⟨t', ht'T, w' * w, hih w' hw' w hw, ?_⟩
    rw [← mul_assoc, heq, mul_assoc]
  · intro u hu v hv
    rw [mem_suffixProdSet_of_ge (Nat.le_of_not_lt hlt)] at hu hv ⊢
    simp [hu, hv]
termination_by k => m - k

private lemma inv_mem_of_mul_closed_finite {G : Type u} [Group G] {K : Subgroup G} [Finite K]
    {M : Set G} (hMsub : M ⊆ K) (h1 : (1 : G) ∈ M) (hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M)
    {x : G} (hx : x ∈ M) : x⁻¹ ∈ M := by
  have hpow : ∀ n : ℕ, x ^ n ∈ M := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x, hMsub hx⟩ : K))
  have hxnG : x ^ n = 1 := by simpa using congrArg Subtype.val hxn
  have hinv : x⁻¹ = x ^ (n - 1) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hn, hxnG]
  exact hinv ▸ hpow (n - 1)

private lemma partialSGS_update {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} (hpart : IsPartialSGS H T)
    (i : Fin m) {g : G} (hgH : g ∈ H i.castSucc)
    (hg_new : ∀ σ ∈ T i, σ⁻¹ * g ∉ H i.succ) :
    IsPartialSGS H (Function.update T i (insert g (T i))) ∧ g ∉ T i := by
  have hgnot : g ∉ T i := fun hgT ↦ hg_new g hgT (by simp [(H i.succ).one_mem])
  refine ⟨⟨hpart.1, ?_, ?_, ?_⟩, hgnot⟩
  · intro j x hx
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, Finset.mem_coe, Finset.mem_insert] at hx
      exact hx.elim (· ▸ hgH) (fun h ↦ hpart.2.1 j h)
    · rw [Function.update_of_ne hji] at hx; exact hpart.2.1 j hx
  · intro j
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]; exact Finset.mem_insert_of_mem (hpart.2.2.1 j)
    · rw [Function.update_of_ne hji]; exact hpart.2.2.1 j
  · intro j σ₁ h₁ σ₂ h₂ hmem
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, Finset.mem_insert] at h₁ h₂
      rcases h₁ with rfl | h₁T <;> rcases h₂ with rfl | h₂T
      · rfl
      · exact False.elim (hg_new σ₂ h₂T (by simpa using (H j.succ).inv_mem hmem))
      · exact False.elim (hg_new σ₁ h₁T hmem)
      · exact hpart.2.2.2 j σ₁ h₁T σ₂ h₂T hmem
    · rw [Function.update_of_ne hji] at h₁ h₂
      exact hpart.2.2.2 j σ₁ h₁ σ₂ h₂ hmem

private lemma sumCard_le_bound {G : Type u} [Group G] {m : ℕ}
    {H : Fin (m + 1) → Subgroup G} {T : Fin m → Finset G} [Finite (H 0)]
    (hpart : IsPartialSGS H T) :
    (∑ i : Fin m, (T i).card) ≤ m * Nat.card (H 0) := by
  have hle : ∀ i : Fin m, (T i).card ≤ Nat.card (H 0) := fun i ↦ by
    have hsub : (T i : Set G) ⊆ (H 0 : Set G) :=
      (hpart.2.1 i).trans (hpart.1 (Fin.zero_le i.castSucc))
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at hnc
  calc ∑ i : Fin m, (T i).card
      ≤ ∑ _i : Fin m, Nat.card (H 0) := Finset.sum_le_sum fun i _ ↦ hle i
    _ = m * Nat.card (H 0) := by simp

private noncomputable def sgsConsLoop {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    (H : Fin (m + 1) → Subgroup G) (inH : Fin m → G → Bool)
    (hbot : H ⟨m, Nat.lt_succ_self m⟩ = ⊥) [Finite (H 0)]
    (hinH : ∀ i g, inH i g = true ↔ g ∈ H i.succ)
    (T : Fin m → Finset G) (ℓ : List G)
    (hpart : IsPartialSGS H T) (hℓ : ∀ x ∈ ℓ, x ∈ H 0)
    (hinv : ∀ a b : Fin m, ∀ x ∈ T a, ∀ y ∈ T b, x * y ∈ SuffixProdSet T 0 ∨ x * y ∈ ℓ) :
    { T' : Fin m → Finset G //
      IsPartialSGS H T' ∧
      (∀ i, T i ⊆ T' i) ∧
      (∀ x ∈ ℓ, x ∈ SuffixProdSet T' 0) ∧
      (∀ a b : Fin m, ∀ x ∈ T' a, ∀ y ∈ T' b, x * y ∈ SuffixProdSet T' 0) } :=
  match ℓ with
  | [] =>
    ⟨T, hpart, fun _ ↦ Finset.Subset.rfl, (fun _ hx ↦ by cases hx),
      fun a b x hx y hy ↦ (hinv a b x hx y hy).resolve_right (by simp)⟩
  | τ :: rest =>
    match hsift : sift T inH τ with
    | .accepted =>
      have hτP : τ ∈ SuffixProdSet T 0 := sift_accepted_mem_suffixProdSet hsift
      have hrest : ∀ x ∈ rest, x ∈ H 0 := fun x hx ↦ hℓ x (List.mem_cons_of_mem τ hx)
      have hinv' : ∀ a b : Fin m, ∀ x ∈ T a, ∀ y ∈ T b,
          x * y ∈ SuffixProdSet T 0 ∨ x * y ∈ rest := fun a b x hx y hy ↦
        (hinv a b x hx y hy).elim Or.inl fun hm ↦
          (List.mem_cons.mp hm).elim (fun heq ↦ Or.inl (heq ▸ hτP)) Or.inr
      let res := sgsConsLoop H inH hbot hinH T rest hpart hrest hinv'
      ⟨res.1, res.2.1, res.2.2.1, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ suffixProdSet_mono res.2.2.1 0 hτP)
          (res.2.2.2.1 x), res.2.2.2.2⟩
    | .failed g i =>
      have hspec := siftFrom_failed_invariant hpart hinH 0 (Nat.zero_le m) τ
        (hℓ τ List.mem_cons_self) g i hsift
      have hlt_spec : ∃ hi : i < m,
          g ∈ H ⟨i, Nat.lt_succ_of_lt hi⟩ ∧
          (∀ σ ∈ T ⟨i, hi⟩, σ⁻¹ * g ∉ H ⟨i + 1, Nat.succ_lt_succ hi⟩) ∧
          τ ∈ SuffixProdSet (Function.update T ⟨i, hi⟩ (insert g (T ⟨i, hi⟩))) 0 :=
        hspec.resolve_right fun ⟨_, hgbot, hgne⟩ ↦
          hgne ((Subgroup.mem_bot.mp (hbot ▸ hgbot)))
      let hi : i < m := hlt_spec.1
      let idx : Fin m := ⟨i, hi⟩
      let T₁ : Fin m → Finset G := Function.update T idx (insert g (T idx))
      have hupd := partialSGS_update hpart idx hlt_spec.2.1 hlt_spec.2.2.1
      have hpart₁ : IsPartialSGS H T₁ := hupd.1
      have hgnot : g ∉ T idx := hupd.2
      have hsub₁ : ∀ j, T j ⊆ T₁ j := fun j ↦ by
        dsimp only [T₁]
        by_cases hji : j = idx
        · subst hji; rw [Function.update_self]; exact Finset.subset_insert g _
        · rw [Function.update_of_ne hji]
      let added : List G :=
        (List.finRange m).flatMap fun j ↦
          (if j ≤ idx then (T₁ j).toList.map (g * ·) else []) ++
          (if idx ≤ j then (T₁ j).toList.map (· * g) else [])
      let ℓ₁ : List G := added ++ rest
      have hℓ₁ : ∀ x ∈ ℓ₁, x ∈ H 0 := by
        intro x hx
        rcases List.mem_append.mp hx with hadd | hrest
        · rcases List.mem_flatMap.mp hadd with ⟨j, _, hj⟩
          have hg0 : g ∈ H 0 := hpart.1 (Fin.zero_le idx.castSucc) hlt_spec.2.1
          rcases List.mem_append.mp hj with hL | hR
          · split_ifs at hL with hle
            · rcases List.mem_map.mp hL with ⟨y, hy, rfl⟩
              exact (H 0).mul_mem hg0
                (hpart₁.1 (Fin.zero_le j.castSucc) (hpart₁.2.1 j (Finset.mem_toList.mp hy)))
            · cases hL
          · split_ifs at hR with hle
            · rcases List.mem_map.mp hR with ⟨y, hy, rfl⟩
              exact (H 0).mul_mem
                (hpart₁.1 (Fin.zero_le j.castSucc) (hpart₁.2.1 j (Finset.mem_toList.mp hy))) hg0
            · cases hR
        · exact hℓ x (List.mem_cons_of_mem τ hrest)
      have hinv₁ : ∀ a b : Fin m, ∀ x ∈ T₁ a, ∀ y ∈ T₁ b,
          x * y ∈ SuffixProdSet T₁ 0 ∨ x * y ∈ ℓ₁ := by
        intro a b x hx y hy
        by_cases hab : a < b
        · exact Or.inl (mul_mem_suffixProdSet_of_lt hpart₁.2.2.1 hab hx hy 0 (Nat.zero_le _))
        · have hba : b ≤ a := le_of_not_gt hab
          by_cases hxT : x ∈ T a
          · by_cases hyT : y ∈ T b
            · rcases hinv a b x hxT y hyT with hP | hmem
              · exact Or.inl (suffixProdSet_mono hsub₁ 0 hP)
              · rcases List.mem_cons.mp hmem with heq | hmem'
                · exact Or.inl (heq ▸ hlt_spec.2.2.2)
                · exact Or.inr (List.mem_append_right added hmem')
            · have hbi : b = idx := by
                by_contra hne
                dsimp only [T₁] at hy
                rw [Function.update_of_ne hne] at hy
                exact hyT hy
              subst hbi
              have hyg : y = g := by
                dsimp only [T₁] at hy
                rw [Function.update_self, Finset.mem_insert] at hy
                exact hy.resolve_right hyT
              subst hyg
              refine Or.inr (List.mem_append_left rest ?_)
              rw [List.mem_flatMap]
              refine ⟨a, List.mem_finRange a, List.mem_append_right _ ?_⟩
              simp only [hba, ↓reduceIte, List.mem_map, Finset.mem_toList]
              exact ⟨x, hx, rfl⟩
          · have hai : a = idx := by
              by_contra hne
              dsimp only [T₁] at hx
              rw [Function.update_of_ne hne] at hx
              exact hxT hx
            subst hai
            have hxg : x = g := by
              dsimp only [T₁] at hx
              rw [Function.update_self, Finset.mem_insert] at hx
              exact hx.resolve_right hxT
            subst hxg
            refine Or.inr (List.mem_append_left rest ?_)
            rw [List.mem_flatMap]
            refine ⟨b, List.mem_finRange b, List.mem_append_left _ ?_⟩
            simp only [hba, ↓reduceIte, List.mem_map, Finset.mem_toList]
            exact ⟨y, hy, rfl⟩
      have hcard_inc : (∑ j : Fin m, (T₁ j).card) = (∑ j : Fin m, (T j).card) + 1 := by
        have hsum := Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ (T₁ j).card)
          (Finset.mem_univ idx)
        have hsum0 := Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ (T j).card)
          (Finset.mem_univ idx)
        have herase : ∑ j ∈ Finset.univ.erase idx, (T₁ j).card =
            ∑ j ∈ Finset.univ.erase idx, (T j).card :=
          Finset.sum_congr rfl fun j hj ↦ by
            dsimp only [T₁]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hidx : (T₁ idx).card = (T idx).card + 1 := by
          dsimp only [T₁]; rw [Function.update_self, Finset.card_insert_of_notMem hgnot]
        omega
      have hbound₁ : (∑ j : Fin m, (T₁ j).card) ≤ m * Nat.card (H 0) := sumCard_le_bound hpart₁
      have _ : m * Nat.card (H 0) - (∑ j : Fin m, (T₁ j).card) <
          m * Nat.card (H 0) - (∑ j : Fin m, (T j).card) := by omega
      let res := sgsConsLoop H inH hbot hinH T₁ ℓ₁ hpart₁ hℓ₁ hinv₁
      ⟨res.1, res.2.1, fun j ↦ (hsub₁ j).trans (res.2.2.1 j), fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ suffixProdSet_mono res.2.2.1 0 hlt_spec.2.2.2)
          (fun hx' ↦ res.2.2.2.1 x (List.mem_append_right added hx')), res.2.2.2.2⟩
termination_by (m * Nat.card (H 0) - ∑ j : Fin m, (T j).card, ℓ.length)

private noncomputable def sgsConsRun {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    (S : Finset G) (H : Fin (m + 1) → Subgroup G)
    (hH : Antitone H) (hbot : H ⟨m, Nat.lt_succ_self m⟩ = ⊥) [Finite (H 0)]
    (hS : (S : Set G) ⊆ H 0) :
    { T : Fin m → Finset G //
      IsPartialSGS H T ∧
      (∀ x ∈ S.toList, x ∈ SuffixProdSet T 0) ∧
      (∀ a b : Fin m, ∀ x ∈ T a, ∀ y ∈ T b, x * y ∈ SuffixProdSet T 0) } := by
  classical
  let inH : Fin m → G → Bool := fun i g ↦ decide (g ∈ H i.succ)
  have hinH : ∀ i g, inH i g = true ↔ g ∈ H i.succ := fun i g ↦ decide_eq_true_iff
  let T₀ : Fin m → Finset G := fun _ ↦ {1}
  have hpart₀ : IsPartialSGS H T₀ :=
    ⟨hH, fun i x hx ↦ (Finset.mem_singleton.mp hx) ▸ (H i.castSucc).one_mem,
      fun _ ↦ Finset.mem_singleton_self 1,
      fun _ σ₁ h₁ σ₂ h₂ _ ↦ (Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm⟩
  have hℓ₀ : ∀ x ∈ S.toList, x ∈ H 0 := fun x hx ↦ hS (Finset.mem_toList.mp hx)
  have hinv₀ : ∀ a b : Fin m, ∀ x ∈ T₀ a, ∀ y ∈ T₀ b,
      x * y ∈ SuffixProdSet T₀ 0 ∨ x * y ∈ S.toList := by
    intro a b x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, mul_one]
    exact Or.inl (one_mem_suffixProdSet hpart₀.2.2.1 0)
  let res := sgsConsLoop H inH hbot hinH T₀ S.toList hpart₀ hℓ₀ hinv₀
  exact ⟨res.1, res.2.1, res.2.2.2.1, res.2.2.2.2⟩

/-- **Schreier–Sims Construction Procedure (`alg:sgs_cons`, `prelim.tex:163-183`)**: given a
finite generating set `S ⊆ H 0` and a descending chain `H_0 ≥ ... ≥ H_m = ⊥`, returns a
family of transversals `(T_i)_{i < m}`. -/
noncomputable def sgsCons {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    (S : Finset G) (H : Fin (m + 1) → Subgroup G)
    (hH : Antitone H) (hbot : H ⟨m, Nat.lt_succ_self m⟩ = ⊥) [Finite (H 0)]
    (hS : (S : Set G) ⊆ H 0) : Fin m → Finset G :=
  (sgsConsRun S H hH hbot hS).1

/-- **Correctness of `alg:sgs_cons` (`prelim.tex:168, 187-190`)**: when `⟨S⟩ = H 0`, `sgsCons`
returns a Strong Generating Set for `H`. -/
theorem sgsCons_isSGS {G : Type u} [Group G] [DecidableEq G] {m : ℕ}
    (S : Finset G) (H : Fin (m + 1) → Subgroup G)
    (hH : Antitone H) (hbot : H ⟨m, Nat.lt_succ_self m⟩ = ⊥) [Finite (H 0)]
    (hgen : Subgroup.closure (S : Set G) = H 0) :
    IsSGS H (fun i ↦ (sgsCons S H hH hbot (hgen ▸ Subgroup.subset_closure) i : Set G)) := by
  have hS : (S : Set G) ⊆ H 0 := hgen ▸ Subgroup.subset_closure
  let res := sgsConsRun S H hH hbot hS
  set T := res.1
  have hpart : IsPartialSGS H T := res.2.1
  have hSP : ∀ x ∈ S, x ∈ SuffixProdSet T 0 := fun x hx ↦ res.2.2.1 x (Finset.mem_toList.mpr hx)
  have hmul : ∀ u ∈ SuffixProdSet T 0, ∀ v ∈ SuffixProdSet T 0, u * v ∈ SuffixProdSet T 0 :=
    suffixProdSet_mul_closed hpart res.2.2.2 0 (Nat.zero_le m)
  have hsub0 : SuffixProdSet T 0 ⊆ H 0 := suffixProdSet_subset_H hpart.1 hpart.2.1 0 (Nat.zero_le m)
  have h1 : (1 : G) ∈ SuffixProdSet T 0 := one_mem_suffixProdSet hpart.2.2.1 0
  let P : Subgroup G :=
    { carrier := SuffixProdSet T 0
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      one_mem' := h1
      inv_mem' := fun hx ↦ inv_mem_of_mul_closed_finite hsub0 h1 hmul hx }
  have hH0_le_P : H 0 ≤ P := by rw [← hgen, Subgroup.closure_le]; exact hSP
  change IsSGS H (fun i ↦ (T i : Set G))
  refine ⟨hH, hbot, fun i ↦ ⟨hpart.2.1 i, fun g hg ↦ ?_⟩⟩
  have hgi : g ∈ SuffixProdSet T i.val :=
    mem_suffixProdSet_of_mem_H hpart i.val (Nat.le_of_lt i.isLt)
      (hH0_le_P (hH (Fin.zero_le i.castSucc) hg)) hg
  rw [mem_suffixProdSet_of_lt i.isLt] at hgi
  rcases hgi with ⟨t, htT, u, hu, rfl⟩
  have huH : u ∈ H i.succ := suffixProdSet_subset_H hpart.1 hpart.2.1 (i.val + 1) i.isLt hu
  refine ⟨t, ⟨htT, by simpa using huH⟩, ?_⟩
  rintro σ ⟨hσT, hσH⟩
  have hprod : σ⁻¹ * t ∈ H i.succ := by
    have heq : σ⁻¹ * t = (σ⁻¹ * (t * u)) * u⁻¹ := by group
    rw [heq]; exact (H i.succ).mul_mem hσH ((H i.succ).inv_mem huH)
  exact hpart.2.2.2 i σ hσT t htT hprod

/-- **Definition (`def:accessibility`, `prelim.tex:199-201`)**: `K` is `k`-accessible from `G₀`
(for parameter `n`) if there exists a `k`-adequate chain from `G₀` down to `K`. -/
@[expose]
def IsKAccessibleChain {G : Type u} [Group G] (n k : ℕ) (G₀ K : Subgroup G) : Prop :=
  ∃ (m : ℕ) (H : Fin (m + 1) → Subgroup G),
    H 0 = G₀ ∧ H ⟨m, Nat.lt_succ_self m⟩ = K ∧ IsKAdequateChain n k H

lemma isKAccessibleChain_def {G : Type u} [Group G] (n k : ℕ) (G₀ K : Subgroup G) :
    IsKAccessibleChain n k G₀ K =
      ∃ (m : ℕ) (H : Fin (m + 1) → Subgroup G),
        H 0 = G₀ ∧ H ⟨m, Nat.lt_succ_self m⟩ = K ∧ IsKAdequateChain n k H := by rfl

/-- Concatenating a chain `K_0 ≥ ... ≥ K_l = K` with `H_1 ⊓ K ≥ ... ≥ H_m ⊓ K = ⊥`
(`prelim.tex:203-204`). -/
@[expose]
def concatChain {G : Type u} [Group G] {l m : ℕ}
    (Kc : Fin (l + 1) → Subgroup G) (Hc : Fin (m + 1) → Subgroup G) :
    Fin (l + m + 1) → Subgroup G :=
  fun i ↦
    if h : i.val ≤ l then Kc ⟨i.val, Nat.lt_succ_of_le h⟩
    else Hc ⟨i.val - l, by omega⟩ ⊓ Kc ⟨l, Nat.lt_succ_self l⟩

lemma relIndex_inf_le_relIndex {G : Type u} [Group G]
    (H₁ H₂ K : Subgroup G) [Finite H₁] :
    (H₂ ⊓ K).relIndex (H₁ ⊓ K) ≤ H₂.relIndex H₁ := by
  have : Finite (↥H₁ ⧸ H₂.subgroupOf H₁) := Quotient.finite _
  let f : ↥(H₁ ⊓ K) ⧸ (H₂ ⊓ K).subgroupOf (H₁ ⊓ K) → ↥H₁ ⧸ H₂.subgroupOf H₁ :=
    Quotient.map' (fun x : ↥(H₁ ⊓ K) ↦ (⟨x.1, x.2.1⟩ : ↥H₁)) (fun x y hxy ↦ by
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hxy ⊢
      exact hxy.1)
  have hinj : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun x y hxy ↦ ?_) hq
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    have hxy' : (Quotient.mk'' (⟨x.1, x.2.1⟩ : ↥H₁) : ↥H₁ ⧸ H₂.subgroupOf H₁) =
        Quotient.mk'' (⟨y.1, y.2.1⟩ : ↥H₁) := hxy
    have hrel : (QuotientGroup.leftRel (H₂.subgroupOf H₁)) ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ :=
      Quotient.exact' hxy'
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hrel
    exact ⟨hrel, K.mul_mem (K.inv_mem x.2.2) y.2.2⟩
  exact Nat.card_le_card_of_injective f hinj

/-- **Tail generation from an SGS (`prelim.tex:205`)**: if `(T_i)` is an SGS for a chain
`C` of length `l + m` with `C l = K`, then `⟨⋃_{i ≥ l} T_i⟩ = K`. -/
theorem isSGS_closure_tail_eq {G : Type u} [Group G] {l m : ℕ}
    {C : Fin (l + m + 1) → Subgroup G} {T : Fin (l + m) → Set G}
    (hSGS : IsSGS C T) :
    Subgroup.closure (⋃ i : {i : Fin (l + m) // l ≤ i.val}, T i.1) =
      C ⟨l, by omega⟩ := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro g hg
    rcases Set.mem_iUnion.mp hg with ⟨⟨i, hi⟩, hgi⟩
    exact hSGS.1 (show (⟨l, by omega⟩ : Fin (l + m + 1)) ≤ i.castSucc from hi)
      ((hSGS.2.2 i).1 hgi)
  · intro g hg
    let C' : Fin (m + 1) → Subgroup G := fun j ↦ C ⟨l + j.val, by omega⟩
    let T' : Fin m → Set G := fun j ↦ T ⟨l + j.val, by omega⟩
    have hSGS' : IsSGS C' T' := by
      refine ⟨fun i j hij ↦ hSGS.1 (by change l + i.val ≤ l + j.val; omega), ?_, fun j ↦ ?_⟩
      · simpa [C'] using hSGS.2.1
      · have heq : C ⟨l + (j.val + 1), by omega⟩ = C ⟨l + j.val + 1, by omega⟩ :=
          congrArg C (Fin.ext (Nat.add_assoc l j.val 1).symm)
        simpa [C', T', Fin.castSucc, Fin.succ, heq] using hSGS.2.2 ⟨l + j.val, by omega⟩
    obtain ⟨r, hr, _⟩ := isSGS_unique_factorization hSGS' g (by simpa [C'] using hg)
    rw [← hr]
    refine list_ofFn_prod_mem _ fun j ↦
      Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨⟨⟨l + j.val, by omega⟩, Nat.le_add_right _ _⟩,
        (r j).2⟩)

/-- **Chain concatenation (`prelim.tex:203-205`)**: concatenating a chain `G₀ = K_0 ≥ ... ≥ K_l = K`
with `H_1 ⊓ K ≥ ... ≥ H_m ⊓ K = ⊥` produces a descending chain from `G₀` through `K` to `⊥`
preserving the step-index bound `n^k`, and any SGS for the concatenated chain has tail generating
`K`. -/
theorem accessible_chain_concat {G : Type u} [Group G] {n k l m : ℕ}
    {G₀ K : Subgroup G} [Finite G₀]
    {Kc : Fin (l + 1) → Subgroup G} {Hc : Fin (m + 1) → Subgroup G}
    (hK0 : Kc 0 = G₀) (hKl : Kc ⟨l, Nat.lt_succ_self l⟩ = K) (hKadeq : IsKAdequateChain n k Kc)
    (hH0 : Hc 0 = G₀) (hHm : Hc ⟨m, Nat.lt_succ_self m⟩ = ⊥) (hHadeq : IsKAdequateChain n k Hc) :
    let C := concatChain Kc Hc
    C 0 = G₀ ∧
    C ⟨l, by omega⟩ = K ∧
    C ⟨l + m, Nat.lt_succ_self (l + m)⟩ = ⊥ ∧
    Antitone C ∧
    (∀ i : Fin (l + m), (C i.succ).relIndex (C i.castSucc) ≤ n ^ k) ∧
    (∀ T : Fin (l + m) → Set G, IsSGS C T →
      Subgroup.closure (⋃ i : {i : Fin (l + m) // l ≤ i.val}, T i.1) = K) := by
  intro C
  have hK_le : K ≤ G₀ := by rw [← hK0, ← hKl]; exact hKadeq.1 (Fin.zero_le _)
  have hC0 : C 0 = G₀ := by simp [C, concatChain, hK0]
  have hCl : C ⟨l, by omega⟩ = K := by simp [C, concatChain, hKl]
  have hCm : C ⟨l + m, Nat.lt_succ_self (l + m)⟩ = ⊥ := by
    by_cases hm0 : m = 0
    · subst hm0
      have hKbot : K = ⊥ := le_antisymm (hK_le.trans (hH0.symm.trans hHm).le) bot_le
      simpa [C, concatChain, hKl] using hKbot
    · have hnot : ¬ (l + m ≤ l) := by omega
      simp [C, concatChain, hnot, hHm]
  have hanti : Antitone C := by
    intro i j hij
    dsimp only [C, concatChain]
    by_cases hi : i.val ≤ l <;> by_cases hj : j.val ≤ l
    · simp only [hi, hj, ↓reduceDIte]
      exact hKadeq.1 hij
    · simp only [hi, hj, ↓reduceDIte]
      exact inf_le_right.trans
        (hKadeq.1 (show (⟨i.val, Nat.lt_succ_of_le hi⟩ : Fin (l + 1)) ≤ ⟨l, _⟩ from hi))
    · have : i.val ≤ j.val := hij; omega
    · simp only [hi, hj, ↓reduceDIte]
      exact inf_le_inf_right _
        (hHadeq.1 (show (⟨i.val - l, by omega⟩ : Fin (m + 1)) ≤ ⟨j.val - l, by omega⟩ by
          change i.val - l ≤ j.val - l; have : i.val ≤ j.val := hij; omega))
  have hidx : ∀ i : Fin (l + m), (C i.succ).relIndex (C i.castSucc) ≤ n ^ k := by
    intro i
    by_cases hilt : i.val < l
    · have h1 : C i.castSucc = Kc ⟨i.val, by omega⟩ := by
        simp [C, concatChain, Nat.le_of_lt hilt]
      have h2 : C i.succ = Kc ⟨i.val + 1, by omega⟩ := by
        simp [C, concatChain, hilt]
      rw [h1, h2]; exact hKadeq.2.2 ⟨i.val, hilt⟩
    · let j : Fin m := ⟨i.val - l, by omega⟩
      have hnot : ¬ (i.val + 1 ≤ l) := by omega
      have hj_succ : (⟨i.val + 1 - l, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext (by
        change i.val + 1 - l = (i.val - l) + 1; omega)
      have h2 : C i.succ = Hc j.succ ⊓ K := by
        simp only [C, concatChain, Fin.val_succ, hnot, ↓reduceDIte, hKl, hj_succ]
      have h1 : C i.castSucc = Hc j.castSucc ⊓ K := by
        by_cases heq : i.val = l
        · have hj0 : j.castSucc = 0 := Fin.ext (by simp [j, heq])
          rw [hj0, hH0, inf_eq_right.mpr hK_le]
          simp [C, concatChain, heq, hKl]
        · have hnot' : ¬ (i.val ≤ l) := by omega
          have hj_cast : (⟨i.val - l, by omega⟩ : Fin (m + 1)) = j.castSucc := rfl
          simp only [C, concatChain, Fin.val_castSucc, hnot', ↓reduceDIte, hKl, hj_cast]
      rw [h1, h2]
      have : Finite (Hc j.castSucc) :=
        Finite.Set.subset (G₀ : Set G) (hH0 ▸ hHadeq.1 (Fin.zero_le _))
      exact (relIndex_inf_le_relIndex (Hc j.castSucc) (Hc j.succ) K).trans (hHadeq.2.2 j)
  exact ⟨hC0, hCl, hCm, hanti, hidx, fun T hSGS ↦ hCl ▸ isSGS_closure_tail_eq hSGS⟩

/-! ### Witnessed Accessibility (`def:witnessed_accessibility`) -/

/-- Recursive carrier set `G_i(A)` defined by iterating the membership formula `φ` over numerical
indices `0, 1, ..., i - 1` (`prelim.tex:225-228`). -/
def witnessChainSet (ℒ : TypedLogic.{v, u, s}) {sig : TypedRelSig.{v}}
    {k : ℕ} {wt : List VarSort}
    (φ : ℒ.Formula (sigExtendRel sig (wt ++ wt)) (List.replicate k .numb))
    (A : Type u) [Fintype A] [TypedStructure sig A]
    (G₀ : Subgroup (Equiv.Perm (Tuple A wt))) :
    ℕ → Set (Equiv.Perm (Tuple A wt))
  | 0 => (G₀ : Set _)
  | i + 1 =>
    {σ ∈ witnessChainSet ℒ φ A G₀ i |
      @TypedLogic.Realize ℒ (sigExtendRel sig (wt ++ wt)) (List.replicate k .numb)
        A _ (structExtendRel (permGraphTuple σ)) φ (natToNumbTuple A k i)}

lemma witnessChainSet_map_equiv (ℒ : TypedLogic.{v, u, s}) {sig : TypedRelSig.{v}}
    {k : ℕ} {wt : List VarSort}
    (φ : ℒ.Formula (sigExtendRel sig (wt ++ wt)) (List.replicate k .numb))
    {A B : Type u} [Fintype A] [Fintype B] [TypedStructure sig A] [TypedStructure sig B]
    (e : TypedEquiv sig A B)
    (G₀ : Subgroup (Equiv.Perm (Tuple A wt))) (G₁ : Subgroup (Equiv.Perm (Tuple B wt)))
    (hG : ∀ σ : Equiv.Perm (Tuple A wt),
      Equiv.permCongr (mapTuple e.toEquiv) σ ∈ G₁ ↔ σ ∈ G₀) :
    ∀ (i : ℕ) (σ : Equiv.Perm (Tuple A wt)),
      Equiv.permCongr (mapTuple e.toEquiv) σ ∈ witnessChainSet ℒ φ B G₁ i ↔
        σ ∈ witnessChainSet ℒ φ A G₀ i
  | 0, σ => hG σ
  | i + 1, σ => by
    simp only [witnessChainSet, Set.mem_ofPred_eq]
    have hih := witnessChainSet_map_equiv ℒ φ e G₀ G₁ hG i σ
    have hreal :
        @TypedLogic.Realize ℒ (sigExtendRel sig (wt ++ wt)) (List.replicate k .numb)
          B _ (structExtendRel (permGraphTuple (Equiv.permCongr (mapTuple e.toEquiv) σ)))
          φ (natToNumbTuple B k i) ↔
        @TypedLogic.Realize ℒ (sigExtendRel sig (wt ++ wt)) (List.replicate k .numb)
          A _ (structExtendRel (permGraphTuple σ)) φ (natToNumbTuple A k i) := by
      have heqv := @TypedLogic.realize_equiv ℒ (sigExtendRel sig (wt ++ wt))
        (List.replicate k .numb) A B _ _
        (structExtendRel (permGraphTuple σ))
        (structExtendRel (permGraphTuple (Equiv.permCongr (mapTuple e.toEquiv) σ)))
        (typedEquivExtendPerm e σ) φ (natToNumbTuple A k i)
      rw [natToNumbTuple_mapTuple] at heqv
      exact heqv
    exact and_congr hih hreal

/-- **Definition (`def:witnessed_accessibility`, `prelim.tex:219-232`)**: logic `ℒ` witnesses
the `k`-accessibility of `H` from `G` on class `K` if there is a formula `φ_∈(μ, X)` over
`sigExtendRel sig (wt ++ wt)` with `k` numerical variables such that on every `A ∈ K` of size
`n = |A|`, the subsets `G_0 = G(A)`, `G_{i + 1} = {σ ∈ G_i | (A, i, graph(σ)) ⊨ φ_∈}` form a
subgroup chain of length `n^k` ending at `H(A)` with `[G_i : G_{i + 1}] ≤ n^k`. -/
@[expose]
def WitnessesAccessibility (ℒ : TypedLogic.{v, u, s}) {sig : TypedRelSig.{v}}
    (K : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Prop)
    (k : ℕ) (wt : List VarSort)
    (G H : ∀ (A : Type u) [Fintype A] [TypedStructure sig A],
      Subgroup (Equiv.Perm (Tuple A wt))) : Prop :=
  ∃ φ : ℒ.Formula (sigExtendRel sig (wt ++ wt)) (List.replicate k .numb),
    ∀ (A : Type u) [Fintype A] [TypedStructure sig A], K A →
      let n := Fintype.card A
      ∃ C : Fin (n ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt)),
        C 0 = G A ∧
        (∀ i : Fin (n ^ k),
          (C i.succ : Set _) =
            {σ ∈ (C i.castSucc : Set _) |
              @TypedLogic.Realize ℒ (sigExtendRel sig (wt ++ wt)) (List.replicate k .numb)
                A _ (structExtendRel (permGraphTuple σ)) φ (natToNumbTuple A k i.val)}) ∧
        C ⟨n ^ k, Nat.lt_succ_self _⟩ = H A ∧
        ∀ i : Fin (n ^ k), (C i.succ).relIndex (C i.castSucc) ≤ n ^ k

lemma witnessesAccessibility_def (ℒ : TypedLogic.{v, u, s}) {sig : TypedRelSig.{v}}
    (K : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Prop)
    (k : ℕ) (wt : List VarSort)
    (G H : ∀ (A : Type u) [Fintype A] [TypedStructure sig A],
      Subgroup (Equiv.Perm (Tuple A wt))) :
    WitnessesAccessibility ℒ K k wt G H =
      ∃ φ : ℒ.Formula (sigExtendRel sig (wt ++ wt)) (List.replicate k .numb),
        ∀ (A : Type u) [Fintype A] [TypedStructure sig A], K A →
          let n := Fintype.card A
          ∃ C : Fin (n ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt)),
            C 0 = G A ∧
            (∀ i : Fin (n ^ k),
              (C i.succ : Set _) =
                {σ ∈ (C i.castSucc : Set _) |
                  @TypedLogic.Realize ℒ (sigExtendRel sig (wt ++ wt)) (List.replicate k .numb)
                    A _ (structExtendRel (permGraphTuple σ)) φ (natToNumbTuple A k i.val)}) ∧
            C ⟨n ^ k, Nat.lt_succ_self _⟩ = H A ∧
            ∀ i : Fin (n ^ k), (C i.succ).relIndex (C i.castSucc) ≤ n ^ k := by rfl

/-- Extracting the descending subgroup chain of length `|A|^k` from `WitnessesAccessibility`,
showing the chain is antitone with step index `≤ |A|^k`. -/
theorem witnessedAccessibility_chain {ℒ : TypedLogic.{v, u, s}} {sig : TypedRelSig.{v}}
    {K : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Prop}
    {k : ℕ} {wt : List VarSort}
    {G H : ∀ (A : Type u) [Fintype A] [TypedStructure sig A],
      Subgroup (Equiv.Perm (Tuple A wt))}
    (hwit : WitnessesAccessibility ℒ K k wt G H)
    (A : Type u) [Fintype A] [TypedStructure sig A] (hA : K A) :
    let n := Fintype.card A
    ∃ C : Fin (n ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt)),
      C 0 = G A ∧ C ⟨n ^ k, Nat.lt_succ_self _⟩ = H A ∧ Antitone C ∧
      ∀ i : Fin (n ^ k), (C i.succ).relIndex (C i.castSucc) ≤ n ^ k := by
  obtain ⟨φ, hφ⟩ := hwit
  obtain ⟨C, hC0, hCstep, hCend, hCidx⟩ := hφ A hA
  have hstep_le : ∀ i : Fin ((Fintype.card A) ^ k), C i.succ ≤ C i.castSucc := fun i σ hσ ↦ by
    have hmem : σ ∈ (C i.succ : Set _) := hσ
    rw [hCstep i] at hmem
    exact hmem.1
  have hanti : Antitone C := antitone_iff_forall_lt.mpr fun i j hij ↦ by
    obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
    have hrec : ∀ d (hi : i.val + d ≤ (Fintype.card A) ^ k),
        C ⟨i.val + d, Nat.lt_succ_of_le hi⟩ ≤ C i := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hi
        exact (hstep_le ⟨i.val + d, by omega⟩).trans (ih (by omega))
    have hjeq : j = ⟨i.val + d, by omega⟩ := Fin.ext hd
    rw [hjeq]
    exact hrec d (by omega)
  exact ⟨C, hC0, hCend, hanti, hCidx⟩

/-- A `k`-witnessed chain of length `n^k` is literally `(k + 1)`-adequate whenever `2 ≤ |A|`
(since `def:adequacy` requires strict length `m < n^k` whereas `def:witnessed_accessibility` uses
length `m = n^k`, and `n^k < n^(k + 1)` for `2 ≤ n`). -/
theorem witnessedAccessibility_implies_isKAccessibleChain {ℒ : TypedLogic.{v, u, s}}
    {sig : TypedRelSig.{v}}
    {K : ∀ (A : Type u) [Fintype A] [TypedStructure sig A], Prop}
    {k : ℕ} {wt : List VarSort}
    {G H : ∀ (A : Type u) [Fintype A] [TypedStructure sig A],
      Subgroup (Equiv.Perm (Tuple A wt))}
    (hwit : WitnessesAccessibility ℒ K k wt G H)
    (A : Type u) [Fintype A] [TypedStructure sig A] (hA : K A)
    (hn : 2 ≤ Fintype.card A) :
    IsKAccessibleChain (Fintype.card A) (k + 1) (G A) (H A) := by
  obtain ⟨C, hC0, hCend, hanti, hCidx⟩ := witnessedAccessibility_chain hwit A hA
  have hlt : (Fintype.card A) ^ k < (Fintype.card A) ^ (k + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos (by omega) k) (by omega)
  exact ⟨(Fintype.card A) ^ k, C, hC0, hCend, hanti, hlt,
    fun i ↦ (hCidx i).trans (Nat.le_of_lt hlt)⟩

end Papers.arxiv_2609_00499
