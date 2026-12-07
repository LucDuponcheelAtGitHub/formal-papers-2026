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

public import Papers.arxiv_2609_00499.FPCArithmetic
public import Papers.arxiv_2609_00499.SchreierSims

/-!
# Partially Strong Generating Sets and Logical Sifting (`sec:subgroup_comp`, §§4.1–4.2)

This module formalizes Partially Strong Generating Sets (PSGS), PSGS prototypes, their relational
representations, group-theoretic saturation criteria, and the `FPC` / `FP + ord` partial sifting
formulas from Sections 4.1–4.2 and Appendix A (`appendix.tex:39-77, 239-260`) of Anatole Dahan,
*Subgroup Accessibility in Group Order Logic* (`arXiv:2609.00499`):

## Main definitions

- `IsPSGSWithBound`, `IsPSGS`: Partially Strong Generating Set for a subgroup chain
  `G_0 ≥ ... ≥ G_d` (`def:psgs`, `SubgroupComputation.tex:50-58`).
- `IsPSGSPrototypeWithBound`, `IsPSGSPrototype`: PSGS prototype (`def:psgs_prototype`,
  `SubgroupComputation.tex:135-144`).
- `psgsProdSet`: ordered product `T_j · ... · T_{d - 1} · S_sub` of partial transversals with a
  residual subgroup.
- `psgsTableWord`, `psgsListWord`, `RepresentsPSGSPrototype`, `RepresentsOrdPSGSPrototype`,
  `RepresentsPSGS`: relational representation `(R, S)` over `A` (`SubgroupComputation.tex:67-77`).
- `partialSiftAt`, `partialSiftLevel`, `partialSiftRes`: pure group-theoretic trace of the first
  `d` steps of `alg:sift`.
- `siftEvalFormula`, `siftLevelFormula`, `siftResFormula`, `siftBoolFormula`: `FPC` / `FP + ord`
  formulas simulating partial sifting (`SubgroupComputation.tex:106-127`, `appendix.tex:39-77`).

## Main results

- `def_psgs_literal_bound_k_zero_false`: at `k = 0` on `Fin 4`, `d = 0`, the trivial chain
  `G_0 = ⊤` is `0`-adequate (`0 < 4^0`), yet no `1`-element list (`|S| ≤ |X|^0 = 1`) generates
  `Sym(Fin 4)`, motivating the parameterized residual bound `(|A| + 1)^{2|T|}` used in the
  relational representation (`SubgroupComputation.tex:65, 73`).
- `psgs_criterion`, `psgs_saturated_all_pairs`, `psgs_saturated_abelian_common_row`: Furst–
  Hopcroft–Luks saturation criteria turning a PSGS prototype into a PSGS in both the general and
  abelian cases (`appendix.tex:239-260`).
- `lem_fpc_sift`, `evalFormula_siftBoolFormula`: correctness and `FPC` preservation of
  `siftLevelFormula`, `siftResFormula`, and `siftBoolFormula`.
-/

public section

namespace Papers.arxiv_2609_00499

universe u v

/-! ### Group-Theoretic PSGS, Prototypes, and Saturation Criteria -/

/-- A Partially Strong Generating Set (PSGS) for a descending chain `G_0 ≥ ... ≥ G_d` with
row-length bound `boundR` and residual-list bound `boundS` (`def:psgs`,
`SubgroupComputation.tex:50-58`). -/
@[expose]
def IsPSGSWithBound (boundR boundS : ℕ) {X : Type u} {d : ℕ}
    (G : Fin (d + 1) → Subgroup (Equiv.Perm X))
    (R : Fin d → List (Equiv.Perm X)) (S : List (Equiv.Perm X)) : Prop :=
  Antitone G ∧
    (∀ i : Fin d, (R i).Nodup ∧ (R i).length ≤ boundR ∧
      IsLeftTransversal (G i.castSucc) (G i.succ) {σ | σ ∈ R i}) ∧
    S.length ≤ boundS ∧
    Subgroup.closure {σ | σ ∈ S} = G ⟨d, Nat.lt_succ_self d⟩

/-- Literal `k`-bounded PSGS (`def:psgs`, `SubgroupComputation.tex:50-58`) where both each
transversal row `R i` and the residual list `S` have length at most `|X|^k`. -/
@[expose]
def IsPSGS (k : ℕ) {X : Type u} [Fintype X] {d : ℕ}
    (G : Fin (d + 1) → Subgroup (Equiv.Perm X))
    (R : Fin d → List (Equiv.Perm X)) (S : List (Equiv.Perm X)) : Prop :=
  IsPSGSWithBound ((Fintype.card X) ^ k) ((Fintype.card X) ^ k) G R S

/-- **Boundary Counterexample for Literal `|S| ≤ |X|^k` in `def:psgs`
(`SubgroupComputation.tex:55`)**: for `X = Fin 4`, `k = 0`, and `d = 0`, the `1`-term chain
`G_0 = ⊤` is `0`-adequate (`0 < |Fin 4|^0 = 1`), yet no `IsPSGS 0 G R S` exists because
`|Fin 4|^0 = 1` and `Sym(Fin 4)` is non-abelian and therefore not cyclic. The relational
representation (`SubgroupComputation.tex:65, 73`) instead bounds `|S|` by `(|A| + 1)^{2|T|}`. -/
theorem def_psgs_literal_bound_k_zero_false :
    ∃ (G : Fin (0 + 1) → Subgroup (Equiv.Perm (Fin 4))),
      IsKAdequateChain (Fintype.card (Fin 4)) 0 G ∧
      ¬ ∃ (R : Fin 0 → List (Equiv.Perm (Fin 4))) (S : List (Equiv.Perm (Fin 4))),
        IsPSGS 0 G R S := by
  let G : Fin 1 → Subgroup (Equiv.Perm (Fin 4)) := fun _ ↦ ⊤
  refine ⟨G, ⟨fun _ _ _ ↦ le_rfl, by simp, fun i ↦ i.elim0⟩, ?_⟩
  rintro ⟨_, S, _, _, hSlen, hSgen⟩
  simp only [pow_zero] at hSlen
  have hsub : ∃ g : Equiv.Perm (Fin 4), {σ | σ ∈ S} ⊆ ({g} : Set _) := by
    cases S with
    | nil => exact ⟨1, by simp⟩
    | cons g rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hSlen)
      subst hrest
      exact ⟨g, by simp⟩
  rcases hsub with ⟨g, hg⟩
  have hle : (⊤ : Subgroup (Equiv.Perm (Fin 4))) ≤ Subgroup.zpowers g := by
    change Subgroup.closure {σ | σ ∈ S} = ⊤ at hSgen
    rw [← hSgen, Subgroup.closure_le]
    exact hg.trans fun x hx ↦ (Set.mem_singleton_iff.mp hx) ▸ Subgroup.mem_zpowers g
  have h1 : Equiv.swap (0 : Fin 4) 1 ∈ Subgroup.zpowers g := hle trivial
  have h2 : Equiv.swap (1 : Fin 4) 2 ∈ Subgroup.zpowers g := hle trivial
  rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨a, ha⟩
  rcases Subgroup.mem_zpowers_iff.mp h2 with ⟨b, hb⟩
  have hcomm : Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 =
      Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1 := by
    rw [← ha, ← hb, ← zpow_add, ← zpow_add, add_comm]
  have hval := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) hcomm
  revert hval
  decide

/-- At `k = 0`, a `0`-tuple of numerical values only encodes `0 < (|A| + 1)^0 = 1`, whereas the
normalized chain length `d = |A|^0 = 1` lies outside `{0}` (`prelim.tex:29`), motivating `1 ≤ k`
in the intermediate PSGS sifting, insertion, and saturation lemmas. -/
lemma psgs_siftLevel_k_zero_insufficient (A : Type u) [Fintype A]
    (μ : Tuple A (List.replicate 0 .numb)) :
    numbTupleVal μ < (Fintype.card A) ^ 0 ∧ ¬ ∃ ν : Tuple A (List.replicate 0 .numb),
      numbTupleVal ν = (Fintype.card A) ^ 0 := by
  simp [numbTupleVal_zero]

/-- A PSGS prototype for `G_0 ≥ ... ≥ G_d` with row-length bound `boundR` (`def:psgs_prototype`,
`SubgroupComputation.tex:135-144`). -/
@[expose]
def IsPSGSPrototypeWithBound (boundR : ℕ) {X : Type u} {d : ℕ}
    (G : Fin (d + 1) → Subgroup (Equiv.Perm X))
    (R : Fin d → List (Equiv.Perm X)) (S : List (Equiv.Perm X)) : Prop :=
  Antitone G ∧
    (∀ i : Fin d, (R i).length ≤ boundR) ∧
    Subgroup.closure ((⋃ i : Fin d, {σ | σ ∈ R i}) ∪ {σ | σ ∈ S}) = G 0 ∧
    (∀ i : Fin d, {σ | σ ∈ R i} ⊆ G i.castSucc ∧
      ∀ a b : Fin (R i).length, ((R i)[a])⁻¹ * ((R i)[b]) ∈ G i.succ → a = b) ∧
    {σ | σ ∈ S} ⊆ G ⟨d, Nat.lt_succ_self d⟩

/-- `k`-bounded PSGS prototype (`def:psgs_prototype`, `SubgroupComputation.tex:135-144`). -/
@[expose]
def IsPSGSPrototype (k : ℕ) {X : Type u} [Fintype X] {d : ℕ}
    (G : Fin (d + 1) → Subgroup (Equiv.Perm X))
    (R : Fin d → List (Equiv.Perm X)) (S : List (Equiv.Perm X)) : Prop :=
  IsPSGSPrototypeWithBound ((Fintype.card X) ^ k) G R S

/-- Ordered product `T_j · ... · T_{d - 1} · S_sub` of partial transversals `T` from level `j`
with a residual subgroup `S_sub` (`appendix.tex:240`). -/
@[expose]
def psgsProdSet {G : Type u} [Group G] {d : ℕ}
    (T : Fin d → Finset G) (S_sub : Subgroup G) (j : ℕ) : Set G :=
  {g | ∃ u ∈ SuffixProdSet T j, ∃ s ∈ S_sub, g = u * s}

private lemma one_mem_psgsProdSet {G : Type u} [Group G] {d : ℕ}
    {T : Fin d → Finset G} (h1 : ∀ i, (1 : G) ∈ T i) (S_sub : Subgroup G) (j : ℕ) :
    (1 : G) ∈ psgsProdSet T S_sub j :=
  ⟨1, one_mem_suffixProdSet h1 j, 1, S_sub.one_mem, (mul_one 1).symm⟩

lemma psgsProdSet_subset_H {G : Type u} [Group G] {d : ℕ}
    {K : Fin (d + 1) → Subgroup G} {T : Fin d → Finset G} {S_sub : Subgroup G}
    (hanti : Antitone K) (hTle : ∀ i : Fin d, (T i : Set G) ⊆ K i.castSucc)
    (hSle : S_sub ≤ K ⟨d, Nat.lt_succ_self d⟩) {j : ℕ} (hj : j ≤ d) :
    psgsProdSet T S_sub j ⊆ K ⟨j, Nat.lt_succ_of_le hj⟩ := by
  rintro g ⟨u, hu, s, hs, rfl⟩
  have huK := suffixProdSet_subset_H hanti hTle j hj hu
  have hsK : s ∈ K ⟨j, Nat.lt_succ_of_le hj⟩ :=
    hanti (show (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (d + 1)) ≤ ⟨d, Nat.lt_succ_self d⟩ from hj)
      (hSle hs)
  exact (K _).mul_mem huK hsK

private lemma mem_psgsProdSet_of_mem_K {G : Type u} [Group G] {d : ℕ}
    {K : Fin (d + 1) → Subgroup G} {T : Fin d → Finset G} {S_sub : Subgroup G}
    (hpart : IsPartialSGS K T) (hSle : S_sub ≤ K ⟨d, Nat.lt_succ_self d⟩) :
    ∀ j (hj : j ≤ d) {g : G}, g ∈ psgsProdSet T S_sub 0 →
      g ∈ K ⟨j, Nat.lt_succ_of_le hj⟩ → g ∈ psgsProdSet T S_sub j
  | 0, _, _, hg, _ => hg
  | j + 1, hj, g, hg0, hgK => by
    have hj_lt : j < d := hj
    have hle : K ⟨j + 1, Nat.succ_lt_succ hj_lt⟩ ≤ K ⟨j, Nat.lt_succ_of_lt hj_lt⟩ :=
      hpart.1 (show (⟨j, _⟩ : Fin (d + 1)) ≤ ⟨j + 1, _⟩ by change j ≤ j + 1; omega)
    have hgj := mem_psgsProdSet_of_mem_K hpart hSle j (Nat.le_of_lt hj_lt) hg0 (hle hgK)
    rcases hgj with ⟨u, hu, s, hs, rfl⟩
    rw [mem_suffixProdSet_of_lt hj_lt] at hu
    rcases hu with ⟨t, htT, u', hu', rfl⟩
    have hu'K : u' ∈ K ⟨j + 1, Nat.succ_lt_succ hj_lt⟩ :=
      suffixProdSet_subset_H hpart.1 hpart.2.1 (j + 1) hj_lt hu'
    have hsK : s ∈ K ⟨j + 1, Nat.succ_lt_succ hj_lt⟩ :=
      hpart.1 (show (⟨j + 1, Nat.succ_lt_succ hj_lt⟩ : Fin (d + 1)) ≤ ⟨d, _⟩ from hj_lt) (hSle hs)
    have ht1 : t⁻¹ * 1 ∈ K ⟨j + 1, Nat.succ_lt_succ hj_lt⟩ := by
      have heq : t⁻¹ * 1 = (u' * s) * (t * u' * s)⁻¹ := by group
      rw [heq]
      exact (K _).mul_mem ((K _).mul_mem hu'K hsK) ((K _).inv_mem hgK)
    have ht_eq : t = 1 := hpart.2.2.2 ⟨j, hj_lt⟩ t htT 1 (hpart.2.2.1 ⟨j, hj_lt⟩) ht1
    exact ⟨u', hu', s, hs, by simp [ht_eq]⟩

/-- **PSGS Factorization Criterion (`appendix.tex:240-242`)**: if `(K, T)` is a partial SGS,
`S_sub ≤ K_d`, and every element of `K_0` factors in `T_0 · ... · T_{d - 1} · S_sub`, then
`S_sub = K_d` and each `T_i` is a full left transversal of `K_{i + 1}` in `K_i`. -/
theorem psgs_criterion {G : Type u} [Group G] {d : ℕ}
    {K : Fin (d + 1) → Subgroup G} {T : Fin d → Finset G} {S_sub : Subgroup G}
    (hpart : IsPartialSGS K T) (hSle : S_sub ≤ K ⟨d, Nat.lt_succ_self d⟩)
    (hcov : (K 0 : Set G) ⊆ psgsProdSet T S_sub 0) :
    S_sub = K ⟨d, Nat.lt_succ_self d⟩ ∧
      ∀ i : Fin d, IsLeftTransversal (K i.castSucc) (K i.succ) (T i : Set G) := by
  refine ⟨le_antisymm hSle fun g hg ↦ ?_, fun i ↦ ⟨hpart.2.1 i, fun g hg ↦ ?_⟩⟩
  · have hg0 : g ∈ K 0 := hpart.1 (Fin.zero_le _) hg
    have hgd := mem_psgsProdSet_of_mem_K hpart hSle d le_rfl (hcov hg0) hg
    rcases hgd with ⟨u, hu, s, hs, rfl⟩
    rw [mem_suffixProdSet_of_ge le_rfl] at hu
    simpa [hu] using hs
  · have hg0 : g ∈ K 0 := hpart.1 (Fin.zero_le i.castSucc) hg
    have hgi := mem_psgsProdSet_of_mem_K hpart hSle i.val (Nat.le_of_lt i.isLt) (hcov hg0) hg
    rcases hgi with ⟨u, hu, s, hs, rfl⟩
    rw [mem_suffixProdSet_of_lt i.isLt] at hu
    rcases hu with ⟨t, htT, u', hu', rfl⟩
    have hu'K : u' ∈ K i.succ := suffixProdSet_subset_H hpart.1 hpart.2.1 (i.val + 1) i.isLt hu'
    have hsK : s ∈ K i.succ :=
      hpart.1 (show i.succ ≤ ⟨d, Nat.lt_succ_self d⟩ from i.isLt) (hSle hs)
    have hts : u' * s ∈ K i.succ := (K i.succ).mul_mem hu'K hsK
    refine ⟨t, ⟨htT, by simpa [mul_assoc] using hts⟩, fun σ ⟨hσT, hσK⟩ ↦ ?_⟩
    have hprod : σ⁻¹ * t ∈ K i.succ := by
      have heq : σ⁻¹ * t = (σ⁻¹ * (t * u' * s)) * (u' * s)⁻¹ := by group
      rw [heq]
      exact (K i.succ).mul_mem hσK ((K i.succ).inv_mem hts)
    exact hpart.2.2.2 i σ hσT t htT hprod

private lemma closure_eq_list_prod_of_finite {G : Type u} [Group G] {L : Subgroup G} [Finite L]
    {S : Set G} (hSL : S ⊆ L) :
    ∀ g ∈ Subgroup.closure S, ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g := by
  let M : Set G := {g | ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g}
  have h1 : (1 : G) ∈ M := ⟨[], by simp, rfl⟩
  have hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    rintro x ⟨l₁, h₁, rfl⟩ y ⟨l₂, h₂, rfl⟩
    exact ⟨l₁ ++ l₂, fun z hz ↦ (List.mem_append.mp hz).elim (h₁ z) (h₂ z), List.prod_append⟩
  have hMsub : M ⊆ L := by
    rintro g ⟨l, hl, rfl⟩
    induction l with
    | nil => exact L.one_mem
    | cons x xs ih =>
      rw [List.prod_cons]
      exact L.mul_mem (hSL (hl x List.mem_cons_self))
        (ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
  let P : Subgroup G :=
    { carrier := M
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      one_mem' := h1
      inv_mem' := fun {x} hx ↦ by
        have hpow : ∀ n : ℕ, x ^ n ∈ M := fun n ↦ by
          induction n with
          | zero => simpa using h1
          | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
        obtain ⟨n, hn, hxn⟩ :=
          isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x, hMsub hx⟩ : L))
        have hmul1 : x ^ (n - 1) * x = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hn]; simpa using congrArg Subtype.val hxn
        exact (eq_inv_of_mul_eq_one_left hmul1).symm ▸ hpow (n - 1) }
  have hcle : Subgroup.closure S ≤ P :=
    (Subgroup.closure_le _).mpr fun s hs ↦ ⟨[s], by simp [hs], List.prod_singleton⟩
  exact fun g hg ↦ hcle hg

private lemma psgsProdSet_mul_T_of_lt {G : Type u} [Group G] {d : ℕ}
    {K : Fin (d + 1) → Subgroup G} {T : Fin d → Finset G} {S : Finset G} [Finite (K 0)]
    (hpart : IsPartialSGS K T) (hS : (S : Set G) ⊆ K ⟨d, Nat.lt_succ_self d⟩)
    (hsatT : ∀ a b : Fin d, ∀ x ∈ T a, ∀ y ∈ T b,
      x * y ∈ psgsProdSet T (Subgroup.closure (S : Set G)) 0)
    (hsatS : ∀ x ∈ S, ∀ b : Fin d, ∀ y ∈ T b,
      x * y ∈ psgsProdSet T (Subgroup.closure (S : Set G)) 0)
    {j : ℕ} (hlt : j < d)
    (hih : ∀ u ∈ psgsProdSet T (Subgroup.closure (S : Set G)) (j + 1),
      ∀ v ∈ psgsProdSet T (Subgroup.closure (S : Set G)) (j + 1),
      u * v ∈ psgsProdSet T (Subgroup.closure (S : Set G)) (j + 1)) :
    ∀ r, r ≤ d → j < r →
      ∀ w ∈ psgsProdSet T (Subgroup.closure (S : Set G)) r, ∀ t ∈ T ⟨j, hlt⟩,
        w * t ∈ psgsProdSet T (Subgroup.closure (S : Set G)) j := by
  intro r hr hjr w hw t ht
  let S_sub := Subgroup.closure (S : Set G)
  have hSle : S_sub ≤ K ⟨d, Nat.lt_succ_self d⟩ := (Subgroup.closure_le _).mpr hS
  by_cases hrlt : r < d
  · rcases hw with ⟨u, hu, s, hs, rfl⟩
    rw [mem_suffixProdSet_of_lt hrlt] at hu
    rcases hu with ⟨x, hxT, u', hu', rfl⟩
    have hw' : u' * s ∈ psgsProdSet T S_sub (r + 1) := ⟨u', hu', s, hs, rfl⟩
    have hw't := psgsProdSet_mul_T_of_lt hpart hS hsatT hsatS hlt hih (r + 1) hrlt (by omega)
      (u' * s) hw' t ht
    rcases hw't with ⟨v, hv, s', hs', heq⟩
    rw [mem_suffixProdSet_of_lt hlt] at hv
    rcases hv with ⟨t', ht'T, v', hv', rfl⟩
    have hxK : x ∈ K ⟨j, Nat.lt_succ_of_lt hlt⟩ :=
      hpart.1 (show (⟨j, _⟩ : Fin (d + 1)) ≤ ⟨r, Nat.lt_succ_of_lt hrlt⟩ by change j ≤ r; omega)
        (hpart.2.1 ⟨r, hrlt⟩ hxT)
    have hxt' := mem_psgsProdSet_of_mem_K hpart hSle j (Nat.le_of_lt hlt)
      (hsatT ⟨r, hrlt⟩ ⟨j, hlt⟩ x hxT t' ht'T)
      ((K _).mul_mem hxK (hpart.2.1 ⟨j, hlt⟩ ht'T))
    rcases hxt' with ⟨z, hz, s'', hs'', hxt_eq⟩
    rw [mem_suffixProdSet_of_lt hlt] at hz
    rcases hz with ⟨t'', ht''T, z', hz', rfl⟩
    have h1 : z' * s'' ∈ psgsProdSet T S_sub (j + 1) := ⟨z', hz', s'', hs'', rfl⟩
    have h2 : v' * s' ∈ psgsProdSet T S_sub (j + 1) := ⟨v', hv', s', hs', rfl⟩
    rcases hih _ h1 _ h2 with ⟨q, hq, sq, hsq, hq_eq⟩
    refine ⟨t'' * q, ?_, sq, hsq, ?_⟩
    · rw [mem_suffixProdSet_of_lt hlt]
      exact ⟨t'', ht''T, q, hq, rfl⟩
    · calc x * u' * s * t = x * ((u' * s) * t) := by group
        _ = x * (t' * v' * s') := by rw [heq]
        _ = (x * t') * (v' * s') := by group
        _ = (t'' * z' * s'') * (v' * s') := by rw [hxt_eq]
        _ = t'' * ((z' * s'') * (v' * s')) := by group
        _ = t'' * (q * sq) := by rw [hq_eq]
        _ = t'' * q * sq := by group
  · have hrd : r = d := Nat.le_antisymm hr (Nat.le_of_not_lt hrlt)
    subst hrd
    rcases hw with ⟨u, hu, s, hs, rfl⟩
    rw [mem_suffixProdSet_of_ge le_rfl] at hu
    rw [hu, one_mul]
    have hS0 : (S : Set G) ⊆ K 0 := hS.trans (hpart.1 (Fin.zero_le _))
    obtain ⟨l, hl, rfl⟩ := closure_eq_list_prod_of_finite hS0 s hs
    induction l generalizing t with
    | nil =>
      rw [List.prod_nil, one_mul]
      refine ⟨t, ?_, 1, S_sub.one_mem, (mul_one t).symm⟩
      rw [mem_suffixProdSet_of_lt hlt]
      exact ⟨t, ht, 1, one_mem_suffixProdSet hpart.2.2.1 (j + 1), (mul_one t).symm⟩
    | cons x xs ih =>
      rw [List.prod_cons, mul_assoc]
      have hxs := ih t ht (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
        (list_prod_mem fun y hy ↦ Subgroup.subset_closure (hl y (List.mem_cons_of_mem x hy)))
      rcases hxs with ⟨v, hv, s', hs', heq⟩
      rw [mem_suffixProdSet_of_lt hlt] at hv
      rcases hv with ⟨t', ht'T, v', hv', rfl⟩
      have hxS : x ∈ S := hl x List.mem_cons_self
      have hxK : x ∈ K ⟨j, Nat.lt_succ_of_lt hlt⟩ :=
        hpart.1 (show (⟨j, Nat.lt_succ_of_lt hlt⟩ : Fin (r + 1)) ≤ ⟨r, Nat.lt_succ_self r⟩ by
          change j ≤ r; omega) (hS hxS)
      have hxt' := mem_psgsProdSet_of_mem_K hpart hSle j (Nat.le_of_lt hlt)
        (hsatS x hxS ⟨j, hlt⟩ t' ht'T) ((K _).mul_mem hxK (hpart.2.1 ⟨j, hlt⟩ ht'T))
      rcases hxt' with ⟨z, hz, s'', hs'', hxt_eq⟩
      rw [mem_suffixProdSet_of_lt hlt] at hz
      rcases hz with ⟨t'', ht''T, z', hz', rfl⟩
      rcases hih (z' * s'') ⟨z', hz', s'', hs'', rfl⟩ (v' * s') ⟨v', hv', s', hs', rfl⟩ with
        ⟨q, hq, sq, hsq, hq_eq⟩
      refine ⟨t'' * q, ?_, sq, hsq, ?_⟩
      · rw [mem_suffixProdSet_of_lt hlt]
        exact ⟨t'', ht''T, q, hq, rfl⟩
      · calc x * (xs.prod * t) = x * (t' * v' * s') := by rw [heq]
          _ = (x * t') * (v' * s') := by group
          _ = (t'' * z' * s'') * (v' * s') := by rw [hxt_eq]
          _ = t'' * ((z' * s'') * (v' * s')) := by group
          _ = t'' * (q * sq) := by rw [hq_eq]
          _ = t'' * q * sq := by group
termination_by r => d - r

private lemma psgsProdSet_mul_closed {G : Type u} [Group G] {d : ℕ}
    {K : Fin (d + 1) → Subgroup G} {T : Fin d → Finset G} {S : Finset G} [Finite (K 0)]
    (hpart : IsPartialSGS K T) (hS : (S : Set G) ⊆ K ⟨d, Nat.lt_succ_self d⟩)
    (hsatT : ∀ a b : Fin d, ∀ x ∈ T a, ∀ y ∈ T b,
      x * y ∈ psgsProdSet T (Subgroup.closure (S : Set G)) 0)
    (hsatS : ∀ x ∈ S, ∀ b : Fin d, ∀ y ∈ T b,
      x * y ∈ psgsProdSet T (Subgroup.closure (S : Set G)) 0) :
    ∀ j, j ≤ d → ∀ u ∈ psgsProdSet T (Subgroup.closure (S : Set G)) j,
      ∀ v ∈ psgsProdSet T (Subgroup.closure (S : Set G)) j,
        u * v ∈ psgsProdSet T (Subgroup.closure (S : Set G)) j := by
  intro j hj
  let S_sub := Subgroup.closure (S : Set G)
  have hSle : S_sub ≤ K ⟨d, Nat.lt_succ_self d⟩ := (Subgroup.closure_le _).mpr hS
  by_cases hlt : j < d
  · have hih := psgsProdSet_mul_closed hpart hS hsatT hsatS (j + 1) hlt
    intro u hu v hv
    rcases hu with ⟨uu, huu, su, hsu, rfl⟩
    rcases hv with ⟨uv, huv, sv, hsv, rfl⟩
    rw [mem_suffixProdSet_of_lt hlt] at huu huv
    rcases huu with ⟨tu, htu, wu, hwu, rfl⟩
    rcases huv with ⟨tv, htv, wv, hwv, rfl⟩
    have hwutv := psgsProdSet_mul_T_of_lt hpart hS hsatT hsatS hlt hih (j + 1) hlt
      (Nat.lt_succ_self j) (wu * su) ⟨wu, hwu, su, hsu, rfl⟩ tv htv
    rcases hwutv with ⟨z, hz, sz, hsz, hz_eq⟩
    rw [mem_suffixProdSet_of_lt hlt] at hz
    rcases hz with ⟨t', ht'T, z', hz', rfl⟩
    have htut' := mem_psgsProdSet_of_mem_K hpart hSle j hj
      (hsatT ⟨j, hlt⟩ ⟨j, hlt⟩ tu htu t' ht'T)
      ((K _).mul_mem (hpart.2.1 ⟨j, hlt⟩ htu) (hpart.2.1 ⟨j, hlt⟩ ht'T))
    rcases htut' with ⟨q, hq, sq, hsq, hq_eq⟩
    rw [mem_suffixProdSet_of_lt hlt] at hq
    rcases hq with ⟨t'', ht''T, q', hq', rfl⟩
    have hmid := hih (q' * sq) ⟨q', hq', sq, hsq, rfl⟩
      ((z' * sz) * (wv * sv)) (hih (z' * sz) ⟨z', hz', sz, hsz, rfl⟩
        (wv * sv) ⟨wv, hwv, sv, hsv, rfl⟩)
    rcases hmid with ⟨m, hm, sm, hsm, hm_eq⟩
    refine ⟨t'' * m, ?_, sm, hsm, ?_⟩
    · rw [mem_suffixProdSet_of_lt hlt]
      exact ⟨t'', ht''T, m, hm, rfl⟩
    · calc (tu * wu * su) * (tv * wv * sv)
          = tu * ((wu * su) * tv) * (wv * sv) := by group
        _ = tu * (t' * z' * sz) * (wv * sv) := by rw [hz_eq]
        _ = (tu * t') * ((z' * sz) * (wv * sv)) := by group
        _ = (t'' * q' * sq) * ((z' * sz) * (wv * sv)) := by rw [hq_eq]
        _ = t'' * ((q' * sq) * ((z' * sz) * (wv * sv))) := by group
        _ = t'' * (m * sm) := by rw [hm_eq]
        _ = t'' * m * sm := by group
  · have hjd : j = d := Nat.le_antisymm hj (Nat.le_of_not_lt hlt)
    subst hjd
    rintro u ⟨uu, huu, su, hsu, rfl⟩ v ⟨uv, huv, sv, hsv, rfl⟩
    rw [mem_suffixProdSet_of_ge le_rfl] at huu huv
    exact ⟨1, by rw [mem_suffixProdSet_of_ge le_rfl], su * sv, S_sub.mul_mem hsu hsv,
      by simp [huu, huv]⟩
termination_by j => d - j

/-- **General PSGS Saturation (`lem:sat_sgs`, `appendix.tex:239-246`)**: if `(K, T)` is a partial
SGS, `S ⊆ K_d`, `(⋃_i T_i) ∪ S` generates `K_0`, and all products in `(⋃_i T_i) × (⋃_i T_i)` and
`S × (⋃_i T_i)` factor in `T_0 · ... · T_{d - 1} · ⟨S⟩`, then `⟨S⟩ = K_d` and each `T_i` is a left
transversal of `K_{i + 1}` in `K_i`. -/
theorem psgs_saturated_all_pairs {G : Type u} [Group G] {d : ℕ}
    {K : Fin (d + 1) → Subgroup G} {T : Fin d → Finset G} {S : Finset G} [Finite (K 0)]
    (hpart : IsPartialSGS K T) (hS : (S : Set G) ⊆ K ⟨d, Nat.lt_succ_self d⟩)
    (hgen : Subgroup.closure ((⋃ i : Fin d, (T i : Set G)) ∪ (S : Set G)) = K 0)
    (hsatT : ∀ a b : Fin d, ∀ x ∈ T a, ∀ y ∈ T b,
      x * y ∈ psgsProdSet T (Subgroup.closure (S : Set G)) 0)
    (hsatS : ∀ x ∈ S, ∀ b : Fin d, ∀ y ∈ T b,
      x * y ∈ psgsProdSet T (Subgroup.closure (S : Set G)) 0) :
    Subgroup.closure (S : Set G) = K ⟨d, Nat.lt_succ_self d⟩ ∧
      ∀ i : Fin d, IsLeftTransversal (K i.castSucc) (K i.succ) (T i : Set G) := by
  let S_sub := Subgroup.closure (S : Set G)
  have hSle : S_sub ≤ K ⟨d, Nat.lt_succ_self d⟩ := (Subgroup.closure_le _).mpr hS
  have hmul := psgsProdSet_mul_closed hpart hS hsatT hsatS 0 (Nat.zero_le d)
  have h1 := one_mem_psgsProdSet hpart.2.2.1 S_sub 0
  have hsub0 := psgsProdSet_subset_H hpart.1 hpart.2.1 hSle (Nat.zero_le d)
  let P : Subgroup G :=
    { carrier := psgsProdSet T S_sub 0
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      one_mem' := h1
      inv_mem' := fun {x} hx ↦ by
        have hpow : ∀ n : ℕ, x ^ n ∈ psgsProdSet T S_sub 0 := fun n ↦ by
          induction n with
          | zero => simpa using h1
          | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
        obtain ⟨n, hn, hxn⟩ :=
          isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x, hsub0 hx⟩ : K 0))
        have hmul1 : x ^ (n - 1) * x = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hn]; simpa using congrArg Subtype.val hxn
        exact (eq_inv_of_mul_eq_one_left hmul1).symm ▸ hpow (n - 1) }
  have hcov : (K 0 : Set G) ⊆ psgsProdSet T S_sub 0 := by
    change (K 0 : Set G) ⊆ (P : Set G)
    rw [SetLike.coe_subset_coe, ← hgen, Subgroup.closure_le]
    rintro g (hgT | hgS)
    · rcases Set.mem_iUnion.mp hgT with ⟨i, hi⟩
      exact ⟨g, mem_suffixProdSet_of_mem_T hpart.2.2.1 hi 0 (Nat.zero_le _),
        1, S_sub.one_mem, (mul_one g).symm⟩
    · exact ⟨1, one_mem_suffixProdSet hpart.2.2.1 0, g, Subgroup.subset_closure hgS,
        (one_mul g).symm⟩
  exact psgs_criterion hpart hSle hcov

private lemma psgsProdSet_mul_closed_abelian {G : Type u} [Group G] {d : ℕ}
    {K : Fin (d + 1) → Subgroup G} {T : Fin d → Finset G} {S_sub : Subgroup G}
    (hpart : IsPartialSGS K T) (hSle : S_sub ≤ K ⟨d, Nat.lt_succ_self d⟩)
    (hab : ∀ x ∈ K 0, ∀ y ∈ K 0, Commute x y)
    (hsatRow : ∀ i : Fin d, ∀ x ∈ T i, ∀ y ∈ T i, x * y ∈ psgsProdSet T S_sub 0) :
    ∀ j, j ≤ d → ∀ u ∈ psgsProdSet T S_sub j, ∀ v ∈ psgsProdSet T S_sub j,
      u * v ∈ psgsProdSet T S_sub j := by
  intro j hj
  by_cases hlt : j < d
  · have hih := psgsProdSet_mul_closed_abelian hpart hSle hab hsatRow (j + 1) hlt
    rintro u ⟨uu, huu, su, hsu, rfl⟩ v ⟨uv, huv, sv, hsv, rfl⟩
    rw [mem_suffixProdSet_of_lt hlt] at huu huv
    rcases huu with ⟨tu, htu, wu, hwu, rfl⟩
    rcases huv with ⟨tv, htv, wv, hwv, rfl⟩
    have htu0 : tu ∈ K 0 := hpart.1 (Fin.zero_le _) (hpart.2.1 ⟨j, hlt⟩ htu)
    have htv0 : tv ∈ K 0 := hpart.1 (Fin.zero_le _) (hpart.2.1 ⟨j, hlt⟩ htv)
    have hwus0 : wu * su ∈ K 0 := hpart.1 (Fin.zero_le _)
      (psgsProdSet_subset_H hpart.1 hpart.2.1 hSle hlt ⟨wu, hwu, su, hsu, rfl⟩)
    have htutv := mem_psgsProdSet_of_mem_K hpart hSle j hj
      (hsatRow ⟨j, hlt⟩ tu htu tv htv)
      ((K _).mul_mem (hpart.2.1 ⟨j, hlt⟩ htu) (hpart.2.1 ⟨j, hlt⟩ htv))
    rcases htutv with ⟨q, hq, sq, hsq, hq_eq⟩
    rw [mem_suffixProdSet_of_lt hlt] at hq
    rcases hq with ⟨t', ht'T, q', hq', rfl⟩
    have hmid := hih (q' * sq) ⟨q', hq', sq, hsq, rfl⟩
      ((wu * su) * (wv * sv)) (hih (wu * su) ⟨wu, hwu, su, hsu, rfl⟩
        (wv * sv) ⟨wv, hwv, sv, hsv, rfl⟩)
    rcases hmid with ⟨m, hm, sm, hsm, hm_eq⟩
    refine ⟨t' * m, ?_, sm, hsm, ?_⟩
    · rw [mem_suffixProdSet_of_lt hlt]
      exact ⟨t', ht'T, m, hm, rfl⟩
    · have hcomm : (wu * su) * tv = tv * (wu * su) := hab (wu * su) hwus0 tv htv0
      calc (tu * wu * su) * (tv * wv * sv)
          = tu * ((wu * su) * tv) * (wv * sv) := by group
        _ = tu * (tv * (wu * su)) * (wv * sv) := by rw [hcomm]
        _ = (tu * tv) * ((wu * su) * (wv * sv)) := by group
        _ = (t' * q' * sq) * ((wu * su) * (wv * sv)) := by rw [hq_eq]
        _ = t' * ((q' * sq) * ((wu * su) * (wv * sv))) := by group
        _ = t' * (m * sm) := by rw [hm_eq]
        _ = t' * m * sm := by group
  · have hjd : j = d := Nat.le_antisymm hj (Nat.le_of_not_lt hlt)
    subst hjd
    rintro u ⟨uu, huu, su, hsu, rfl⟩ v ⟨uv, huv, sv, hsv, rfl⟩
    rw [mem_suffixProdSet_of_ge le_rfl] at huu huv
    exact ⟨1, by rw [mem_suffixProdSet_of_ge le_rfl], su * sv, S_sub.mul_mem hsu hsv,
      by simp [huu, huv]⟩
termination_by j => d - j

/-- **Abelian Common-Row PSGS Saturation (`corol:use_of_ord_op`, `appendix.tex:252-260`)**: when
`K_0` is abelian, saturating only products `x * y` within a common row `T_i` already yields a full
PSGS (with no products involving `S` ever sifted). -/
theorem psgs_saturated_abelian_common_row {G : Type u} [Group G] {d : ℕ}
    {K : Fin (d + 1) → Subgroup G} {T : Fin d → Finset G} {S : Finset G} [Finite (K 0)]
    (hpart : IsPartialSGS K T) (hS : (S : Set G) ⊆ K ⟨d, Nat.lt_succ_self d⟩)
    (hgen : Subgroup.closure ((⋃ i : Fin d, (T i : Set G)) ∪ (S : Set G)) = K 0)
    (hab : ∀ x ∈ K 0, ∀ y ∈ K 0, Commute x y)
    (hsatRow : ∀ i : Fin d, ∀ x ∈ T i, ∀ y ∈ T i,
      x * y ∈ psgsProdSet T (Subgroup.closure (S : Set G)) 0) :
    Subgroup.closure (S : Set G) = K ⟨d, Nat.lt_succ_self d⟩ ∧
      ∀ i : Fin d, IsLeftTransversal (K i.castSucc) (K i.succ) (T i : Set G) := by
  let S_sub := Subgroup.closure (S : Set G)
  have hSle : S_sub ≤ K ⟨d, Nat.lt_succ_self d⟩ := (Subgroup.closure_le _).mpr hS
  have hmul := psgsProdSet_mul_closed_abelian hpart hSle hab hsatRow 0 (Nat.zero_le d)
  have h1 := one_mem_psgsProdSet hpart.2.2.1 S_sub 0
  have hsub0 := psgsProdSet_subset_H hpart.1 hpart.2.1 hSle (Nat.zero_le d)
  let P : Subgroup G :=
    { carrier := psgsProdSet T S_sub 0
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      one_mem' := h1
      inv_mem' := fun {x} hx ↦ by
        have hpow : ∀ n : ℕ, x ^ n ∈ psgsProdSet T S_sub 0 := fun n ↦ by
          induction n with
          | zero => simpa using h1
          | succ n ih => rw [pow_succ]; exact hmul _ ih _ hx
        obtain ⟨n, hn, hxn⟩ :=
          isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x, hsub0 hx⟩ : K 0))
        have hmul1 : x ^ (n - 1) * x = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hn]; simpa using congrArg Subtype.val hxn
        exact (eq_inv_of_mul_eq_one_left hmul1).symm ▸ hpow (n - 1) }
  have hcov : (K 0 : Set G) ⊆ psgsProdSet T S_sub 0 := by
    change (K 0 : Set G) ⊆ (P : Set G)
    rw [SetLike.coe_subset_coe, ← hgen, Subgroup.closure_le]
    rintro g (hgT | hgS)
    · rcases Set.mem_iUnion.mp hgT with ⟨i, hi⟩
      exact ⟨g, mem_suffixProdSet_of_mem_T hpart.2.2.1 hi 0 (Nat.zero_le _),
        1, S_sub.one_mem, (mul_one g).symm⟩
    · exact ⟨1, one_mem_suffixProdSet hpart.2.2.1 0, g, Subgroup.subset_closure hgS,
        (one_mul g).symm⟩
  exact psgs_criterion hpart hSle hcov

/-! ### Relational Representation of PSGS and Prototypes (`SubgroupComputation.tex:67-77`) -/

/-- Sort profile `numb^k ++ (numb^k ++ T^2)` of a relational transversal table `R`
(`SubgroupComputation.tex:71`). -/
abbrev psgsTableWord (k : ℕ) (wt : List VarSort) : List VarSort :=
  List.replicate k .numb ++ (List.replicate k .numb ++ (wt ++ wt))

/-- Sort profile `numb^r ++ T^2` of a relational residual list `S` (`r = 2 * |T|` in
`SubgroupComputation.tex:73`). -/
abbrev psgsListWord (r : ℕ) (wt : List VarSort) : List VarSort :=
  List.replicate r .numb ++ (wt ++ wt)

lemma psgsTableWord_length (k : ℕ) (wt : List VarSort) :
    (psgsTableWord k wt).length = k + (k + (wt.length + wt.length)) := by
  simp [psgsTableWord]

lemma psgsListWord_length (r : ℕ) (wt : List VarSort) :
    (psgsListWord r wt).length = r + (wt.length + wt.length) := by
  simp [psgsListWord]

lemma psgsTableWord_getElem_numb (k : ℕ) (wt : List VarSort) {idx : ℕ} (h : idx < 2 * k) :
    (psgsTableWord k wt)[idx]'(by simp; omega) = .numb := by
  by_cases h1 : idx < k
  · rw [List.getElem_append_left (by simpa using h1)]; simp
  · rw [List.getElem_append_right (by simp; omega),
      List.getElem_append_left (by simp; omega)]; simp

lemma psgsTableWord_getElem_wt_left (k : ℕ) (wt : List VarSort) (i : Fin wt.length) :
    (psgsTableWord k wt)[2 * k + i.val]'(by have := i.isLt; simp; omega) = wt[i] := by
  rw [List.getElem_append_right (by simp; omega),
    List.getElem_append_right (by simp; omega),
    List.getElem_append_left (by have := i.isLt; simp; omega)]
  congr 1; simp; omega

lemma psgsTableWord_getElem_wt_right (k : ℕ) (wt : List VarSort) (i : Fin wt.length) :
    (psgsTableWord k wt)[(2 * k + wt.length) + i.val]'(by have := i.isLt; simp; omega) =
      wt[i] := by
  rw [List.getElem_append_right (by simp; omega),
    List.getElem_append_right (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

lemma psgsListWord_getElem_numb (r : ℕ) (wt : List VarSort) {idx : ℕ} (h : idx < r) :
    (psgsListWord r wt)[idx]'(by simp; omega) = .numb := by
  rw [List.getElem_append_left (by simpa using h)]; simp

lemma psgsListWord_getElem_wt_left (r : ℕ) (wt : List VarSort) (i : Fin wt.length) :
    (psgsListWord r wt)[r + i.val]'(by have := i.isLt; simp; omega) = wt[i] := by
  rw [List.getElem_append_right (by simp),
    List.getElem_append_left (by simp)]
  congr 1; simp

lemma psgsListWord_getElem_wt_right (r : ℕ) (wt : List VarSort) (i : Fin wt.length) :
    (psgsListWord r wt)[(r + wt.length) + i.val]'(by have := i.isLt; simp; omega) =
      wt[i] := by
  rw [List.getElem_append_right (by simp; omega),
    List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

/-- Slice `R(μ, ν, ·, ·)` of a transversal-table relation `R` at row `μ` and column `ν`. -/
@[expose]
def psgsTableSlice {A : Type u} [Fintype A] {k : ℕ} {wt : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (μ ν : Tuple A (List.replicate k .numb)) : Tuple A (wt ++ wt) → Prop :=
  fun st ↦ R_rel (appendTuple μ (appendTuple ν st))

lemma psgsTableSlice_apply {A : Type u} [Fintype A] {k : ℕ} {wt : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (μ ν : Tuple A (List.replicate k .numb)) (st : Tuple A (wt ++ wt)) :
    psgsTableSlice R_rel μ ν st ↔ R_rel (appendTuple μ (appendTuple ν st)) := Iff.rfl

/-- Slice `S(λ, ·, ·)` of a residual-list relation `S` at index `λ`. -/
@[expose]
def psgsListSlice {A : Type u} [Fintype A] {r : ℕ} {wt : List VarSort}
    (S_rel : Tuple A (psgsListWord r wt) → Prop)
    (lam : Tuple A (List.replicate r .numb)) : Tuple A (wt ++ wt) → Prop :=
  fun st ↦ S_rel (appendTuple lam st)

lemma psgsListSlice_apply {A : Type u} [Fintype A] {r : ℕ} {wt : List VarSort}
    (S_rel : Tuple A (psgsListWord r wt) → Prop)
    (lam : Tuple A (List.replicate r .numb)) (st : Tuple A (wt ++ wt)) :
    psgsListSlice S_rel lam st ↔ S_rel (appendTuple lam st) := Iff.rfl

/-- Set of permutations occurring in row `μ` of a transversal-table relation `R`. -/
@[expose]
def psgsRowSetAt {A : Type u} [Fintype A] {k : ℕ} {wt : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (μ : Tuple A (List.replicate k .numb)) : Set (Equiv.Perm (Tuple A wt)) :=
  {σ | ∃ ν : Tuple A (List.replicate k .numb), IsPermGraph (psgsTableSlice R_rel μ ν) σ}

/-- Set of permutations occurring in row `i < |A|^k` of `R_rel`. -/
@[expose]
def psgsRowPermSet {A : Type u} [Fintype A] {k : ℕ} {wt : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (i : Fin ((Fintype.card A) ^ k)) : Set (Equiv.Perm (Tuple A wt)) :=
  psgsRowSetAt R_rel (natToNumbTuple A k i.val)

/-- Relational representation `(R_rel, S_rel)` of a PSGS prototype for a chain `(K_i)_{i = 0}^{n^k}`
with residual index width `r` and occupied residual-list length `m` (`SubgroupComputation.tex:67-77,
135-144`). -/
structure RepresentsPSGSPrototypeCount (k r m : ℕ) {A : Type u} [Fintype A] {wt : List VarSort}
    (K : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt)))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (S_rel : Tuple A (psgsListWord r wt) → Prop) : Prop where
  /-- The subgroup chain `K` is descending. -/
  antitone : Antitone K
  /-- Each step `[K_i : K_{i + 1}]` has index at most `|A|^k`. -/
  relIndex_le : ∀ i : Fin ((Fintype.card A) ^ k),
    (K i.succ).relIndex (K i.castSucc) ≤ (Fintype.card A) ^ k
  /-- Table entries outside `numbTupleVal μ < |A|^k` and `numbTupleVal ν < |A|^k` are empty. -/
  table_out_empty : ∀ μ ν : Tuple A (List.replicate k .numb),
    (Fintype.card A) ^ k ≤ numbTupleVal μ ∨ (Fintype.card A) ^ k ≤ numbTupleVal ν →
      ∀ st, ¬ psgsTableSlice R_rel μ ν st
  /-- Each row `i < |A|^k` occupies a non-empty initial segment `0 .. c - 1` (`1 ≤ c ≤ |A|^k`),
  starts with `1` at column `0`, and stores pairwise distinct `K_{i + 1}`-coset representatives in
  `K_i`. -/
  row_seg : ∀ i : Fin ((Fintype.card A) ^ k), ∃ c : ℕ, 1 ≤ c ∧ c ≤ (Fintype.card A) ^ k ∧
    (∀ ν : Tuple A (List.replicate k .numb), numbTupleVal ν < c →
      ∃ σ ∈ K i.castSucc, IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν) σ) ∧
    (∀ ν : Tuple A (List.replicate k .numb), c ≤ numbTupleVal ν →
      ∀ st, ¬ psgsTableSlice R_rel (natToNumbTuple A k i.val) ν st) ∧
    IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) (natToNumbTuple A k 0)) 1 ∧
    ∀ ν₁ ν₂ : Tuple A (List.replicate k .numb), ∀ σ₁ σ₂,
      IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν₁) σ₁ →
      IsPermGraph (psgsTableSlice R_rel (natToNumbTuple A k i.val) ν₂) σ₂ →
      σ₁⁻¹ * σ₂ ∈ K i.succ → ν₁ = ν₂
  /-- Occupied residual count satisfies `1 ≤ m ≤ (|A| + 1)^r`. -/
  list_count_bounds : 1 ≤ m ∧ m ≤ (Fintype.card A + 1) ^ r
  /-- Non-empty slices of `S_rel` occupy `numbTupleVal lam < m` and lie in `K_{n^k}`. -/
  list_occupied : ∀ lam : Tuple A (List.replicate r .numb), numbTupleVal lam < m →
    ∃ σ ∈ K ⟨(Fintype.card A) ^ k, Nat.lt_succ_self _⟩, IsPermGraph (psgsListSlice S_rel lam) σ
  /-- Slices of `S_rel` at `m ≤ numbTupleVal lam` are empty. -/
  list_empty : ∀ lam : Tuple A (List.replicate r .numb), m ≤ numbTupleVal lam →
    ∀ st, ¬ psgsListSlice S_rel lam st
  /-- Slot `0` of `S_rel` holds the identity permutation `1`. -/
  list_zero_one : IsPermGraph (psgsListSlice S_rel (natToNumbTuple A r 0)) 1
  /-- The union of all table rows and `S_rel` generates `K_0`. -/
  generates : Subgroup.closure
    ((⋃ i : Fin ((Fintype.card A) ^ k), psgsRowPermSet R_rel i) ∪ definedPermSet S_rel) = K 0

/-- Relational representation of a PSGS prototype (`SubgroupComputation.tex:67-77, 135-144`). -/
@[expose]
def RepresentsPSGSPrototype (k r : ℕ) {A : Type u} [Fintype A] {wt : List VarSort}
    (K : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt)))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (S_rel : Tuple A (psgsListWord r wt) → Prop) : Prop :=
  ∃ m : ℕ, RepresentsPSGSPrototypeCount k r m K R_rel S_rel

/-- Irredundant PSGS prototype for `r = 2 * |T|` (`FP + ord`), carrying the subgroup-order
doubling invariant `2 ^ (m - 1) ≤ |⟨S⟩|` (`SubgroupComputation.tex:240`, `appendix.tex:119`). -/
@[expose]
def RepresentsOrdPSGSPrototype (k : ℕ) {A : Type u} [Fintype A] {wt : List VarSort}
    (K : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt)))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (S_rel : Tuple A (psgsListWord (2 * wt.length) wt) → Prop) : Prop :=
  ∃ m : ℕ, RepresentsPSGSPrototypeCount k (2 * wt.length) m K R_rel S_rel ∧
    2 ^ (m - 1) ≤ Nat.card (groupSpan S_rel)

/-- Relational representation `(R_rel, S_rel)` of a full PSGS (`SubgroupComputation.tex:67-77`). -/
structure RepresentsPSGS (k r : ℕ) {A : Type u} [Fintype A] {wt : List VarSort}
    (K : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt)))
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (S_rel : Tuple A (psgsListWord r wt) → Prop) : Prop where
  /-- Underlying PSGS prototype invariants. -/
  proto : RepresentsPSGSPrototype k r K R_rel S_rel
  /-- Every row `i < |A|^k` is a full left transversal of `K_{i + 1}` in `K_i`. -/
  row_transversal : ∀ i : Fin ((Fintype.card A) ^ k),
    IsLeftTransversal (K i.castSucc) (K i.succ) (psgsRowPermSet R_rel i)
  /-- The residual relation `S_rel` generates `K_{|A|^k}`. -/
  residual_span : groupSpan S_rel = K ⟨(Fintype.card A) ^ k, Nat.lt_succ_self _⟩

lemma representsPSGSPrototypeCount_slice_dichotomy {k r m : ℕ} {A : Type u} [Fintype A]
    {wt : List VarSort} {K : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))}
    {R_rel : Tuple A (psgsTableWord k wt) → Prop} {S_rel : Tuple A (psgsListWord r wt) → Prop}
    (hP : RepresentsPSGSPrototypeCount k r m K R_rel S_rel) :
    (∀ μ ν : Tuple A (List.replicate k .numb),
      (∀ st, ¬ psgsTableSlice R_rel μ ν st) ∨ ∃ σ, IsPermGraph (psgsTableSlice R_rel μ ν) σ) ∧
    (∀ lam : Tuple A (List.replicate r .numb),
      (∀ st, ¬ psgsListSlice S_rel lam st) ∨ ∃ σ, IsPermGraph (psgsListSlice S_rel lam) σ) := by
  refine ⟨fun μ ν ↦ ?_, fun lam ↦ ?_⟩
  · by_cases hμ : numbTupleVal μ < (Fintype.card A) ^ k
    · obtain ⟨c, _, _, hocc, hemp, _, _⟩ := hP.row_seg ⟨numbTupleVal μ, hμ⟩
      have hμeq : natToNumbTuple A k (numbTupleVal μ) = μ := natToNumbTuple_numbTupleVal μ
      by_cases hν : numbTupleVal ν < c
      · obtain ⟨σ, _, hσ⟩ := hocc ν hν
        rw [hμeq] at hσ; exact Or.inr ⟨σ, hσ⟩
      · left; intro st; have he := hemp ν (Nat.le_of_not_lt hν) st; rwa [hμeq] at he
    · exact Or.inl (hP.table_out_empty μ ν (Or.inl (Nat.le_of_not_lt hμ)))
  · by_cases hlam : numbTupleVal lam < m
    · obtain ⟨σ, _, hσ⟩ := hP.list_occupied lam hlam; exact Or.inr ⟨σ, hσ⟩
    · exact Or.inl (hP.list_empty lam (Nat.le_of_not_lt hlam))

/-- Classical `Finset` view of row `i < |A|^k` of `R_rel`. -/
noncomputable def psgsRowFinset {A : Type u} [Fintype A] {k : ℕ} {wt : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (i : Fin ((Fintype.card A) ^ k)) : Finset (Equiv.Perm (Tuple A wt)) := by
  classical
  exact Finset.univ.filter fun σ ↦ σ ∈ psgsRowPermSet R_rel i

lemma mem_psgsRowFinset_iff {A : Type u} [Fintype A] {k : ℕ} {wt : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (i : Fin ((Fintype.card A) ^ k)) (σ : Equiv.Perm (Tuple A wt)) :
    σ ∈ psgsRowFinset R_rel i ↔ σ ∈ psgsRowPermSet R_rel i := by
  classical
  simp [psgsRowFinset]

lemma coe_psgsRowFinset {A : Type u} [Fintype A] {k : ℕ} {wt : List VarSort}
    (R_rel : Tuple A (psgsTableWord k wt) → Prop)
    (i : Fin ((Fintype.card A) ^ k)) :
    (psgsRowFinset R_rel i : Set (Equiv.Perm (Tuple A wt))) = psgsRowPermSet R_rel i := by
  ext σ; exact mem_psgsRowFinset_iff R_rel i σ

lemma representsPSGSPrototypeCount_isPartialSGS {k r m : ℕ} {A : Type u} [Fintype A]
    {wt : List VarSort} {K : Fin ((Fintype.card A) ^ k + 1) → Subgroup (Equiv.Perm (Tuple A wt))}
    {R_rel : Tuple A (psgsTableWord k wt) → Prop} {S_rel : Tuple A (psgsListWord r wt) → Prop}
    (hP : RepresentsPSGSPrototypeCount k r m K R_rel S_rel) :
    IsPartialSGS K (psgsRowFinset R_rel) := by
  classical
  refine ⟨hP.antitone, fun i σ hσ ↦ ?_, fun i ↦ ?_, fun i σ₁ h₁ σ₂ h₂ hmul ↦ ?_⟩
  · rw [Finset.mem_coe, mem_psgsRowFinset_iff] at hσ
    rcases hσ with ⟨ν, hν⟩
    obtain ⟨c, hc1, _, hocc, hemp, _, _⟩ := hP.row_seg i
    by_cases hlt : numbTupleVal ν < c
    · obtain ⟨τ, hτK, hτ⟩ := hocc ν hlt
      exact (isPermGraph_unique hν hτ) ▸ hτK
    · obtain ⟨s₀⟩ : Nonempty (Tuple A wt) := by
        have hpos : 0 < (Fintype.card A) ^ k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
        by_cases hk0 : k = 0
        · subst hk0
          have := numbTupleVal_zero ν
          omega
        · have hn : 0 < Fintype.card A := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0, zero_pow hk0] at hpos; omega
          have hA : Nonempty A := Fintype.card_pos_iff.mp hn
          exact @tuple_nonempty_of_nonempty A _ hA wt
      exact False.elim (hemp ν (Nat.le_of_not_lt hlt) (appendTuple s₀ (σ s₀))
        ((hν s₀ (σ s₀)).mpr rfl))
  · rw [mem_psgsRowFinset_iff]
    obtain ⟨_, _, _, _, _, h1, _⟩ := hP.row_seg i
    exact ⟨natToNumbTuple A k 0, h1⟩
  · rw [mem_psgsRowFinset_iff] at h₁ h₂
    rcases h₁ with ⟨ν₁, hν₁⟩; rcases h₂ with ⟨ν₂, hν₂⟩
    obtain ⟨_, _, _, _, _, _, hdist⟩ := hP.row_seg i
    have hνeq := hdist ν₁ ν₂ σ₁ σ₂ hν₁ hν₂ hmul
    subst hνeq
    exact isPermGraph_unique hν₁ hν₂

/-! ### Pure Partial-Sifting Trace and `FPC` / `FP + ord` Formulas (`lem:fpc_sift`) -/

/-- Single coset-stripping step on a transversal row `rowSet` with membership predicate `inNext`:
returns `some (τ⁻¹ * g)` if there is a unique `τ ∈ rowSet` satisfying `inNext (τ⁻¹ * g)`, and
`none` otherwise. -/
noncomputable def partialSiftStep {G : Type u} [Group G]
    (rowSet : Set G) (inNext : G → Prop) (g : G) : Option G := by
  classical
  exact if h : ∃ τ ∈ rowSet, inNext (τ⁻¹ * g) ∧ ∀ τ' ∈ rowSet, inNext (τ'⁻¹ * g) → τ' = τ
    then some (h.choose⁻¹ * g) else none

lemma partialSiftStep_eq_some_iff {G : Type u} [Group G]
    (rowSet : Set G) (inNext : G → Prop) (g h : G) :
    partialSiftStep rowSet inNext g = some h ↔
      ∃ τ ∈ rowSet, inNext (τ⁻¹ * g) ∧
        (∀ τ' ∈ rowSet, inNext (τ'⁻¹ * g) → τ' = τ) ∧ τ⁻¹ * g = h := by
  classical
  dsimp only [partialSiftStep]
  split_ifs with hex
  · simp only [Option.some.injEq]
    refine ⟨fun heq ↦ ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1,
        hex.choose_spec.2.2, heq⟩,
      fun ⟨τ, hτ, hin, _, heq⟩ ↦ ?_⟩
    rw [← hex.choose_spec.2.2 τ hτ hin, heq]
  · simp only [false_iff, not_exists, not_and]
    intro τ hτ hin huniq _
    exact hex ⟨τ, hτ, hin, huniq⟩

lemma partialSiftStep_eq_none_iff {G : Type u} [Group G]
    (rowSet : Set G) (inNext : G → Prop) (g : G) :
    partialSiftStep rowSet inNext g = none ↔
      ¬ ∃ τ ∈ rowSet, inNext (τ⁻¹ * g) ∧ ∀ τ' ∈ rowSet, inNext (τ'⁻¹ * g) → τ' = τ := by
  classical
  dsimp only [partialSiftStep]
  split_ifs with hex <;> simp [hex]

/-- Partial sifting trace `partialSiftAt d rowSet inNext σ m` giving `some g_m` if `m ≤ d` is
reached during the first `d` steps of `alg:sift` on `σ`, and `none` otherwise
(`appendix.tex:40-66`). -/
@[expose]
noncomputable def partialSiftAt {G : Type u} [Group G] (d : ℕ)
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) : ℕ → Option G
  | 0 => some σ
  | m + 1 =>
    if h : m < d then
      (partialSiftAt d rowSet inNext σ m).bind (partialSiftStep (rowSet ⟨m, h⟩) (inNext ⟨m, h⟩))
    else none

@[simp] lemma partialSiftAt_zero {G : Type u} [Group G] (d : ℕ)
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) :
    partialSiftAt d rowSet inNext σ 0 = some σ := by rfl

lemma partialSiftAt_succ_of_lt {G : Type u} [Group G] {d : ℕ}
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) {m : ℕ} (hm : m < d) :
    partialSiftAt d rowSet inNext σ (m + 1) =
      (partialSiftAt d rowSet inNext σ m).bind (partialSiftStep (rowSet ⟨m, hm⟩) (inNext ⟨m,
        hm⟩)) :=
  by simp [partialSiftAt, hm]

lemma partialSiftAt_succ_of_not_lt {G : Type u} [Group G] {d : ℕ}
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) {m : ℕ} (hm : ¬ m < d) :
    partialSiftAt d rowSet inNext σ (m + 1) = none := by
  simp [partialSiftAt, hm]

lemma partialSiftAt_none_mono {G : Type u} [Group G] {d : ℕ}
    {rowSet : Fin d → Set G} {inNext : Fin d → G → Prop} {σ : G} {m : ℕ}
    (h : partialSiftAt d rowSet inNext σ m = none) :
    ∀ m', m ≤ m' → partialSiftAt d rowSet inNext σ m' = none := by
  intro m' hmm'
  induction hmm' with
  | refl => exact h
  | @step n _ ih => simp [partialSiftAt, ih]

lemma partialSiftAt_gt_d {G : Type u} [Group G] {d : ℕ}
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) {m : ℕ} (hm : d < m) :
    partialSiftAt d rowSet inNext σ m = none := by
  obtain ⟨m', rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le d) hm))
  have hnot : ¬ m' < d := by omega
  simp [partialSiftAt, hnot]

/-- Halting level `L ≤ d` of partial sifting: the unique `L` with `(partialSiftAt ... L).isSome`
and `(partialSiftAt ... (L + 1)).isNone` (`SubgroupComputation.tex:110`, `appendix.tex:68-73`). -/
noncomputable def partialSiftLevel {G : Type u} [Group G] (d : ℕ)
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) : ℕ := by
  classical
  exact Nat.find (⟨d, partialSiftAt_gt_d rowSet inNext σ (Nat.lt_succ_self d)⟩ :
    ∃ L, partialSiftAt d rowSet inNext σ (L + 1) = none)

lemma partialSiftLevel_le {G : Type u} [Group G] (d : ℕ)
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) :
    partialSiftLevel d rowSet inNext σ ≤ d := by
  classical
  exact Nat.find_min' _ (partialSiftAt_gt_d rowSet inNext σ (Nat.lt_succ_self d))

lemma partialSiftLevel_spec {G : Type u} [Group G] (d : ℕ)
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) :
    let L := partialSiftLevel d rowSet inNext σ
    (∀ m ≤ L, (partialSiftAt d rowSet inNext σ m).isSome) ∧
      (∀ m, L < m → partialSiftAt d rowSet inNext σ m = none) := by
  classical
  let hex : ∃ L, partialSiftAt d rowSet inNext σ (L + 1) = none :=
    ⟨d, partialSiftAt_gt_d rowSet inNext σ (Nat.lt_succ_self d)⟩
  dsimp only [partialSiftLevel]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ partialSiftAt_none_mono (Nat.find_spec hex) m hm⟩
  cases m with
  | zero => simp [partialSiftAt]
  | succ m' =>
    rw [Option.isSome_iff_ne_none]
    intro hnone
    have hle := Nat.find_min' hex hnone
    omega

/-- Final residue `g_L` of partial sifting (`SubgroupComputation.tex:111-113`,
`appendix.tex:73-75`). -/
noncomputable def partialSiftRes {G : Type u} [Group G] (d : ℕ)
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) : G :=
  (partialSiftAt d rowSet inNext σ (partialSiftLevel d rowSet inNext σ)).get
    ((partialSiftLevel_spec d rowSet inNext σ).1 _ le_rfl)

lemma partialSiftAt_level_eq_some {G : Type u} [Group G] (d : ℕ)
    (rowSet : Fin d → Set G) (inNext : Fin d → G → Prop) (σ : G) :
    partialSiftAt d rowSet inNext σ (partialSiftLevel d rowSet inNext σ) =
      some (partialSiftRes d rowSet inNext σ) := by
  unfold partialSiftRes
  exact Option.get_mem _

/-- Bridge from `partialSiftLevel` / `partialSiftRes` to `sift` (`alg:sift`,
`SubgroupComputation.tex:110-114`): when each `T i` has pairwise distinct `H_{i + 1}`-cosets,
`partialSiftLevel` and `partialSiftRes` agree 1-to-1 with `sift T inH σ`. -/
theorem partialSift_eq_sift {G : Type u} [Group G] [DecidableEq G] {d : ℕ}
    {H : Fin (d + 1) → Subgroup G} {T : Fin d → Finset G} {inH : Fin d → G → Bool}
    (hpart : IsPartialSGS H T) (hinH : ∀ i g, inH i g = true ↔ g ∈ H i.succ) (σ : G) :
    let rowSet := fun i : Fin d ↦ (T i : Set G)
    let inNext := fun (i : Fin d) (g : G) ↦ g ∈ H i.succ
    match sift T inH σ with
    | .accepted =>
      partialSiftLevel d rowSet inNext σ = d ∧ partialSiftRes d rowSet inNext σ = 1
    | .failed g lvl =>
      partialSiftLevel d rowSet inNext σ = lvl ∧ partialSiftRes d rowSet inNext σ = g := by
  let rowSet := fun i : Fin d ↦ (T i : Set G)
  let inNext := fun (i : Fin d) (g : G) ↦ g ∈ H i.succ
  have hloop : ∀ (k_rem m : ℕ) (hm : m ≤ d) (g : G), d - m = k_rem →
      partialSiftAt d rowSet inNext σ m = some g →
        match siftFrom T inH m hm g with
        | .accepted =>
          partialSiftLevel d rowSet inNext σ = d ∧ partialSiftRes d rowSet inNext σ = 1
        | .failed r lvl =>
          partialSiftLevel d rowSet inNext σ = lvl ∧ partialSiftRes d rowSet inNext σ = r := by
    intro k_rem
    induction k_rem with
    | zero =>
      intro m hm g hrem hgm
      have h : ¬ m < d := by omega
      rw [siftFrom_of_not_lt T inH hm h g]
      have hmd : m = d := by omega
      subst hmd
      have hL : partialSiftLevel m rowSet inNext σ = m := by
        have hle := partialSiftLevel_le m rowSet inNext σ
        have hsp := partialSiftLevel_spec m rowSet inNext σ
        by_contra hne
        have hnone := hsp.2 m (lt_of_le_of_ne hle hne)
        rw [hgm] at hnone; cases hnone
      have hres := partialSiftAt_level_eq_some m rowSet inNext σ
      rw [hL, hgm] at hres
      have hrg : partialSiftRes m rowSet inNext σ = g := Option.some.inj hres.symm
      by_cases hg1 : g = 1 <;> simp [hg1, hL, hrg]
    | succ k' ih =>
      intro m hm g hrem hgm
      have h : m < d := by omega
      let cands := (T ⟨m, h⟩).filter (fun τ ↦ inH ⟨m, h⟩ (τ⁻¹ * g) = true)
      by_cases hc : cands.card = 1
      · obtain ⟨τ₀, hτ₀⟩ := Finset.card_eq_one.mp hc
        have hmem₀ : τ₀ ∈ cands := by rw [hτ₀]; exact Finset.mem_singleton_self τ₀
        have hτ₀T : τ₀ ∈ T ⟨m, h⟩ := (Finset.mem_filter.mp hmem₀).1
        have hτ₀B : inH ⟨m, h⟩ (τ₀⁻¹ * g) = true := (Finset.mem_filter.mp hmem₀).2
        have huniqB : ∀ τ ∈ T ⟨m, h⟩, inH ⟨m, h⟩ (τ⁻¹ * g) = true → τ = τ₀ := fun τ h1 h2 ↦ by
          have : τ ∈ cands := Finset.mem_filter.mpr ⟨h1, h2⟩
          rwa [hτ₀, Finset.mem_singleton] at this
        rw [siftFrom_of_lt_eq_one T inH hm h g hτ₀T hτ₀B huniqB]
        have hst : partialSiftStep (rowSet ⟨m, h⟩) (inNext ⟨m, h⟩) g = some (τ₀⁻¹ * g) :=
          (partialSiftStep_eq_some_iff _ _ _ _).mpr ⟨τ₀, hτ₀T, (hinH _ _).mp hτ₀B,
            fun τ' h1 h2 ↦ huniqB τ' h1 ((hinH _ _).mpr h2), rfl⟩
        have hm1 : partialSiftAt d rowSet inNext σ (m + 1) = some (τ₀⁻¹ * g) := by
          rw [partialSiftAt_succ_of_lt rowSet inNext σ h, hgm]
          exact hst
        exact ih (m + 1) h (τ₀⁻¹ * g) (by omega) hm1
      · rw [siftFrom_of_lt_card_ne_one T inH hm h g hc]
        have hle1 : cands.card ≤ 1 := Finset.card_le_one.mpr fun τ₁ h₁ τ₂ h₂ ↦
          hpart.2.2.2 ⟨m, h⟩ τ₁ (Finset.mem_filter.mp h₁).1 τ₂ (Finset.mem_filter.mp h₂).1
            (by rw [show τ₁⁻¹ * τ₂ = (τ₁⁻¹ * g) * (τ₂⁻¹ * g)⁻¹ by group]
                exact (H _).mul_mem ((hinH _ _).mp (Finset.mem_filter.mp h₁).2)
                  ((H _).inv_mem ((hinH _ _).mp (Finset.mem_filter.mp h₂).2)))
        have hemp : cands = ∅ := Finset.card_eq_zero.mp (by omega)
        have hst : partialSiftStep (rowSet ⟨m, h⟩) (inNext ⟨m, h⟩) g = none :=
          (partialSiftStep_eq_none_iff _ _ _).mpr fun ⟨τ, hτT, hτH, _⟩ ↦ by
            have : τ ∈ cands := Finset.mem_filter.mpr ⟨hτT, (hinH _ _).mpr hτH⟩
            rw [hemp] at this; exact Finset.notMem_empty τ this
        have hm1 : partialSiftAt d rowSet inNext σ (m + 1) = none := by
          rw [partialSiftAt_succ_of_lt rowSet inNext σ h, hgm]
          exact hst
        have hL : partialSiftLevel d rowSet inNext σ = m := by
          have hsp := partialSiftLevel_spec d rowSet inNext σ
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hnone := hsp.2 m hlt; rw [hgm] at hnone; cases hnone
          · have hsome := hsp.1 (m + 1) hgt; rw [hm1] at hsome; simp at hsome
        have hres := partialSiftAt_level_eq_some d rowSet inNext σ
        rw [hL, hgm] at hres
        exact ⟨hL, Option.some.inj hres.symm⟩
  exact hloop (d - 0) 0 (Nat.zero_le d) σ rfl rfl

end Papers.arxiv_2609_00499
