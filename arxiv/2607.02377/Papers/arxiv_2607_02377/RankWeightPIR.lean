module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhua Zheng, Yang Xu, Yidan Chen, Haibin
   Kan, Guangyue Han, "Generalized Rank Weight and Extended Generalized Poset Weight Defined For
   Codes Over Rings: A Galois Connection Approach", arXiv:2607.02377 (v4),
   https://arxiv.org/abs/2607.02377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.QuasiFrobenius.ChainRing
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2607_02377.GaloisDuality
import Mathlib.Tactic

/-!
# Generalized Rank Weights Over Principal Ideal Rings (`arXiv:2607.02377v4`)

Formalization of Subsection 4.1 of Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, and Guangyue
Han, *Generalized Rank Weight and Extended Generalized Poset Weight Defined For Codes Over Rings:
A Galois Connection Approach* (`arXiv:2607.02377v4`), proved under standard Lean axioms.

Given a ring $R$, a left $R$-module $M$, and an index type $\Omega$, this module defines
elementwise and subcode rank supports (`rankSupportElem`, `rankSupport`), constant product
submodules $U^{\Omega}$ (`piConstSubmodule`), generalized rank weights (`genRankWeight`), rank
profiles (`rankProfile`), and minimal rank weights (`minRankWeight`) via canonical generator
ranks (`Submodule.spanFinrank`). Over a principal left ideal ring $R$ and a finitely generated
left $R$-module $M$, we establish the submodule characterizations of generalized rank weights and
rank profiles, prove that $(\varphi, \psi)$ forms an integer Galois connection with step bound
$|\Omega|$, derive both Singleton bounds and the generalized Singleton bound, introduce MRD,
QMRD, NMRD, $i$-MRD, and $(h, r)$-evasive rank-metric codes together with their structural
implications, establish the free-submodule profile formula and free-hull weight invariance over
two-sided chain rings, and verify specialization to right $R$-modules via $R^{\mathrm{op}}$.

## Main declarations

- **Rank supports and product submodules**: `rankSupportElem`, `rankSupport`, `piConstSubmodule`,
  `rankSupportElem_le_iff`, `rankSupport_le_iff`, `rankSupport_span_singleton`.
- **Generalized rank weights and profiles**: `genRankWeight`, `rankProfile`, `minRankWeight`,
  `isLeast_genRankWeight`, `isGreatest_rankProfile`, `genRankWeight_eq_sInf_submodule`,
  `rankProfile_eq_sSup_le`.
- **Galois connection and Singleton bounds**: `isIntGaloisConnection_genRankWeight`,
  `rankProfile_zero`, `rankProfile_step_le_card`, `genRankWeight_add_one_le_add_card`,
  `minRankWeight_eq_sInf_ne_bot`, `minRankWeight_eq_sInf_elem`,
  `one_le_minRankWeight_and_le_card`, `spanFinrank_le_pi_sub_minRankWeight`,
  `spanFinrank_le_card_mul_sub_minRankWeight`, `genRankWeight_le_generalized_singleton`,
  `genRankWeight_eq_generalized_singleton_of_modEq`.
- **MRD-type families and evasiveness**: `IsMRDCode`, `IsQMRDCode`, `IsNMRDCode`, `IsIMRDCode`,
  `IsEvasiveRankCode`, `isIMRDCode_one_iff`,
  `ceil_div_and_minRankWeight_and_isIMRDCode_one_of_ge`, `isNMRDCode_iff_eq_and_isIMRDCode_two`,
  `rankProfile_and_genRankWeight_of_isMRDCode`, `genRankWeight_le_of_mem_Icc_ceil`,
  `isIMRDCode_of_le`, `isIMRDCode_ceil_iff`, `genRankWeight_evasive_le_and_self_iff`,
  `le_and_isEvasiveRankCode_sub`.
- **Free-submodule characterization and free hulls over chain rings**: `rankProfile_eq_sSup_free`,
  `exists_free_hull_eq_genRankWeight_and_rankProfile`,
  `exists_free_hull_same_genRankWeight_and_rankProfile`, plus right-module specializations
  `isIntGaloisConnection_genRankWeight_op` and
  `exists_free_hull_same_genRankWeight_and_rankProfile_op`.

## Source correspondence

- Subsection 4.1 preamble: `rankSupportElem`, `rankSupport`, `piConstSubmodule`.
- Definition 4.1: `genRankWeight`, `rankProfile`, `minRankWeight`.
- Proposition 4.1: `genRankWeight_eq_sInf_submodule`.
- Proposition 4.2: `rankProfile_eq_sSup_le`.
- Theorem 4.1: `isIntGaloisConnection_genRankWeight`, `rankProfile_zero`,
  `rankProfile_step_le_card`, `genRankWeight_add_one_le_add_card`.
- Corollary 4.1: `minRankWeight_eq_sInf_ne_bot`, `minRankWeight_eq_sInf_elem`,
  `one_le_minRankWeight_and_le_card`, `spanFinrank_le_pi_sub_minRankWeight`,
  `spanFinrank_le_card_mul_sub_minRankWeight`.
- Corollary 4.2: `genRankWeight_le_generalized_singleton`,
  `genRankWeight_le_generalized_singleton_floor`,
  `genRankWeight_eq_generalized_singleton_of_modEq`.
- Definition 4.2: `IsMRDCode`, `IsQMRDCode`, `IsNMRDCode`, `IsIMRDCode`.
- Definition 4.3: `IsEvasiveRankCode`.
- Lemma 4.1: `isIMRDCode_one_iff`, `ceil_div_and_minRankWeight_and_isIMRDCode_one_of_ge`,
  `isNMRDCode_iff_eq_and_isIMRDCode_two`.
- Proposition 4.3: `rankProfile_and_genRankWeight_of_isMRDCode`.
- Proposition 4.4: `genRankWeight_le_of_mem_Icc_ceil`, `isIMRDCode_of_le`, `isIMRDCode_ceil_iff`.
- Proposition 4.5: `genRankWeight_evasive_le_and_self_iff`, `le_and_isEvasiveRankCode_sub`.
- Proposition 4.6 (repaired over two-sided chain rings): `rankProfile_eq_sSup_free`,
  `exists_free_hull_eq_genRankWeight_and_rankProfile`,
  `exists_free_hull_same_genRankWeight_and_rankProfile`.
- Right-module parallel remark: `isIntGaloisConnection_genRankWeight_op`,
  `exists_free_hull_same_genRankWeight_and_rankProfile_op`.

## Formalization Notes

- In Subsection 4.1 of `arXiv:2607.02377v4`, Proposition 4.6 assumes only that $R$ is a left
  chain ring, while its proof invokes the free-hull assertion of Lemma 2.4
  (`Submodule.exists_free_hull_of_isChainRing`). Over an infinite noncommutative left chain ring
  that is not a right chain ring (hence not quasi-Frobenius), intersection-rank-preserving free
  hulls need not exist and Proposition 4.6 fails; the explicit counterexample is formalized in
  `RankWeightChainRing.lean`. Here Proposition 4.6 is proved under the sharp two-sided chain-ring
  hypothesis `[Ring.IsChainRing R]`.
-/

public section

namespace Papers.arxiv_2607_02377

universe u v w

/-! ### Rank supports, constant product submodules, and generalized rank weights -/

section Defs

variable {R : Type u} {M : Type v} {Ω : Type w} [Semiring R] [AddCommMonoid M] [Module R M]

variable (R) in
/-- The rank support $\sigma(\alpha) = \sum_{i \in \Omega} R \cdot \alpha_i$ of a word
$\alpha \in M^{\Omega}$, defined canonically as the $R$-submodule spanned by `Set.range α`. -/
def rankSupportElem (α : Ω → M) : Submodule R M :=
  Submodule.span R (Set.range α)

theorem rankSupportElem_def (α : Ω → M) :
    rankSupportElem R α = Submodule.span R (Set.range α) := by rfl

/-- The rank support $\sigma(\alpha)$ agrees with $\bigsqcup_{i \in \Omega} R \cdot \alpha_i$. -/
theorem rankSupportElem_eq_iSup (α : Ω → M) :
    rankSupportElem R α = ⨆ i : Ω, Submodule.span R {α i} := by
  rw [rankSupportElem_def, Set.range_eq_iUnion, Submodule.span_iUnion]

theorem mem_rankSupportElem_iff {α : Ω → M} {x : M} :
    x ∈ rankSupportElem R α ↔ x ∈ Submodule.span R (Set.range α) := Iff.rfl

/-- Every coordinate $\alpha_i$ belongs to $\sigma(\alpha)$. -/
theorem apply_mem_rankSupportElem (α : Ω → M) (i : Ω) : α i ∈ rankSupportElem R α :=
  Submodule.subset_span ⟨i, rfl⟩

@[simp, grind =] theorem rankSupportElem_le_iff {α : Ω → M} {U : Submodule R M} :
    rankSupportElem R α ≤ U ↔ ∀ i : Ω, α i ∈ U :=
  Submodule.span_le.trans Set.range_subset_iff

@[simp] theorem rankSupportElem_zero : rankSupportElem R (0 : Ω → M) = ⊥ := by
  rw [eq_bot_iff, rankSupportElem_le_iff]
  intro _
  exact zero_mem _

/-- Scalar multiplication shrinks or preserves the elementwise rank support. -/
theorem rankSupportElem_smul_le (r : R) (α : Ω → M) :
    rankSupportElem R (r • α) ≤ rankSupportElem R α := by
  rw [rankSupportElem_le_iff]
  intro i
  exact Submodule.smul_mem _ r (apply_mem_rankSupportElem α i)

/-- Over a finite index set $\Omega$, the generator rank of $\sigma(\alpha)$ is at most
$|\Omega|$. -/
theorem spanFinrank_rankSupportElem_le_card [Fintype Ω] (α : Ω → M) :
    (rankSupportElem R α).spanFinrank ≤ Fintype.card Ω := by
  classical
  have hspan : Submodule.span R ((Finset.univ.image α : Finset M) : Set M) =
      rankSupportElem R α := by
    simp [rankSupportElem_def]
  exact (Submodule.spanFinrank_le_card_of_span_eq hspan).trans
    (Finset.card_image_le.trans (by simp))

variable (Ω) in
/-- The constant product submodule $U^{\Omega} \le_R M^{\Omega}$ consisting of words whose
coordinates all lie in $U \le_R M$. -/
def piConstSubmodule (U : Submodule R M) : Submodule R (Ω → M) :=
  Submodule.pi Set.univ (fun _ : Ω ↦ U)

theorem piConstSubmodule_def (Ω : Type w) (U : Submodule R M) :
    piConstSubmodule Ω U = Submodule.pi Set.univ (fun _ : Ω ↦ U) := by rfl

@[simp, grind =] theorem mem_piConstSubmodule {U : Submodule R M} {α : Ω → M} :
    α ∈ piConstSubmodule Ω U ↔ ∀ i : Ω, α i ∈ U := by
  simp [piConstSubmodule_def]

/-- Monotonicity of $U \mapsto U^{\Omega}$. -/
theorem piConstSubmodule_mono {U V : Submodule R M} (h : U ≤ V) :
    piConstSubmodule Ω U ≤ piConstSubmodule Ω V := by
  intro α hα
  rw [mem_piConstSubmodule] at hα ⊢
  exact fun i ↦ h (hα i)

@[simp] theorem piConstSubmodule_bot : piConstSubmodule Ω (⊥ : Submodule R M) = ⊥ := by
  ext α
  simp [funext_iff]

@[simp] theorem piConstSubmodule_top : piConstSubmodule Ω (⊤ : Submodule R M) = ⊤ := by
  ext α
  simp

variable (R) in
/-- The rank support $\mathrm{Supp}(D) = \sum_{\alpha \in D} \sigma(\alpha)$ of a subset
$D \subseteq M^{\Omega}$. -/
def rankSupport (D : Set (Ω → M)) : Submodule R M :=
  ⨆ α ∈ D, rankSupportElem R α

theorem rankSupport_def (D : Set (Ω → M)) :
    rankSupport R D = ⨆ α ∈ D, rankSupportElem R α := by rfl

@[simp] theorem rankSupport_empty : rankSupport R (∅ : Set (Ω → M)) = ⊥ := by
  simp [rankSupport_def]

@[simp] theorem rankSupport_singleton (α : Ω → M) :
    rankSupport R ({α} : Set (Ω → M)) = rankSupportElem R α := by
  simp [rankSupport_def]

theorem rankSupport_bot :
    rankSupport R ((⊥ : Submodule R (Ω → M)) : Set (Ω → M)) = ⊥ := by
  simp

/-- Rank support is monotone under subset inclusion. -/
theorem rankSupport_mono {D₁ D₂ : Set (Ω → M)} (h : D₁ ⊆ D₂) :
    rankSupport R D₁ ≤ rankSupport R D₂ :=
  iSup₂_mono' fun α hα ↦ ⟨α, h hα, le_rfl⟩

/-- For $\alpha \in D$, $\sigma(\alpha) \le \mathrm{Supp}(D)$. -/
theorem rankSupportElem_le_rankSupport {D : Set (Ω → M)} {α : Ω → M} (hα : α ∈ D) :
    rankSupportElem R α ≤ rankSupport R D :=
  le_iSup₂ (f := fun β (_ : β ∈ D) ↦ rankSupportElem R β) α hα

/-- Galois adjunction $\mathrm{Supp}(D) \le U \leftrightarrow D \le U^{\Omega}$ for submodules
$D \le_R M^{\Omega}$ and $U \le_R M$. -/
@[simp, grind =] theorem rankSupport_le_iff {D : Submodule R (Ω → M)} {U : Submodule R M} :
    rankSupport R (D : Set (Ω → M)) ≤ U ↔ D ≤ piConstSubmodule Ω U := by
  rw [rankSupport_def, iSup₂_le_iff]
  refine ⟨fun h α hα ↦ mem_piConstSubmodule.mpr (rankSupportElem_le_iff.mp (h α hα)),
    fun h α hα ↦ rankSupportElem_le_iff.mpr (mem_piConstSubmodule.mp (h hα))⟩

/-- Version of `rankSupport_le_iff` stated directly against `Submodule.pi Set.univ`. -/
theorem rankSupport_le_pi_iff {D : Submodule R (Ω → M)} {U : Submodule R M} :
    rankSupport R (D : Set (Ω → M)) ≤ U ↔ D ≤ Submodule.pi Set.univ (fun _ : Ω ↦ U) :=
  rankSupport_le_iff

/-- Every submodule $D \le_R M^{\Omega}$ is contained in $\mathrm{Supp}(D)^{\Omega}$. -/
theorem le_piConstSubmodule_rankSupport (D : Submodule R (Ω → M)) :
    D ≤ piConstSubmodule Ω (rankSupport R (D : Set (Ω → M))) :=
  rankSupport_le_iff.mp le_rfl

/-- The rank support of a cyclic submodule $R \cdot \alpha$ equals $\sigma(\alpha)$. -/
@[simp] theorem rankSupport_span_singleton (α : Ω → M) :
    rankSupport R (Submodule.span R {α} : Set (Ω → M)) = rankSupportElem R α := by
  refine le_antisymm ?_ (rankSupportElem_le_rankSupport (Submodule.mem_span_singleton_self α))
  rw [rankSupport_def]
  refine iSup₂_le fun β hβ ↦ ?_
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hβ
  exact rankSupportElem_smul_le r α

/-- The $r$-th generalized rank weight $\varphi(r)$ of a code $C \le_R M^{\Omega}$, defined as
$\min \{\mathrm{rank}_R(\mathrm{Supp}(D)) \mid D \le_R C,\; \mathrm{rank}_R(D) = r\}$. -/
noncomputable def genRankWeight (C : Submodule R (Ω → M)) (r : ℤ) : ℤ :=
  sInf {((rankSupport R (D : Set (Ω → M))).spanFinrank : ℤ) |
    (D : Submodule R (Ω → M)) (_ : D ≤ C) (_ : (D.spanFinrank : ℤ) = r)}

theorem genRankWeight_def (C : Submodule R (Ω → M)) (r : ℤ) :
    genRankWeight C r =
      sInf {((rankSupport R (D : Set (Ω → M))).spanFinrank : ℤ) |
        (D : Submodule R (Ω → M)) (_ : D ≤ C) (_ : (D.spanFinrank : ℤ) = r)} := by rfl

/-- The $l$-th rank profile $\psi(l)$ of a code $C \le_R M^{\Omega}$, defined as
$\max \{\mathrm{rank}_R(C \cap U^{\Omega}) \mid U \le_R M,\; \mathrm{rank}_R(U) = l\}$. -/
noncomputable def rankProfile (C : Submodule R (Ω → M)) (l : ℤ) : ℤ :=
  sSup {((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ) |
    (U : Submodule R M) (_ : (U.spanFinrank : ℤ) = l)}

theorem rankProfile_def (C : Submodule R (Ω → M)) (l : ℤ) :
    rankProfile C l =
      sSup {((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ) |
        (U : Submodule R M) (_ : (U.spanFinrank : ℤ) = l)} := by rfl

/-- The minimal rank weight $d = \varphi(1)$ of a code $C \le_R M^{\Omega}$. -/
noncomputable def minRankWeight (C : Submodule R (Ω → M)) : ℤ :=
  genRankWeight C 1

theorem minRankWeight_def (C : Submodule R (Ω → M)) :
    minRankWeight C = genRankWeight C 1 := by rfl

end Defs

/-! ### Submodule characterizations, Galois connection, and Singleton bounds over PIRs -/

section PrincipalIdealRingFinite

variable {R : Type u} {M : Type v} {Ω : Type w}
  [Ring R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- At level $0$, the rank profile $\psi(0)$ vanishes. -/
@[simp] theorem rankProfile_zero (C : Submodule R (Ω → M)) : rankProfile C 0 = 0 := by
  rw [rankProfile_def]
  have hset : {((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ) |
      (U : Submodule R M) (_ : (U.spanFinrank : ℤ) = 0)} = {0} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨⊥, by simp, by simp⟩, ?_⟩
    rintro _ ⟨U, hU0, rfl⟩
    have hUbot : U = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian U)).mp
        (Int.ofNat.inj hU0)
    simp [hUbot]
  rw [hset, csSup_singleton]

variable [Finite Ω]

private lemma spanFinrank_pos_and_nonempty_of_ne_bot {C : Submodule R (Ω → M)} (hC : C ≠ ⊥) :
    1 ≤ C.spanFinrank ∧ 1 ≤ (⊤ : Submodule R M).spanFinrank ∧ Nonempty Ω := by
  obtain ⟨α, _, hα0⟩ := (Submodule.ne_bot_iff C).mp hC
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα0
  have hC0 : C.spanFinrank ≠ 0 := fun h0 ↦
    hC ((Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian C)).mp h0)
  have hM_ne : (⊤ : Submodule R M) ≠ ⊥ := fun hbot ↦
    hi₀ ((Submodule.eq_bot_iff _).mp hbot (α i₀) Submodule.mem_top)
  have hM0 : (⊤ : Submodule R M).spanFinrank ≠ 0 := fun h0 ↦
    hM_ne ((Submodule.spanFinrank_eq_zero_iff_eq_bot Module.Finite.fg_top).mp h0)
  exact ⟨by omega, by omega, ⟨i₀⟩⟩

/-- For $r \in [0, \mathrm{rank}_R(C)]$, the minimum in `genRankWeight C r` is attained. -/
theorem isLeast_genRankWeight (C : Submodule R (Ω → M)) {r : ℤ}
    (hr : r ∈ Set.Icc 0 (C.spanFinrank : ℤ)) :
    IsLeast {((rankSupport R (D : Set (Ω → M))).spanFinrank : ℤ) |
      (D : Submodule R (Ω → M)) (_ : D ≤ C) (_ : (D.spanFinrank : ℤ) = r)}
      (genRankWeight C r) := by
  rcases hr with ⟨hr0, hrk⟩
  obtain ⟨D₀, hD₀C, _, hD₀rank⟩ :=
    Submodule.exists_submodule_spanFinrank_eq (IsNoetherian.noetherian C)
      (r := r.toNat) (by omega)
  have hne : {((rankSupport R (D : Set (Ω → M))).spanFinrank : ℤ) |
      (D : Submodule R (Ω → M)) (_ : D ≤ C) (_ : (D.spanFinrank : ℤ) = r)}.Nonempty :=
    ⟨_, D₀, hD₀C, by omega, rfl⟩
  have hbdd : BddBelow {((rankSupport R (D : Set (Ω → M))).spanFinrank : ℤ) |
      (D : Submodule R (Ω → M)) (_ : D ≤ C) (_ : (D.spanFinrank : ℤ) = r)} :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Nat.cast_nonneg _⟩
  exact ⟨Int.csInf_mem hne hbdd, fun _ hx ↦ csInf_le hbdd hx⟩

/-- For $l \in [0, \mathrm{rank}_R(M)]$, the maximum in `rankProfile C l` is attained. -/
theorem isGreatest_rankProfile (C : Submodule R (Ω → M)) {l : ℤ}
    (hl : l ∈ Set.Icc 0 ((⊤ : Submodule R M).spanFinrank : ℤ)) :
    IsGreatest {((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ) |
      (U : Submodule R M) (_ : (U.spanFinrank : ℤ) = l)}
      (rankProfile C l) := by
  rcases hl with ⟨hl0, hlm⟩
  obtain ⟨U₀, _, hU₀rank⟩ :=
    Submodule.exists_submodule_spanFinrank_eq_of_le_top (R := R) (M := M)
      (r := l.toNat) (by omega)
  have hne : {((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ) |
      (U : Submodule R M) (_ : (U.spanFinrank : ℤ) = l)}.Nonempty :=
    ⟨_, U₀, by omega, rfl⟩
  have hbdd : BddAbove {((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ) |
      (U : Submodule R M) (_ : (U.spanFinrank : ℤ) = l)} :=
    ⟨(C.spanFinrank : ℤ), by
      rintro _ ⟨U, _, rfl⟩
      exact Int.ofNat_le.mpr (Submodule.spanFinrank_mono inf_le_left)⟩
  exact ⟨Int.csSup_mem hne hbdd, fun _ hx ↦ le_csSup hbdd hx⟩

/-- Submodule characterization of generalized rank weights: for $r \in [0, \mathrm{rank}_R(C)]$,
$\varphi(r) = \min \{\mathrm{rank}_R(U) \mid U \le_R M,\;
  \mathrm{rank}_R(C \cap U^{\Omega}) \ge r\}$. -/
theorem genRankWeight_eq_sInf_submodule (C : Submodule R (Ω → M)) {r : ℤ}
    (hr : r ∈ Set.Icc 0 (C.spanFinrank : ℤ)) :
    genRankWeight C r =
      sInf {(U.spanFinrank : ℤ) | (U : Submodule R M)
        (_ : r ≤ ((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ))} := by
  have hleast := isLeast_genRankWeight C hr
  let T : Set ℤ := {(U.spanFinrank : ℤ) | (U : Submodule R M)
    (_ : r ≤ ((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ))}
  have hT_bdd : BddBelow T := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Nat.cast_nonneg _⟩
  obtain ⟨D₀, hD₀C, hD₀r, hD₀eq⟩ := hleast.1
  have hU₀_mem : ((rankSupport R (D₀ : Set (Ω → M))).spanFinrank : ℤ) ∈ T := by
    refine ⟨rankSupport R (D₀ : Set (Ω → M)), ?_, rfl⟩
    have hle : D₀ ≤ C ⊓ piConstSubmodule Ω (rankSupport R (D₀ : Set (Ω → M))) :=
      le_inf hD₀C (le_piConstSubmodule_rankSupport D₀)
    have hmono := Int.ofNat_le.mpr (Submodule.spanFinrank_mono hle)
    omega
  refine le_antisymm ?_ (hD₀eq ▸ csInf_le hT_bdd hU₀_mem)
  refine le_csInf ⟨_, hU₀_mem⟩ ?_
  rintro _ ⟨U, hrU, rfl⟩
  obtain ⟨D, hDU, _, hDrank⟩ :=
    Submodule.exists_submodule_spanFinrank_eq (IsNoetherian.noetherian (C ⊓ piConstSubmodule Ω U))
      (r := r.toNat) (by omega)
  have hsupp : rankSupport R (D : Set (Ω → M)) ≤ U :=
    rankSupport_le_iff.mpr (hDU.trans inf_le_right)
  have hle1 : genRankWeight C r ≤ ((rankSupport R (D : Set (Ω → M))).spanFinrank : ℤ) :=
    hleast.2 ⟨D, hDU.trans inf_le_left, by omega, rfl⟩
  exact hle1.trans (Int.ofNat_le.mpr (Submodule.spanFinrank_mono hsupp))

/-- Submodule inequality characterization of rank profiles: for $l \in [0, \mathrm{rank}_R(M)]$,
$\psi(l) = \max \{\mathrm{rank}_R(C \cap U^{\Omega}) \mid U \le_R M,\;
  \mathrm{rank}_R(U) \le l\}$. -/
theorem rankProfile_eq_sSup_le (C : Submodule R (Ω → M)) {l : ℤ}
    (hl : l ∈ Set.Icc 0 ((⊤ : Submodule R M).spanFinrank : ℤ)) :
    rankProfile C l =
      sSup {((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ) | (U : Submodule R M)
        (_ : (U.spanFinrank : ℤ) ≤ l)} := by
  have hgreat := isGreatest_rankProfile C hl
  rcases hl with ⟨hl0, hlm⟩
  let T : Set ℤ := {((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ) | (U : Submodule R M)
    (_ : (U.spanFinrank : ℤ) ≤ l)}
  have hT_bdd : BddAbove T :=
    ⟨(C.spanFinrank : ℤ), by
      rintro _ ⟨U, _, rfl⟩
      exact Int.ofNat_le.mpr (Submodule.spanFinrank_mono inf_le_left)⟩
  obtain ⟨U₀, hU₀l, hU₀eq⟩ := hgreat.1
  have hU₀_mem : ((C ⊓ piConstSubmodule Ω U₀).spanFinrank : ℤ) ∈ T := ⟨U₀, hU₀l.le, rfl⟩
  refine le_antisymm (hU₀eq ▸ le_csSup hT_bdd hU₀_mem) (csSup_le ⟨_, hU₀_mem⟩ ?_)
  rintro _ ⟨U, hUl, rfl⟩
  obtain ⟨V, hUV, hVrank⟩ :=
    Submodule.exists_superset_spanFinrank_eq U (l := l.toNat) (by omega) (by omega)
  have hmono : C ⊓ piConstSubmodule Ω U ≤ C ⊓ piConstSubmodule Ω V :=
    inf_le_inf_left C (piConstSubmodule_mono hUV)
  exact (Int.ofNat_le.mpr (Submodule.spanFinrank_mono hmono)).trans
    (hgreat.2 ⟨V, by omega, rfl⟩)

/-- The generalized rank weight $\varphi$ and rank profile $\psi$ of $C \le_R M^{\Omega}$ form an
integer Galois connection between $[0, \mathrm{rank}_R(C)]$ and $[0, \mathrm{rank}_R(M)]$. -/
theorem isIntGaloisConnection_genRankWeight (C : Submodule R (Ω → M)) :
    IsIntGaloisConnection
      (Set.Icc 0 (C.spanFinrank : ℤ))
      (Set.Icc 0 ((⊤ : Submodule R M).spanFinrank : ℤ))
      (genRankWeight C) (rankProfile C) := by
  let P : Finset ℤ := Finset.Icc 0 (C.spanFinrank : ℤ)
  let Q : Finset ℤ := Finset.Icc 0 ((⊤ : Submodule R M).spanFinrank : ℤ)
  let f : Submodule R M → ℤ := fun U ↦ ((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ)
  let g : Submodule R M → ℤ := fun U ↦ (U.spanFinrank : ℤ)
  have hP : P.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩⟩
  have hQ : Q.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩⟩
  have hf : ∀ U, f U ∈ P := fun U ↦ Finset.mem_Icc.mpr
    ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr (Submodule.spanFinrank_mono inf_le_left)⟩
  have hg : ∀ U, g U ∈ Q := fun U ↦ Finset.mem_Icc.mpr
    ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr (Submodule.spanFinrank_le_top U)⟩
  have hmax : P.max' hP ∈ Set.range f := by
    refine ⟨⊤, ?_⟩
    have htop : f ⊤ = (C.spanFinrank : ℤ) := by simp [f]
    have hle : P.max' hP ≤ (C.spanFinrank : ℤ) :=
      (Finset.mem_Icc.mp (Finset.max'_mem P hP)).2
    have hge : (C.spanFinrank : ℤ) ≤ P.max' hP :=
      Finset.le_max' P _ (Finset.mem_Icc.mpr ⟨Nat.cast_nonneg _, le_rfl⟩)
    omega
  have hmin : Q.min' hQ ∈ Set.range g := by
    refine ⟨⊥, ?_⟩
    have hbot : g ⊥ = 0 := by simp [g]
    have hge : 0 ≤ Q.min' hQ := (Finset.mem_Icc.mp (Finset.min'_mem Q hQ)).1
    have hle : Q.min' hQ ≤ 0 :=
      Finset.min'_le Q 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩)
    omega
  have hgal := isIntGaloisConnection_galoisOfMaps P Q f g hP hQ hf hg hmax hmin
  simp only [P, Q, Finset.coe_Icc] at hgal
  have hφ : ∀ r ∈ Set.Icc 0 (C.spanFinrank : ℤ),
      genRankWeight C r = galoisLeftOfMaps f g r := fun r hr ↦ by
    rw [galoisLeftOfMaps_apply]
    exact genRankWeight_eq_sInf_submodule C hr
  have hψ : ∀ l ∈ Set.Icc 0 ((⊤ : Submodule R M).spanFinrank : ℤ),
      rankProfile C l = galoisRightOfMaps f g l := fun l hl ↦ by
    rw [galoisRightOfMaps_apply]
    exact rankProfile_eq_sSup_le C hl
  refine isIntGaloisConnection_iff.mpr
    ⟨fun r hr ↦ hφ r hr ▸ hgal.mapsTo_left hr,
      fun l hl ↦ hψ l hl ▸ hgal.mapsTo_right hl,
      fun r hr l hl ↦ ?_⟩
  rw [hφ r hr, hψ l hl]
  exact hgal.le_iff_le hr hl

/-- Nonzero-intersection characterization of the minimal rank weight: for $C \ne \{0\}$,
$d = \min \{\mathrm{rank}_R(U) \mid U \le_R M,\; C \cap U^{\Omega} \ne \{0\}\}$. -/
theorem minRankWeight_eq_sInf_ne_bot {C : Submodule R (Ω → M)} (hC : C ≠ ⊥) :
    minRankWeight C =
      sInf {(U.spanFinrank : ℤ) | (U : Submodule R M)
        (_ : C ⊓ piConstSubmodule Ω U ≠ ⊥)} := by
  obtain ⟨hk1, _, _⟩ := spanFinrank_pos_and_nonempty_of_ne_bot hC
  have h1mem : (1 : ℤ) ∈ Set.Icc 0 (C.spanFinrank : ℤ) := ⟨by omega, Int.ofNat_le.mpr hk1⟩
  rw [minRankWeight_def, genRankWeight_eq_sInf_submodule C h1mem]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨U, h1, hU⟩ ↦ ⟨U, fun hbot ↦ ?_, hU⟩, fun ⟨U, hne, hU⟩ ↦ ⟨U, ?_, hU⟩⟩
  · rw [hbot, Submodule.spanFinrank_bot] at h1
    omega
  · have h0 : (C ⊓ piConstSubmodule Ω U).spanFinrank ≠ 0 := fun hz ↦
      hne ((Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hz)
    omega

/-- Nonzero-codeword characterization of the minimal rank weight: for $C \ne \{0\}$,
$d = \min \{\mathrm{rank}_R(\sigma(\alpha)) \mid \alpha \in C,\; \alpha \ne 0\}$. -/
theorem minRankWeight_eq_sInf_elem {C : Submodule R (Ω → M)} (hC : C ≠ ⊥) :
    minRankWeight C =
      sInf {((rankSupportElem R α).spanFinrank : ℤ) |
        (α : Ω → M) (_ : α ∈ C) (_ : α ≠ 0)} := by
  obtain ⟨hk1, _, _⟩ := spanFinrank_pos_and_nonempty_of_ne_bot hC
  have hleast := isLeast_genRankWeight C (r := 1) ⟨by omega, Int.ofNat_le.mpr hk1⟩
  let B : Set ℤ := {((rankSupportElem R α).spanFinrank : ℤ) |
    (α : Ω → M) (_ : α ∈ C) (_ : α ≠ 0)}
  have hB_bdd : BddBelow B := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Nat.cast_nonneg _⟩
  obtain ⟨D₀, hD₀C, hD₀1, hD₀eq⟩ := hleast.1
  have hD₀_ne : D₀ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.spanFinrank_bot] at hD₀1
    omega
  obtain ⟨α₀, hα₀D, hα₀0⟩ := (Submodule.ne_bot_iff D₀).mp hD₀_ne
  have hα₀_le : ((rankSupportElem R α₀).spanFinrank : ℤ) ≤ minRankWeight C := by
    rw [minRankWeight_def, ← hD₀eq]
    exact Int.ofNat_le.mpr (Submodule.spanFinrank_mono (rankSupportElem_le_rankSupport hα₀D))
  have hB_ne : B.Nonempty := ⟨_, α₀, hD₀C hα₀D, hα₀0, rfl⟩
  refine le_antisymm ?_ ((csInf_le hB_bdd ⟨α₀, hD₀C hα₀D, hα₀0, rfl⟩).trans hα₀_le)
  refine le_csInf hB_ne ?_
  rintro _ ⟨α, hαC, hα0, rfl⟩
  let A : Submodule R (Ω → M) := Submodule.span R {α}
  have hAC : A ≤ C := (Submodule.span_singleton_le_iff_mem α C).mpr hαC
  have hA_ne : A ≠ ⊥ := fun hbot ↦
    hα0 ((Submodule.eq_bot_iff A).mp hbot α (Submodule.mem_span_singleton_self α))
  have hA_pos : 1 ≤ A.spanFinrank := by
    have h0 : A.spanFinrank ≠ 0 := fun hz ↦
      hA_ne ((Submodule.spanFinrank_eq_zero_iff_eq_bot (Submodule.fg_span_singleton α)).mp hz)
    omega
  obtain ⟨D, hDA, _, hD1⟩ :=
    Submodule.exists_submodule_spanFinrank_eq (Submodule.fg_span_singleton α) hA_pos
  have hsupp : rankSupport R (D : Set (Ω → M)) ≤ rankSupportElem R α :=
    (rankSupport_mono hDA).trans_eq (rankSupport_span_singleton α)
  rw [minRankWeight_def]
  exact (hleast.2 ⟨D, hDA.trans hAC, by omega, rfl⟩).trans
    (Int.ofNat_le.mpr (Submodule.spanFinrank_mono hsupp))

end PrincipalIdealRingFinite

section PrincipalIdealRingFintype

variable {R : Type u} {M : Type v} {Ω : Type w}
  [Ring R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Fintype Ω]

private lemma spanFinrank_pos_and_card_pos_of_ne_bot {C : Submodule R (Ω → M)} (hC : C ≠ ⊥) :
    1 ≤ C.spanFinrank ∧ 1 ≤ (⊤ : Submodule R M).spanFinrank ∧ 0 < Fintype.card Ω := by
  obtain ⟨hk1, hm1, hne⟩ := spanFinrank_pos_and_nonempty_of_ne_bot hC
  exact ⟨hk1, hm1, @Fintype.card_pos Ω _ hne⟩

/-- Step bound $\psi(l) - \psi(l - 1) \le |\Omega|$ for the rank profile on
$[1, \mathrm{rank}_R(M)]$. -/
theorem rankProfile_step_le_card (C : Submodule R (Ω → M)) :
    ∀ l ∈ Set.Icc 1 ((⊤ : Submodule R M).spanFinrank : ℤ),
      rankProfile C l - rankProfile C (l - 1) ≤ (Fintype.card Ω : ℤ) := by
  intro l ⟨hl1, hlm⟩
  obtain ⟨V, hVl, hVprof⟩ := (isGreatest_rankProfile C ⟨by omega, hlm⟩).1
  have : Module.Finite R V := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian V)
  have hVpos : 1 ≤ (⊤ : Submodule R V).spanFinrank := by
    rw [Submodule.spanFinrank_top]
    omega
  obtain ⟨U₀, _, hU₀rank, hQ1⟩ :=
    Submodule.exists_submodule_spanFinrank_pred_and_quotient_one (M := V) hVpos
  rw [Submodule.spanFinrank_top] at hU₀rank
  let U : Submodule R M := U₀.map V.subtype
  have hUV : U ≤ V := Submodule.map_subtype_le V U₀
  have hUrank : U.spanFinrank = V.spanFinrank - 1 :=
    (Submodule.spanFinrank_map_eq_of_injective V.subtype V.injective_subtype).trans hU₀rank
  have hUl1 : (U.spanFinrank : ℤ) = l - 1 := by omega
  have hUprof : ((C ⊓ piConstSubmodule Ω U).spanFinrank : ℤ) ≤ rankProfile C (l - 1) :=
    (isGreatest_rankProfile C ⟨by omega, by omega⟩).2 ⟨U, hUl1, rfl⟩
  let PV : Submodule R (Ω → M) := piConstSubmodule Ω V
  let PU : Submodule R (Ω → M) := piConstSubmodule Ω U
  let B : Submodule R (Ω → M) := C ⊓ PV
  let A : Submodule R (Ω → M) := C ⊓ PU
  have hAB : A ≤ B := inf_le_inf_left C (piConstSubmodule_mono hUV)
  have hBA_mono : A.spanFinrank ≤ B.spanFinrank := Submodule.spanFinrank_mono hAB
  have hstep1 : B.spanFinrank - A.spanFinrank ≤
      (⊤ : Submodule R (B ⧸ A.comap B.subtype)).spanFinrank :=
    Submodule.spanFinrank_quotient_le_of_le hAB
  let πV : PV →ₗ[R] (Ω → (V ⧸ U₀)) :=
    { toFun := fun x i ↦ U₀.mkQ ⟨x.1 i, mem_piConstSubmodule.mp x.2 i⟩
      map_add' := fun x y ↦ by
        ext i
        exact map_add U₀.mkQ ⟨x.1 i, mem_piConstSubmodule.mp x.2 i⟩
          ⟨y.1 i, mem_piConstSubmodule.mp y.2 i⟩
      map_smul' := fun r x ↦ by
        ext i
        exact map_smul U₀.mkQ r ⟨x.1 i, mem_piConstSubmodule.mp x.2 i⟩ }
  have hπV_surj : Function.Surjective πV := fun g ↦ by
    let y : Ω → V := fun i ↦ Function.surjInv U₀.mkQ_surjective (g i)
    refine ⟨⟨fun i ↦ (y i : M), mem_piConstSubmodule.mpr fun i ↦ (y i).2⟩, ?_⟩
    ext i
    exact Function.surjInv_eq U₀.mkQ_surjective (g i)
  have hπV_ker : LinearMap.ker πV = PU.comap PV.subtype := by
    ext x
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, πV, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.mem_comap, Submodule.coe_subtype, PU, mem_piConstSubmodule, U, Submodule.mem_map]
    refine ⟨fun h i ↦ ⟨⟨x.1 i, mem_piConstSubmodule.mp x.2 i⟩, ?_, rfl⟩, fun h i ↦ ?_⟩
    · rw [← Submodule.ker_mkQ U₀, LinearMap.mem_ker]
      exact h i
    · obtain ⟨z, hz, hzx⟩ := h i
      have hzeq : z = ⟨x.1 i, mem_piConstSubmodule.mp x.2 i⟩ := Subtype.ext hzx
      rw [← hzeq, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hz
  let e_pi : (PV ⧸ PU.comap PV.subtype) ≃ₗ[R] (Ω → (V ⧸ U₀)) :=
    (Submodule.quotEquivOfEq _ _ hπV_ker.symm).trans (πV.quotKerEquivOfSurjective hπV_surj)
  let j : B →ₗ[R] PV := Submodule.inclusion inf_le_right
  have hj_comap : (PU.comap PV.subtype).comap j = A.comap B.subtype := by
    ext x
    simp only [Submodule.mem_comap, j, Submodule.coe_inclusion, Submodule.coe_subtype, A]
    exact ⟨fun hxU ↦ ⟨x.2.1, hxU⟩, fun hxA ↦ hxA.2⟩
  let ιQ : (B ⧸ A.comap B.subtype) →ₗ[R] (PV ⧸ PU.comap PV.subtype) :=
    Submodule.mapQ (A.comap B.subtype) (PU.comap PV.subtype) j hj_comap.ge
  have hιQ_inj : Function.Injective ιQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, hj_comap, Submodule.mkQ_map_self]
  have hstep2 : (⊤ : Submodule R (B ⧸ A.comap B.subtype)).spanFinrank ≤
      (⊤ : Submodule R (PV ⧸ PU.comap PV.subtype)).spanFinrank := by
    rw [← Submodule.spanFinrank_map_eq_of_injective ιQ hιQ_inj]
    exact Submodule.spanFinrank_le_top _
  have hstep3 : (⊤ : Submodule R (PV ⧸ PU.comap PV.subtype)).spanFinrank =
      (⊤ : Submodule R (Ω → (V ⧸ U₀))).spanFinrank :=
    Submodule.spanFinrank_top_eq_of_linearEquiv e_pi
  have hstep4 : (⊤ : Submodule R (Ω → (V ⧸ U₀))).spanFinrank ≤ Fintype.card Ω := by
    calc (⊤ : Submodule R (Ω → (V ⧸ U₀))).spanFinrank
        ≤ Fintype.card Ω * (⊤ : Submodule R (V ⧸ U₀)).spanFinrank :=
          Submodule.spanFinrank_pi_top_le
      _ = Fintype.card Ω := by rw [hQ1, Nat.mul_one]
  have htot : B.spanFinrank - A.spanFinrank ≤ Fintype.card Ω :=
    hstep1.trans (hstep2.trans (hstep3.trans_le hstep4))
  change ((B.spanFinrank : ℤ)) = rankProfile C l at hVprof
  change ((A.spanFinrank : ℤ)) ≤ rankProfile C (l - 1) at hUprof
  omega

/-- Lower step bound $\varphi(r) + 1 \le \varphi(r + |\Omega|)$ on
$[0, \mathrm{rank}_R(C) - |\Omega|]$ when $\Omega$ is nonempty. -/
theorem genRankWeight_add_one_le_add_card [Nonempty Ω] (C : Submodule R (Ω → M)) :
    ∀ r ∈ Set.Icc 0 ((C.spanFinrank : ℤ) - (Fintype.card Ω : ℤ)),
      genRankWeight C r + 1 ≤ genRankWeight C (r + (Fintype.card Ω : ℤ)) :=
  add_one_le_apply_add_step (Nat.cast_nonneg _) (Nat.cast_pos.mpr Fintype.card_pos)
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C) (rankProfile_step_le_card C)

/-- For a nonzero code $C \ne \{0\}$, its minimal rank weight satisfies $1 \le d \le |\Omega|$. -/
theorem one_le_minRankWeight_and_le_card {C : Submodule R (Ω → M)} (hC : C ≠ ⊥) :
    1 ≤ minRankWeight C ∧ minRankWeight C ≤ (Fintype.card Ω : ℤ) := by
  obtain ⟨hk1, _, _⟩ := spanFinrank_pos_and_card_pos_of_ne_bot hC
  have h1 : 1 ≤ minRankWeight C :=
    one_le_apply_one_left (Int.ofNat_le.mpr hk1) (Nat.cast_nonneg _)
      (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
  obtain ⟨α, hαC, hα0⟩ := (Submodule.ne_bot_iff C).mp hC
  have hB_bdd : BddBelow {((rankSupportElem R β).spanFinrank : ℤ) |
      (β : Ω → M) (_ : β ∈ C) (_ : β ≠ 0)} :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Nat.cast_nonneg _⟩
  have hle : minRankWeight C ≤ ((rankSupportElem R α).spanFinrank : ℤ) := by
    rw [minRankWeight_eq_sInf_elem hC]
    exact csInf_le hB_bdd ⟨α, hαC, hα0, rfl⟩
  exact ⟨h1, hle.trans (Int.ofNat_le.mpr (spanFinrank_rankSupportElem_le_card α))⟩

/-- Coordinate-puncturing Singleton bound for $C \ne \{0\}$:
$\mathrm{rank}_R(C) \le \mathrm{rank}_R(M^{|\Omega| - d + 1}) \le m(|\Omega| - d + 1)$. -/
theorem spanFinrank_le_pi_sub_minRankWeight {C : Submodule R (Ω → M)} (hC : C ≠ ⊥) :
    (C.spanFinrank : ℤ) ≤
      ((⊤ : Submodule R (Fin (Fintype.card Ω + 1 - (minRankWeight C).toNat) → M)).spanFinrank :
        ℤ) ∧
    ((⊤ : Submodule R (Fin (Fintype.card Ω + 1 - (minRankWeight C).toNat) → M)).spanFinrank :
      ℤ) ≤
      ((⊤ : Submodule R M).spanFinrank : ℤ) *
        ((Fintype.card Ω : ℤ) - minRankWeight C + 1) := by
  classical
  obtain ⟨hd1, hd_card⟩ := one_le_minRankWeight_and_le_card hC
  set dNat := (minRankWeight C).toNat
  have hd_eq : (dNat : ℤ) = minRankWeight C := Int.toNat_of_nonneg (by omega)
  set q := Fintype.card Ω + 1 - dNat
  have hq_eq : (q : ℤ) = (Fintype.card Ω : ℤ) - minRankWeight C + 1 := by omega
  have h2 : ((⊤ : Submodule R (Fin q → M)).spanFinrank : ℤ) ≤
      ((⊤ : Submodule R M).spanFinrank : ℤ) * ((Fintype.card Ω : ℤ) - minRankWeight C + 1) := by
    have hnat : (⊤ : Submodule R (Fin q → M)).spanFinrank ≤
        q * (⊤ : Submodule R M).spanFinrank := by
      simpa using Submodule.spanFinrank_pi_top_le (R := R) (M := M) (Ω := Fin q)
    calc ((⊤ : Submodule R (Fin q → M)).spanFinrank : ℤ)
        ≤ ((q * (⊤ : Submodule R M).spanFinrank : ℕ) : ℤ) := Int.ofNat_le.mpr hnat
      _ = ((⊤ : Submodule R M).spanFinrank : ℤ) *
          ((Fintype.card Ω : ℤ) - minRankWeight C + 1) := by
        rw [Nat.cast_mul, hq_eq, mul_comm]
  let eΩ : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let J : Fin q → Ω := fun j ↦ eΩ ⟨j.1, by omega⟩
  let π : (Ω → M) →ₗ[R] (Fin q → M) :=
    { toFun := fun α j ↦ α (J j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_inj : Function.Injective (π ∘ₗ C.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    ext1
    change (x : Ω → M) = 0
    by_contra hx0
    let S_I : Finset Ω := Finset.univ.image fun t : Fin (dNat - 1) ↦ eΩ ⟨q + t.1, by omega⟩
    let T_M : Finset M := S_I.image (x : Ω → M)
    have hsupp_le : rankSupportElem R (x : Ω → M) ≤ Submodule.span R (T_M : Set M) := by
      rw [rankSupportElem_le_iff]
      intro i
      let idx := eΩ.symm i
      have hidx_lt : idx.1 < Fintype.card Ω := idx.2
      have hi_eq : eΩ idx = i := eΩ.apply_symm_apply i
      by_cases hlt : idx.1 < q
      · have hij : J ⟨idx.1, hlt⟩ = i := hi_eq
        have hzero : π (x : Ω → M) ⟨idx.1, hlt⟩ = 0 := congrFun (LinearMap.mem_ker.mp hx) _
        change (x : Ω → M) (J ⟨idx.1, hlt⟩) = 0 at hzero
        rw [hij] at hzero
        rw [hzero]
        exact zero_mem _
      · have hmem_SI : i ∈ S_I := by
          have hsub_lt : idx.1 - q < dNat - 1 := by omega
          have hsum_lt : q + (idx.1 - q) < Fintype.card Ω := by omega
          refine Finset.mem_image.mpr ⟨⟨idx.1 - q, hsub_lt⟩, Finset.mem_univ _, ?_⟩
          have hfin : (⟨q + (idx.1 - q), hsum_lt⟩ : Fin (Fintype.card Ω)) = idx :=
            Fin.ext (Nat.add_sub_of_le (not_lt.mp hlt))
          rw [hfin, hi_eq]
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hmem_SI))
    have hrank_le : (rankSupportElem R (x : Ω → M)).spanFinrank ≤ dNat - 1 := by
      calc (rankSupportElem R (x : Ω → M)).spanFinrank
          ≤ (Submodule.span R (T_M : Set M)).spanFinrank := Submodule.spanFinrank_mono hsupp_le
        _ ≤ T_M.card := Submodule.spanFinrank_le_card_of_span_eq rfl
        _ ≤ S_I.card := Finset.card_image_le
        _ ≤ dNat - 1 := Finset.card_image_le.trans (by simp)
    have hB_bdd : BddBelow {((rankSupportElem R β).spanFinrank : ℤ) |
        (β : Ω → M) (_ : β ∈ C) (_ : β ≠ 0)} :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Nat.cast_nonneg _⟩
    have hd_le : minRankWeight C ≤ ((rankSupportElem R (x : Ω → M)).spanFinrank : ℤ) := by
      rw [minRankWeight_eq_sInf_elem hC]
      exact csInf_le hB_bdd ⟨x.1, x.2, hx0, rfl⟩
    omega
  have h1 : C.spanFinrank ≤ (⊤ : Submodule R (Fin q → M)).spanFinrank := by
    rw [← Submodule.spanFinrank_top C,
      ← Submodule.spanFinrank_map_eq_of_injective (π ∘ₗ C.subtype) hπ_inj]
    exact Submodule.spanFinrank_le_top _
  exact ⟨Int.ofNat_le.mpr h1, h2⟩

/-- Module-rank Singleton bound for $C \ne \{0\}$:
$\mathrm{rank}_R(C) \le |\Omega|(\mathrm{rank}_R(M) - d + 1)$. -/
theorem spanFinrank_le_card_mul_sub_minRankWeight {C : Submodule R (Ω → M)} (hC : C ≠ ⊥) :
    (C.spanFinrank : ℤ) ≤
      (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1) := by
  obtain ⟨hk1, _, _⟩ := spanFinrank_pos_and_card_pos_of_ne_bot hC
  exact singleton_bound (Int.ofNat_le.mpr hk1) (Nat.cast_nonneg _)
    (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C) (rankProfile_step_le_card C)

/-- Generalized Singleton bound in integer-division form: for $r \in [0, \mathrm{rank}_R(C)]$,
$\varphi(r) \le \mathrm{rank}_R(M) - (\mathrm{rank}_R(C) - r) / |\Omega|$. -/
theorem genRankWeight_le_generalized_singleton [Nonempty Ω] (C : Submodule R (Ω → M)) :
    ∀ r ∈ Set.Icc 0 (C.spanFinrank : ℤ),
      genRankWeight C r ≤
        ((⊤ : Submodule R M).spanFinrank : ℤ) -
          ((C.spanFinrank : ℤ) - r) / (Fintype.card Ω : ℤ) :=
  generalized_singleton_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr Fintype.card_pos) (isIntGaloisConnection_genRankWeight C)
    (rankProfile_zero C) (rankProfile_step_le_card C)

/-- Generalized Singleton bound in rational-floor form: for $r \in [0, \mathrm{rank}_R(C)]$,
$\varphi(r) \le \mathrm{rank}_R(M) - \lfloor (\mathrm{rank}_R(C) - r) / |\Omega| \rfloor$. -/
theorem genRankWeight_le_generalized_singleton_floor [Nonempty Ω] (C : Submodule R (Ω → M)) :
    ∀ r ∈ Set.Icc 0 (C.spanFinrank : ℤ),
      genRankWeight C r ≤
        ((⊤ : Submodule R M).spanFinrank : ℤ) -
          ⌊(((C.spanFinrank : ℤ) - r : ℤ) : ℚ) / (Fintype.card Ω : ℚ)⌋ := by
  intro r hr
  have hfl := floor_div_eq_div ((C.spanFinrank : ℤ) - r)
    (Nat.cast_pos.mpr (Fintype.card_pos (α := Ω)))
  simp only [Int.cast_natCast] at hfl
  rw [hfl]
  exact genRankWeight_le_generalized_singleton C r hr

/-- Upward persistence of equality in the generalized Singleton bound along residue classes
modulo $|\Omega|$. -/
theorem genRankWeight_eq_generalized_singleton_of_modEq [Nonempty Ω]
    (C : Submodule R (Ω → M)) :
    ∀ a ∈ Set.Icc 0 (C.spanFinrank : ℤ),
      genRankWeight C a =
        ((⊤ : Submodule R M).spanFinrank : ℤ) -
          ((C.spanFinrank : ℤ) - a) / (Fintype.card Ω : ℤ) →
      ∀ c ∈ Set.Icc a (C.spanFinrank : ℤ), c ≡ a [ZMOD (Fintype.card Ω : ℤ)] →
        genRankWeight C c =
          ((⊤ : Submodule R M).spanFinrank : ℤ) -
            ((C.spanFinrank : ℤ) - c) / (Fintype.card Ω : ℤ) :=
  eq_generalized_singleton_of_modEq (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr Fintype.card_pos) (isIntGaloisConnection_genRankWeight C)
    (rankProfile_zero C) (rankProfile_step_le_card C)

end PrincipalIdealRingFintype

/-! ### MRD, QMRD, NMRD, $i$-MRD, and $(h, r)$-evasive rank-metric codes -/

section CodeFamiliesDefs

/-- A nonzero code $C \le_R M^{\Omega}$ is **MRD** (maximum rank distance) if
$\mathrm{rank}_R(C) = |\Omega|(\mathrm{rank}_R(M) - d + 1)$. -/
def IsMRDCode (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) : Prop :=
  C ≠ ⊥ ∧
    (C.spanFinrank : ℤ) =
      (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1)

theorem isMRDCode_def (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) :
    IsMRDCode Ω C =
      (C ≠ ⊥ ∧
        (C.spanFinrank : ℤ) =
          (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1)) :=
  by rfl

@[simp, grind =] theorem isMRDCode_iff {Ω : Type w} [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] {C : Submodule R (Ω → M)} :
    IsMRDCode Ω C ↔
      C ≠ ⊥ ∧
        (C.spanFinrank : ℤ) =
          (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1) :=
  Iff.rfl

/-- A nonzero code $C \le_R M^{\Omega}$ is **quasi-MRD (QMRD)** if
$|\Omega| \nmid \mathrm{rank}_R(C)$ and
$\lceil \mathrm{rank}_R(C) / |\Omega| \rceil = \mathrm{rank}_R(M) - d + 1$. -/
def IsQMRDCode (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) : Prop :=
  C ≠ ⊥ ∧ ¬ ((Fintype.card Ω : ℤ) ∣ (C.spanFinrank : ℤ)) ∧
    ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ =
      ((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1

theorem isQMRDCode_def (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) :
    IsQMRDCode Ω C =
      (C ≠ ⊥ ∧ ¬ ((Fintype.card Ω : ℤ) ∣ (C.spanFinrank : ℤ)) ∧
        ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ =
          ((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1) := by rfl

@[simp, grind =] theorem isQMRDCode_iff {Ω : Type w} [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] {C : Submodule R (Ω → M)} :
    IsQMRDCode Ω C ↔
      C ≠ ⊥ ∧ ¬ ((Fintype.card Ω : ℤ) ∣ (C.spanFinrank : ℤ)) ∧
        ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ =
          ((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1 := Iff.rfl

/-- A nonzero code $C \le_R M^{\Omega}$ is **near-MRD (NMRD)** if
$\mathrm{rank}_R(C) = |\Omega|(\mathrm{rank}_R(M) - d)$ and, whenever
$d \le \mathrm{rank}_R(M) - 2$, one has $\varphi(|\Omega| + 1) = d + 2$. -/
def IsNMRDCode (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) : Prop :=
  C ≠ ⊥ ∧
    (C.spanFinrank : ℤ) =
      (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C) ∧
    (minRankWeight C ≤ ((⊤ : Submodule R M).spanFinrank : ℤ) - 2 →
      genRankWeight C ((Fintype.card Ω : ℤ) + 1) = minRankWeight C + 2)

theorem isNMRDCode_def (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) :
    IsNMRDCode Ω C =
      (C ≠ ⊥ ∧
        (C.spanFinrank : ℤ) =
          (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C) ∧
        (minRankWeight C ≤ ((⊤ : Submodule R M).spanFinrank : ℤ) - 2 →
          genRankWeight C ((Fintype.card Ω : ℤ) + 1) = minRankWeight C + 2)) := by rfl

@[simp, grind =] theorem isNMRDCode_iff {Ω : Type w} [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] {C : Submodule R (Ω → M)} :
    IsNMRDCode Ω C ↔
      C ≠ ⊥ ∧
        (C.spanFinrank : ℤ) =
          (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C) ∧
        (minRankWeight C ≤ ((⊤ : Submodule R M).spanFinrank : ℤ) - 2 →
          genRankWeight C ((Fintype.card Ω : ℤ) + 1) = minRankWeight C + 2) := Iff.rfl

/-- For $i \in [1, \lceil \mathrm{rank}_R(C) / |\Omega| \rceil]$, a nonzero code
$C \le_R M^{\Omega}$ is **$i$-MRD** if
$\varphi((i - 1)|\Omega| + 1) = \mathrm{rank}_R(M) - \lceil \mathrm{rank}_R(C) / |\Omega| \rceil
  + i$. -/
def IsIMRDCode (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) (i : ℤ) : Prop :=
  C ≠ ⊥ ∧ i ∈ Set.Icc 1 ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ ∧
    genRankWeight C ((i - 1) * (Fintype.card Ω : ℤ) + 1) =
      ((⊤ : Submodule R M).spanFinrank : ℤ) -
        ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ + i

theorem isIMRDCode_def (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) (i : ℤ) :
    IsIMRDCode Ω C i =
      (C ≠ ⊥ ∧ i ∈ Set.Icc 1 ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ ∧
        genRankWeight C ((i - 1) * (Fintype.card Ω : ℤ) + 1) =
          ((⊤ : Submodule R M).spanFinrank : ℤ) -
            ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ + i) := by rfl

@[simp, grind =] theorem isIMRDCode_iff {Ω : Type w} [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] {C : Submodule R (Ω → M)} {i : ℤ} :
    IsIMRDCode Ω C i ↔
      C ≠ ⊥ ∧ i ∈ Set.Icc 1 ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ ∧
        genRankWeight C ((i - 1) * (Fintype.card Ω : ℤ) + 1) =
          ((⊤ : Submodule R M).spanFinrank : ℤ) -
            ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ + i := Iff.rfl

/-- A code $C \le_R M^{\Omega}$ is **$(h, r)$-evasive** if
$\mathrm{rank}_R(C) \ge |\Omega|(h + 1)$ and
$\varphi(\mathrm{rank}_R(C) - |\Omega|(h + 1) + 1) \ge \mathrm{rank}_R(M) - r$. -/
def IsEvasiveRankCode (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) (h r : ℤ) : Prop :=
  IsEvasiveGalois (C.spanFinrank : ℤ) ((⊤ : Submodule R M).spanFinrank : ℤ)
    (Fintype.card Ω : ℤ) (genRankWeight C) h r

theorem isEvasiveRankCode_def (Ω : Type w) [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (C : Submodule R (Ω → M)) (h r : ℤ) :
    IsEvasiveRankCode Ω C h r =
      IsEvasiveGalois (C.spanFinrank : ℤ) ((⊤ : Submodule R M).spanFinrank : ℤ)
        (Fintype.card Ω : ℤ) (genRankWeight C) h r := by rfl

theorem isEvasiveRankCode_iff_isEvasiveGalois {Ω : Type w} [Fintype Ω] {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] {C : Submodule R (Ω → M)} {h r : ℤ} :
    IsEvasiveRankCode Ω C h r ↔
      IsEvasiveGalois (C.spanFinrank : ℤ) ((⊤ : Submodule R M).spanFinrank : ℤ)
        (Fintype.card Ω : ℤ) (genRankWeight C) h r := Iff.rfl

@[simp, grind =] theorem isEvasiveRankCode_iff {Ω : Type w} [Fintype Ω] {R : Type u}
    {M : Type v} [Ring R] [AddCommGroup M] [Module R M] {C : Submodule R (Ω → M)} {h r : ℤ} :
    IsEvasiveRankCode Ω C h r ↔
      (Fintype.card Ω : ℤ) * (h + 1) ≤ (C.spanFinrank : ℤ) ∧
        ((⊤ : Submodule R M).spanFinrank : ℤ) - r ≤
          genRankWeight C ((C.spanFinrank : ℤ) - (Fintype.card Ω : ℤ) * (h + 1) + 1) :=
  isEvasiveRankCode_iff_isEvasiveGalois.trans isEvasiveGalois_iff

end CodeFamiliesDefs

section CodeFamiliesProperties

variable {R : Type u} {M : Type v} {Ω : Type w}
  [Ring R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Fintype Ω]

private lemma ceil_div_mul_eq {w q : ℤ} (hw : 0 < w) :
    ⌈((w * q : ℤ) : ℚ) / (w : ℚ)⌉ = q :=
  le_antisymm ((ceil_div_le_iff hw).mpr le_rfl) ((le_ceil_div_iff hw).mpr (by
    have : w * (q - 1) = w * q - w := by ring
    omega))

private lemma ceil_div_eq_sub_one_div_add_one {k w : ℤ} (hw : 0 < w) :
    ⌈(k : ℚ) / (w : ℚ)⌉ = (k - 1) / w + 1 := by
  rw [ceil_div_eq_add_sub_one_div k hw]
  have heq : k + w - 1 = (k - 1) + w * 1 := by ring
  rw [heq, Int.add_mul_ediv_left (k - 1) 1 (by omega)]

/-- Equivalence of $1$-MRD, $\lceil \mathrm{rank}_R(C) / |\Omega| \rceil = m - d + 1$, and the
disjunction of MRD and QMRD for a nonzero code $C \ne \{0\}$. -/
theorem isIMRDCode_one_iff {C : Submodule R (Ω → M)} (hC : C ≠ ⊥) :
    (IsIMRDCode Ω C 1 ↔
      ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ =
        ((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1) ∧
    (⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ =
        ((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1 ↔
      IsMRDCode Ω C ∨ IsQMRDCode Ω C) := by
  obtain ⟨hk1, _, hn⟩ := spanFinrank_pos_and_card_pos_of_ne_bot hC
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr hn
  have hceil_ge1 : 1 ≤ ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ :=
    (le_ceil_div_iff (z := (C.spanFinrank : ℤ)) hn_pos).mpr (by simpa using Int.ofNat_le.mpr hk1)
  refine ⟨?_, ?_⟩
  · rw [isIMRDCode_iff]
    have harg : (1 - 1 : ℤ) * (Fintype.card Ω : ℤ) + 1 = 1 := by ring
    rw [harg, ← minRankWeight_def]
    refine ⟨fun ⟨_, _, heq⟩ ↦ by omega, fun heq ↦ ⟨hC, ⟨le_rfl, hceil_ge1⟩, by omega⟩⟩
  · refine ⟨fun hceil ↦ ?_, ?_⟩
    · by_cases hdvd : (Fintype.card Ω : ℤ) ∣ (C.spanFinrank : ℤ)
      · obtain ⟨q, hq⟩ := hdvd
        have hceil_q : ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ = q := by
          have h1 := ceil_div_mul_eq (q := q) hn_pos
          rw [← hq] at h1
          simpa only [Int.cast_natCast] using h1
        exact Or.inl ⟨hC, by rw [hq, ← hceil_q, hceil]⟩
      · exact Or.inr ⟨hC, hdvd, hceil⟩
    · rintro (⟨_, hmrd⟩ | ⟨_, _, hqmrd⟩)
      · have h1 :=
          ceil_div_mul_eq (q := ((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1)
            hn_pos
        rw [← hmrd] at h1
        simpa only [Int.cast_natCast] using h1
      · exact hqmrd

/-- High-rank regime: if $C \ne \{0\}$ and
$\mathrm{rank}_R(C) \ge |\Omega|(\mathrm{rank}_R(M) - 1) + 1$, then
$\lceil \mathrm{rank}_R(C) / |\Omega| \rceil = \mathrm{rank}_R(M)$, $d = 1$, and $C$ is
$1$-MRD. -/
theorem ceil_div_and_minRankWeight_and_isIMRDCode_one_of_ge {C : Submodule R (Ω → M)}
    (hC : C ≠ ⊥)
    (hk : (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - 1) + 1 ≤
      (C.spanFinrank : ℤ)) :
    ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ = ((⊤ : Submodule R M).spanFinrank : ℤ) ∧
      minRankWeight C = 1 ∧ IsIMRDCode Ω C 1 := by
  obtain ⟨_, _, hn⟩ := spanFinrank_pos_and_card_pos_of_ne_bot hC
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr hn
  have hd1 := (one_le_minRankWeight_and_le_card hC).1
  have hsing := spanFinrank_le_card_mul_sub_minRankWeight hC
  have hd_le1 : minRankWeight C ≤ 1 := by
    by_contra hgt
    have hmul :
        (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C + 1) ≤
          (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hd_eq : minRankWeight C = 1 := by omega
  have hkm :
      (C.spanFinrank : ℤ) ≤ (Fintype.card Ω : ℤ) * ((⊤ : Submodule R M).spanFinrank : ℤ) := by
    rw [hd_eq] at hsing
    simpa using hsing
  have hceil_le : ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ ≤
      ((⊤ : Submodule R M).spanFinrank : ℤ) :=
    (ceil_div_le_iff (z := (C.spanFinrank : ℤ)) hn_pos).mpr hkm
  have hceil_ge : ((⊤ : Submodule R M).spanFinrank : ℤ) ≤
      ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ :=
    (le_ceil_div_iff (z := (C.spanFinrank : ℤ)) hn_pos).mpr hk
  have hceil_eq : ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ =
      ((⊤ : Submodule R M).spanFinrank : ℤ) := le_antisymm hceil_le hceil_ge
  exact ⟨hceil_eq, hd_eq, (isIMRDCode_one_iff hC).1.mpr (by omega)⟩

/-- When $C \ne \{0\}$ and $d \le \mathrm{rank}_R(M) - 2$, $C$ is NMRD if and only if
$\mathrm{rank}_R(C) = |\Omega|(\mathrm{rank}_R(M) - d)$ and $C$ is $2$-MRD. -/
theorem isNMRDCode_iff_eq_and_isIMRDCode_two {C : Submodule R (Ω → M)} (hC : C ≠ ⊥)
    (hd : minRankWeight C ≤ ((⊤ : Submodule R M).spanFinrank : ℤ) - 2) :
    IsNMRDCode Ω C ↔
      (C.spanFinrank : ℤ) =
        (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C) ∧
        IsIMRDCode Ω C 2 := by
  obtain ⟨_, _, hn⟩ := spanFinrank_pos_and_card_pos_of_ne_bot hC
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr hn
  rw [isNMRDCode_iff, isIMRDCode_iff]
  have harg : (2 - 1 : ℤ) * (Fintype.card Ω : ℤ) + 1 = (Fintype.card Ω : ℤ) + 1 := by ring
  rw [harg]
  have hceil_of_eq : (C.spanFinrank : ℤ) =
      (Fintype.card Ω : ℤ) * (((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C) →
      ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ =
        ((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C := fun hkeq ↦ by
    have h1 :=
      ceil_div_mul_eq (q := ((⊤ : Submodule R M).spanFinrank : ℤ) - minRankWeight C) hn_pos
    rw [← hkeq] at h1
    simpa only [Int.cast_natCast] using h1
  refine ⟨fun ⟨_, hkeq, himp⟩ ↦ ⟨hkeq, hC, ?_, ?_⟩,
    fun ⟨hkeq, _, _, h2⟩ ↦ ⟨hC, hkeq, fun _ ↦ ?_⟩⟩
  · have hceil := hceil_of_eq hkeq
    exact ⟨by omega, by omega⟩
  · have hceil := hceil_of_eq hkeq
    have hgw := himp hd
    omega
  · have hceil := hceil_of_eq hkeq
    omega

/-- Explicit formulas for the rank profile and generalized rank weights of an MRD code $C$:
$\psi(l) = |\Omega|(l - d + 1)$ on $[d - 1, \mathrm{rank}_R(M)]$ and
$\varphi(a) = \lceil a / |\Omega| \rceil + d - 1$ on $[1, \mathrm{rank}_R(C)]$. -/
theorem rankProfile_and_genRankWeight_of_isMRDCode {C : Submodule R (Ω → M)}
    (hMRD : IsMRDCode Ω C) :
    (∀ l ∈ Set.Icc (minRankWeight C - 1) ((⊤ : Submodule R M).spanFinrank : ℤ),
      rankProfile C l = (Fintype.card Ω : ℤ) * (l - minRankWeight C + 1)) ∧
    (∀ a ∈ Set.Icc 1 (C.spanFinrank : ℤ),
      genRankWeight C a = ⌈(a : ℚ) / (Fintype.card Ω : ℚ)⌉ + minRankWeight C - 1) := by
  rcases hMRD with ⟨hC, hkeq⟩
  obtain ⟨hk1, _, hn⟩ := spanFinrank_pos_and_card_pos_of_ne_bot hC
  exact ⟨right_eq_of_singleton_eq (Int.ofNat_le.mpr hk1) (Nat.cast_nonneg _)
      (isIntGaloisConnection_genRankWeight C) (rankProfile_zero C)
      (rankProfile_step_le_card C) hkeq,
    by
      intro a ha
      have h := left_eq_ceil_of_singleton_eq (Int.ofNat_le.mpr hk1) (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr hn) (isIntGaloisConnection_genRankWeight C)
        (rankProfile_zero C) (rankProfile_step_le_card C) hkeq a ha
      rw [← minRankWeight_def] at h
      simpa only [Int.cast_natCast] using h⟩

private lemma singleton_rhs_at_imrd_index {k m n i : ℤ} (hn : 0 < n) :
    m - (k - ((i - 1) * n + 1)) / n = m - ⌈(k : ℚ) / (n : ℚ)⌉ + i := by
  rw [ceil_div_eq_sub_one_div_add_one hn]
  have heq : k - ((i - 1) * n + 1) = (k - 1) + n * (-(i - 1)) := by ring
  rw [heq, Int.add_mul_ediv_left (k - 1) (-(i - 1)) (by omega)]
  ring

/-- Upper bound $\varphi((i - 1)|\Omega| + 1) \le m - \lceil k / |\Omega| \rceil + i$ for all
$i \in [1, \lceil k / |\Omega| \rceil]$ when $\mathrm{rank}_R(C) \ge 1$. -/
theorem genRankWeight_le_of_mem_Icc_ceil {C : Submodule R (Ω → M)} (hk : 1 ≤ C.spanFinrank)
    {i : ℤ} (hi : i ∈ Set.Icc 1 ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉) :
    genRankWeight C ((i - 1) * (Fintype.card Ω : ℤ) + 1) ≤
      ((⊤ : Submodule R M).spanFinrank : ℤ) -
        ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ + i := by
  have hC : C ≠ ⊥ := fun hbot ↦ by rw [hbot, Submodule.spanFinrank_bot] at hk; omega
  obtain ⟨_, _, hn⟩ := spanFinrank_pos_and_card_pos_of_ne_bot hC
  have : Nonempty Ω := Fintype.card_pos_iff.mp hn
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr hn
  rcases hi with ⟨hi1, hi_ceil⟩
  have ha_ge0 : 0 ≤ (i - 1) * (Fintype.card Ω : ℤ) + 1 := by
    have := Int.mul_nonneg (by omega : 0 ≤ i - 1) (by omega : 0 ≤ (Fintype.card Ω : ℤ))
    omega
  have ha_lek : (i - 1) * (Fintype.card Ω : ℤ) + 1 ≤ (C.spanFinrank : ℤ) := by
    have hle := (le_ceil_div_iff (z := (C.spanFinrank : ℤ)) hn_pos).mp
      (by simpa only [Int.cast_natCast] using hi_ceil)
    linarith
  have hbd := genRankWeight_le_generalized_singleton C _ ⟨ha_ge0, ha_lek⟩
  have hrhs := singleton_rhs_at_imrd_index (k := (C.spanFinrank : ℤ))
    (m := ((⊤ : Submodule R M).spanFinrank : ℤ)) (i := i) hn_pos
  simp only [Int.cast_natCast] at hrhs
  omega

/-- Upward persistence of the $i$-MRD property: if $C$ is $i$-MRD, then $C$ is $j$-MRD for all
$j \in [i, \lceil k / |\Omega| \rceil]$. -/
theorem isIMRDCode_of_le {C : Submodule R (Ω → M)} {i j : ℤ}
    (himrd : IsIMRDCode Ω C i)
    (hj : j ∈ Set.Icc i ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉) :
    IsIMRDCode Ω C j := by
  rcases himrd with ⟨hC, ⟨hi1, hi_ceil⟩, hφi⟩
  obtain ⟨_, _, hn⟩ := spanFinrank_pos_and_card_pos_of_ne_bot hC
  have : Nonempty Ω := Fintype.card_pos_iff.mp hn
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr hn
  rcases hj with ⟨hij, hj_ceil⟩
  have ha_ge0 : 0 ≤ (i - 1) * (Fintype.card Ω : ℤ) + 1 := by
    have := Int.mul_nonneg (by omega : 0 ≤ i - 1) (by omega : 0 ≤ (Fintype.card Ω : ℤ))
    omega
  have ha_lek : (i - 1) * (Fintype.card Ω : ℤ) + 1 ≤ (C.spanFinrank : ℤ) := by
    have hle := (le_ceil_div_iff (z := (C.spanFinrank : ℤ)) hn_pos).mp
      (by simpa only [Int.cast_natCast] using hi_ceil)
    linarith
  have hc_lek : (j - 1) * (Fintype.card Ω : ℤ) + 1 ≤ (C.spanFinrank : ℤ) := by
    have hle := (le_ceil_div_iff (z := (C.spanFinrank : ℤ)) hn_pos).mp
      (by simpa only [Int.cast_natCast] using hj_ceil)
    linarith
  have hac : (i - 1) * (Fintype.card Ω : ℤ) + 1 ≤ (j - 1) * (Fintype.card Ω : ℤ) + 1 := by
    have := Int.mul_le_mul_of_nonneg_right hij (by omega : 0 ≤ (Fintype.card Ω : ℤ))
    linarith
  have hmod : (j - 1) * (Fintype.card Ω : ℤ) + 1 ≡
      (i - 1) * (Fintype.card Ω : ℤ) + 1 [ZMOD (Fintype.card Ω : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨i - j, by ring⟩
  have hrhs_i := singleton_rhs_at_imrd_index (k := (C.spanFinrank : ℤ))
    (m := ((⊤ : Submodule R M).spanFinrank : ℤ)) (i := i) hn_pos
  have hrhs_j := singleton_rhs_at_imrd_index (k := (C.spanFinrank : ℤ))
    (m := ((⊤ : Submodule R M).spanFinrank : ℤ)) (i := j) hn_pos
  simp only [Int.cast_natCast] at hrhs_i hrhs_j
  have hφj := genRankWeight_eq_generalized_singleton_of_modEq C
    ((i - 1) * (Fintype.card Ω : ℤ) + 1) ⟨ha_ge0, ha_lek⟩ (hφi.trans hrhs_i.symm)
    ((j - 1) * (Fintype.card Ω : ℤ) + 1) ⟨hac, hc_lek⟩ hmod
  exact ⟨hC, ⟨by omega, hj_ceil⟩, hφj.trans hrhs_j⟩

/-- Equivalence of $\lceil k / |\Omega| \rceil$-MRD,
$\varphi(\lfloor (k - 1) / |\Omega| \rfloor |\Omega| + 1) = m$, and existence of some
$i \in [1, \lceil k / |\Omega| \rceil]$ for which $C$ is $i$-MRD. -/
theorem isIMRDCode_ceil_iff {C : Submodule R (Ω → M)} (hk : 1 ≤ C.spanFinrank) :
    (IsIMRDCode Ω C ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉ ↔
      genRankWeight C
        (⌊(((C.spanFinrank : ℤ) - 1 : ℤ) : ℚ) / (Fintype.card Ω : ℚ)⌋ *
          (Fintype.card Ω : ℤ) + 1) =
        ((⊤ : Submodule R M).spanFinrank : ℤ)) ∧
    (genRankWeight C
        (⌊(((C.spanFinrank : ℤ) - 1 : ℤ) : ℚ) / (Fintype.card Ω : ℚ)⌋ *
          (Fintype.card Ω : ℤ) + 1) =
        ((⊤ : Submodule R M).spanFinrank : ℤ) ↔
      ∃ i ∈ Set.Icc 1 ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉, IsIMRDCode Ω C i) := by
  have hC : C ≠ ⊥ := fun hbot ↦ by rw [hbot, Submodule.spanFinrank_bot] at hk; omega
  obtain ⟨_, _, hn⟩ := spanFinrank_pos_and_card_pos_of_ne_bot hC
  have hn_pos : (0 : ℤ) < (Fintype.card Ω : ℤ) := Nat.cast_pos.mpr hn
  set q := ⌈(C.spanFinrank : ℚ) / (Fintype.card Ω : ℚ)⌉
  have hq_ge1 : 1 ≤ q :=
    (le_ceil_div_iff (z := (C.spanFinrank : ℤ)) hn_pos).mpr (by simpa using Int.ofNat_le.mpr hk)
  have hq_sub1 : q - 1 = ⌊(((C.spanFinrank : ℤ) - 1 : ℤ) : ℚ) / (Fintype.card Ω : ℚ)⌋ := by
    have h1 := ceil_div_eq_sub_one_div_add_one (k := (C.spanFinrank : ℤ)) hn_pos
    have hfl := floor_div_eq_div ((C.spanFinrank : ℤ) - 1) hn_pos
    simp only [Int.cast_natCast] at h1 hfl
    omega
  have h1 : IsIMRDCode Ω C q ↔
      genRankWeight C
        (⌊(((C.spanFinrank : ℤ) - 1 : ℤ) : ℚ) / (Fintype.card Ω : ℚ)⌋ *
          (Fintype.card Ω : ℤ) + 1) =
        ((⊤ : Submodule R M).spanFinrank : ℤ) := by
    rw [isIMRDCode_iff, hq_sub1]
    have hrhs : ((⊤ : Submodule R M).spanFinrank : ℤ) - q + q =
        ((⊤ : Submodule R M).spanFinrank : ℤ) := by ring
    rw [hrhs]
    exact ⟨fun ⟨_, _, heq⟩ ↦ heq, fun heq ↦ ⟨hC, ⟨hq_ge1, le_rfl⟩, heq⟩⟩
  refine ⟨h1, ⟨fun heq ↦ ⟨q, ⟨hq_ge1, le_rfl⟩, h1.mpr heq⟩, ?_⟩⟩
  rintro ⟨i, hi, himrd⟩
  exact h1.mp (isIMRDCode_of_le himrd ⟨hi.2, le_rfl⟩)

/-- Evasive weight upper bound $\varphi(k - |\Omega|(h + 1) + 1) \le m - h$ and characterization
of $(h, h)$-evasiveness for $h \ge 0$ and $k \ge |\Omega|(h + 1)$. -/
theorem genRankWeight_evasive_le_and_self_iff [Nonempty Ω] (C : Submodule R (Ω → M)) {h : ℤ}
    (hh : 0 ≤ h) (hhk : (Fintype.card Ω : ℤ) * (h + 1) ≤ (C.spanFinrank : ℤ)) :
    genRankWeight C ((C.spanFinrank : ℤ) - (Fintype.card Ω : ℤ) * (h + 1) + 1) ≤
        ((⊤ : Submodule R M).spanFinrank : ℤ) - h ∧
      (IsEvasiveRankCode Ω C h h ↔
        genRankWeight C ((C.spanFinrank : ℤ) - (Fintype.card Ω : ℤ) * (h + 1) + 1) =
          ((⊤ : Submodule R M).spanFinrank : ℤ) - h) :=
  ⟨apply_le_sub_of_mul_add_one_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr Fintype.card_pos) (isIntGaloisConnection_genRankWeight C)
      (rankProfile_zero C) (rankProfile_step_le_card C) hh hhk,
    isEvasiveGalois_self_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr Fintype.card_pos) (isIntGaloisConnection_genRankWeight C)
      (rankProfile_zero C) (rankProfile_step_le_card C) hh hhk⟩

/-- If $C$ is $(h, r)$-evasive with $h \ge 0$, then $h \le r$ and $C$ is $(h - a, r - a)$-evasive
for all $a \in [0, h]$. -/
theorem le_and_isEvasiveRankCode_sub [Nonempty Ω] (C : Submodule R (Ω → M)) {h r : ℤ}
    (hh : 0 ≤ h) (hev : IsEvasiveRankCode Ω C h r) :
    h ≤ r ∧ ∀ a ∈ Set.Icc 0 h, IsEvasiveRankCode Ω C (h - a) (r - a) :=
  le_and_isEvasiveGalois_sub_of_isEvasiveGalois (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr Fintype.card_pos) (isIntGaloisConnection_genRankWeight C)
    (rankProfile_zero C) (rankProfile_step_le_card C) hh hev

end CodeFamiliesProperties

/-! ### Free-submodule characterization and free hulls over two-sided chain rings -/

section ChainRingFreeHull

variable {R : Type u} {M : Type v} {Ω : Type w}
  [Ring R] [Ring.IsChainRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [Finite Ω]

/-- Over a two-sided chain ring $R$ and a finitely generated free left $R$-module $M$, the rank
profile $\psi(l)$ for $l \in [0, \mathrm{rank}_R(M)]$ can be computed over free submodules
$V \le_R M$ of rank $l$. -/
theorem rankProfile_eq_sSup_free (C : Submodule R (Ω → M)) {l : ℤ}
    (hl : l ∈ Set.Icc 0 ((⊤ : Submodule R M).spanFinrank : ℤ)) :
    rankProfile C l =
      sSup {((C ⊓ piConstSubmodule Ω V).spanFinrank : ℤ) |
        (V : Submodule R M) (_ : Module.Free R V) (_ : (V.spanFinrank : ℤ) = l)} := by
  have hgreat := isGreatest_rankProfile C hl
  let SF : Set ℤ := {((C ⊓ piConstSubmodule Ω V).spanFinrank : ℤ) |
    (V : Submodule R M) (_ : Module.Free R V) (_ : (V.spanFinrank : ℤ) = l)}
  have hSF_bdd : BddAbove SF :=
    ⟨(C.spanFinrank : ℤ), by
      rintro _ ⟨V, _, _, rfl⟩
      exact Int.ofNat_le.mpr (Submodule.spanFinrank_mono inf_le_left)⟩
  obtain ⟨U₀, hU₀l, hU₀eq⟩ := hgreat.1
  obtain ⟨V₀, hV₀free, hU₀V₀, hV₀rank, _⟩ := Submodule.exists_free_hull_of_isChainRing U₀
  have hV₀_mem : ((C ⊓ piConstSubmodule Ω V₀).spanFinrank : ℤ) ∈ SF :=
    ⟨V₀, hV₀free, by omega, rfl⟩
  refine le_antisymm ?_ (csSup_le ⟨_, hV₀_mem⟩ ?_)
  · have hmono : C ⊓ piConstSubmodule Ω U₀ ≤ C ⊓ piConstSubmodule Ω V₀ :=
      inf_le_inf_left C (piConstSubmodule_mono hU₀V₀)
    exact (hU₀eq ▸ Int.ofNat_le.mpr (Submodule.spanFinrank_mono hmono)).trans
      (le_csSup hSF_bdd hV₀_mem)
  · rintro _ ⟨V, _, hVl, rfl⟩
    exact hgreat.2 ⟨V, hVl, rfl⟩

/-- Over a two-sided chain ring $R$ and a finitely generated free left $R$-module $M$, every code
$C \le_R M^{\Omega}$ is contained in a free code $E \le_R M^{\Omega}$ of equal generator rank
whose generalized rank weight and rank profile functions coincide identically with those of
$C$. -/
theorem exists_free_hull_eq_genRankWeight_and_rankProfile (C : Submodule R (Ω → M)) :
    ∃ E : Submodule R (Ω → M), Module.Free R E ∧ C ≤ E ∧ E.spanFinrank = C.spanFinrank ∧
      genRankWeight E = genRankWeight C ∧ rankProfile E = rankProfile C := by
  obtain ⟨E, hEfree, hCE, hErank, hEinf⟩ := Submodule.exists_free_hull_of_isChainRing C
  have hprof : rankProfile E = rankProfile C := by
    ext l
    simp only [rankProfile_def, hEinf]
  have hgw : genRankWeight E = genRankWeight C := by
    ext r
    by_cases hr : r ∈ Set.Icc 0 (C.spanFinrank : ℤ)
    · have hrE : r ∈ Set.Icc 0 (E.spanFinrank : ℤ) := by rwa [hErank]
      rw [genRankWeight_eq_sInf_submodule E hrE, genRankWeight_eq_sInf_submodule C hr]
      simp only [hEinf]
    · have hE_empty : {((rankSupport R (D : Set (Ω → M))).spanFinrank : ℤ) |
          (D : Submodule R (Ω → M)) (_ : D ≤ E) (_ : (D.spanFinrank : ℤ) = r)} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        rintro D hDE hDr _
        have hle : D.spanFinrank ≤ C.spanFinrank := hErank ▸ Submodule.spanFinrank_mono hDE
        exact hr ⟨by omega, by omega⟩
      have hC_empty : {((rankSupport R (D : Set (Ω → M))).spanFinrank : ℤ) |
          (D : Submodule R (Ω → M)) (_ : D ≤ C) (_ : (D.spanFinrank : ℤ) = r)} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        rintro D hDC hDr _
        have hle : D.spanFinrank ≤ C.spanFinrank := Submodule.spanFinrank_mono hDC
        exact hr ⟨by omega, by omega⟩
      rw [genRankWeight_def, genRankWeight_def, hE_empty, hC_empty]
  exact ⟨E, hEfree, hCE, hErank, hgw, hprof⟩

/-- Interval-scoped form of `exists_free_hull_eq_genRankWeight_and_rankProfile`. -/
theorem exists_free_hull_same_genRankWeight_and_rankProfile (C : Submodule R (Ω → M)) :
    ∃ E : Submodule R (Ω → M), Module.Free R E ∧ C ≤ E ∧ E.spanFinrank = C.spanFinrank ∧
      (∀ r ∈ Set.Icc 0 (C.spanFinrank : ℤ), genRankWeight E r = genRankWeight C r) ∧
      (∀ l ∈ Set.Icc 0 ((⊤ : Submodule R M).spanFinrank : ℤ),
        rankProfile E l = rankProfile C l) := by
  obtain ⟨E, hEfree, hCE, hErank, hgw, hprof⟩ :=
    exists_free_hull_eq_genRankWeight_and_rankProfile C
  exact ⟨E, hEfree, hCE, hErank, fun r _ ↦ congrFun hgw r, fun l _ ↦ congrFun hprof l⟩

end ChainRingFreeHull

/-! ### Parallel specialization for finitely generated right modules via `Rᵐᵒᵖ` -/

section RightModuleParallel

variable {R : Type u} {Q : Type v} {Ω : Type w}
  [Ring R] [AddCommGroup Q] [Module Rᵐᵒᵖ Q] [Module.Finite Rᵐᵒᵖ Q] [Fintype Ω]

/-- Over a principal right ideal ring (`[IsPrincipalIdealRing Rᵐᵒᵖ]`, in particular any right
chain ring `[Ring.IsRightChainRing R]`), `genRankWeight` and `rankProfile` on right-module codes
$D \le_{R^{\mathrm{op}}} Q^{\Omega}$ form an integer Galois connection with zero initial profile
and step bound $|\Omega|$. -/
theorem isIntGaloisConnection_genRankWeight_op [IsPrincipalIdealRing Rᵐᵒᵖ]
    (D : Submodule Rᵐᵒᵖ (Ω → Q)) :
    IsIntGaloisConnection
        (Set.Icc 0 (D.spanFinrank : ℤ))
        (Set.Icc 0 ((⊤ : Submodule Rᵐᵒᵖ Q).spanFinrank : ℤ))
        (genRankWeight D) (rankProfile D) ∧
      rankProfile D 0 = 0 ∧
      ∀ l ∈ Set.Icc 1 ((⊤ : Submodule Rᵐᵒᵖ Q).spanFinrank : ℤ),
        rankProfile D l - rankProfile D (l - 1) ≤ (Fintype.card Ω : ℤ) :=
  ⟨isIntGaloisConnection_genRankWeight D, rankProfile_zero D, rankProfile_step_le_card D⟩

/-- Over a two-sided chain ring `R` and a finitely generated free right `R`-module `Q`, every
right-module code $D \le_{R^{\mathrm{op}}} Q^{\Omega}$ admits a free hull preserving rank,
generalized rank weights, and rank profiles, and its MRD/QMRD predicates specialize directly. -/
theorem exists_free_hull_same_genRankWeight_and_rankProfile_op [Ring.IsChainRing R]
    [Module.Free Rᵐᵒᵖ Q] (D : Submodule Rᵐᵒᵖ (Ω → Q)) :
    (∃ E : Submodule Rᵐᵒᵖ (Ω → Q), Module.Free Rᵐᵒᵖ E ∧ D ≤ E ∧
      E.spanFinrank = D.spanFinrank ∧
      genRankWeight E = genRankWeight D ∧ rankProfile E = rankProfile D) ∧
    (D ≠ ⊥ →
      (IsIMRDCode Ω D 1 ↔ IsMRDCode Ω D ∨ IsQMRDCode Ω D)) := by
  refine ⟨exists_free_hull_eq_genRankWeight_and_rankProfile D, fun hD ↦ ?_⟩
  exact (isIMRDCode_one_iff hD).1.trans (isIMRDCode_one_iff hD).2

end RightModuleParallel

end Papers.arxiv_2607_02377
