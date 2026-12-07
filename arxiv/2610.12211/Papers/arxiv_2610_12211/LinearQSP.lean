module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazar Yueksel, "Verification with Transfer:
   Exact Information Frontiers and Their Price in Calls", arXiv:2610.12211 (v1),
   https://arxiv.org/abs/2610.12211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2610_12211.LinearRank

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-!
# Quotient-Subspace Planner (Theorem 10), Gaussian Subspace Bounds, and Corollary 11

Formalizes Section 3 (`sec:planner`), Appendix M (`app:planner`), and the full quotient-subspace
form of Corollary 11 (`cor:waste`, `app:calls`) from `arXiv:2610.12211v1` under standard Lean
axioms:
- **Nuisance quotient, eligibility, and target gain (`eq:eligible`)**: `rowSpaceT`, `jointSpace`,
  `nuisanceDim`, `vBar`, `quotientSpace`, `eligSet`, `targetGain`, and the rank-nullity identity
  `targetGain_eq_finrank_inf_rowSpaceT`.
- **Theorem 10 (`thm:qsp`, eq. (13)) & attaining prefix**: `genSubspaces`,
  `thm10_prefix_witness`, `thm10_prefix_attains`, and `thm10_qsp`.
- **Closure enumeration, `qBinom` count, $\mathcal{N}_h$ bound, and certificates**:
  `closureStep`, `closureEnum`, `thm10_closure_complete`, `card_subspaces_finrank_eq`,
  `card_genSubspaces_le`, `qBinom_two_le_four_mul`, `Nh_le`, `QSPCertificate`,
  `IsValidQSPCertificate`, `thm10_certificate_sound`, and `exists_valid_qspCertificate`.
- **Full QSP Corollary 11**: `nuisanceCost`, `qspHardCap`, `cor11_qsp_nuisance`,
  `cor11_zero_excess_iff`, `cor11_hardcap_qsp_iff`, `cor11_sourceFirst_qsp_ecalls`, and
  `cor11_interleave_nuisance_witness`.
-/

public section
noncomputable section
open scoped BigOperators
open Finset
namespace Papers.arxiv_2610_12211

section QuotientAndEligibility

/-- Target row space $\mathcal{T} = \mathrm{row}(T) \le \mathbb{F}_2^d$. -/
def rowSpaceT {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) :
    Submodule (ZMod 2) (Fin d → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range T.row)

lemma rowSpaceT_def {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) :
    rowSpaceT T = Submodule.span (ZMod 2) (Set.range T.row) := by rfl

lemma finrank_rowSpaceT {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) :
    Module.finrank (ZMod 2) (rowSpaceT T) = T.rank := by
  rw [rowSpaceT_def, ← Matrix.rank_eq_finrank_span_row T]

lemma mem_rowSpaceT_of_row {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) (i : Fin k) :
    T.row i ∈ rowSpaceT T := by rw [rowSpaceT_def]; exact Submodule.subset_span ⟨i, rfl⟩

/-- Joint row space $\mathcal{V} = \mathrm{span}(T, v_1, \dots, v_J) \le \mathbb{F}_2^d$. -/
def jointSpace {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : Submodule (ZMod 2) (Fin d → ZMod 2) :=
  rowSpaceT T ⊔ Submodule.span (ZMod 2) (Set.range v)

lemma jointSpace_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    jointSpace T v = rowSpaceT T ⊔ Submodule.span (ZMod 2) (Set.range v) := by rfl

lemma rowSpaceT_le_jointSpace {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : rowSpaceT T ≤ jointSpace T v := by
  rw [jointSpace_def]; exact le_sup_left

lemma span_source_le_jointSpace {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : Submodule.span (ZMod 2) (Set.range v) ≤ jointSpace T v := by
  rw [jointSpace_def]; exact le_sup_right

lemma mem_jointSpace_source {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (j : Fin J) : v j ∈ jointSpace T v :=
  span_source_le_jointSpace T v (Submodule.subset_span ⟨j, rfl⟩)

/-- Nuisance dimension $h = \dim \mathcal{V} - \dim \mathcal{T}$. -/
def nuisanceDim {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : ℕ :=
  Module.finrank (ZMod 2) (jointSpace T v) - Module.finrank (ZMod 2) (rowSpaceT T)

lemma nuisanceDim_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    nuisanceDim T v =
      Module.finrank (ZMod 2) (jointSpace T v) - Module.finrank (ZMod 2) (rowSpaceT T) := by rfl

lemma nuisanceDim_eq_sub_rank {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    nuisanceDim T v = Module.finrank (ZMod 2) (jointSpace T v) - T.rank := by
  rw [nuisanceDim_def, finrank_rowSpaceT]

lemma nuisanceDim_eq_of_rank {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) :
    nuisanceDim T v = Module.finrank (ZMod 2) (jointSpace T v) - k := by
  rw [nuisanceDim_eq_sub_rank, hT]

lemma nuisanceDim_add_rank_eq {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    nuisanceDim T v + T.rank = Module.finrank (ZMod 2) (jointSpace T v) := by
  have hle : T.rank ≤ Module.finrank (ZMod 2) (jointSpace T v) := by
    rw [← finrank_rowSpaceT]; exact Submodule.finrank_mono (rowSpaceT_le_jointSpace T v)
  rw [nuisanceDim_eq_sub_rank]; omega

/-- Projected source row $\bar{v}_j \in \mathbb{F}_2^d / \mathcal{T}$. -/
def vBar {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (j : Fin J) : (Fin d → ZMod 2) ⧸ rowSpaceT T :=
  (rowSpaceT T).mkQ (v j)

lemma vBar_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (j : Fin J) : vBar T v j = (rowSpaceT T).mkQ (v j) := by rfl

@[simp] lemma vBar_apply {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (j : Fin J) : vBar T v j = (rowSpaceT T).mkQ (v j) := by rfl

/-- Nuisance quotient subspace $\mathcal{V} / \mathcal{T}$ inside $\mathbb{F}_2^d / \mathcal{T}$. -/
def quotientSpace {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T) :=
  Submodule.map (rowSpaceT T).mkQ (jointSpace T v)

lemma quotientSpace_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    quotientSpace T v = Submodule.map (rowSpaceT T).mkQ (jointSpace T v) := by rfl

lemma quotientSpace_eq_span_vBar {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    quotientSpace T v = Submodule.span (ZMod 2) (Set.range (vBar T v)) := by
  rw [quotientSpace_def, jointSpace_def, Submodule.map_sup]
  have hT : Submodule.map (rowSpaceT T).mkQ (rowSpaceT T) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (rowSpaceT T)).mpr hx
  rw [hT, bot_sup_eq, LinearMap.map_span]; congr 1; ext y; simp

private lemma mem_quotientSpace_vBar {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (j : Fin J) : vBar T v j ∈ quotientSpace T v := by
  rw [quotientSpace_eq_span_vBar]; exact Submodule.subset_span ⟨j, rfl⟩

lemma finrank_quotientSpace {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    Module.finrank (ZMod 2) (quotientSpace T v) = nuisanceDim T v := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((rowSpaceT T).mkQ.domRestrict (jointSpace T v))
  rw [LinearMap.range_domRestrict, ← quotientSpace_def, LinearMap.ker_domRestrict,
    Submodule.ker_mkQ, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    inf_eq_right.mpr (rowSpaceT_le_jointSpace T v)] at hrn
  rw [nuisanceDim_def]; omega

/-- Eligible source indices $\mathcal{E}(U) = \{j : \bar{v}_j \in U\}$ (eq. (12)). -/
def eligSet {d k J : ℕ} (v : Fin J → Fin d → ZMod 2) (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) : Finset (Fin J) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun j ↦ vBar T v j ∈ U

lemma eligSet_def {d k J : ℕ} (v : Fin J → Fin d → ZMod 2) (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :
    eligSet v T U = let _ := Classical.propDecidable; Finset.univ.filter fun j ↦ vBar T v j ∈ U :=
  by rfl

@[simp] lemma mem_eligSet {d k J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) (j : Fin J) :
    j ∈ eligSet v T U ↔ vBar T v j ∈ U := by classical simp [eligSet_def]

/-- Target gain $t(U) = \mathrm{rank}\{v_j : j \in \mathcal{E}(U)\} - \dim U$ (eq. (12)). -/
def targetGain {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2)
    (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (eligSet v T U : Set (Fin J)))) -
    Module.finrank (ZMod 2) U

lemma targetGain_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :
    targetGain T v U =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (eligSet v T U : Set (Fin J)))) -
        Module.finrank (ZMod 2) U := by rfl

private lemma span_image_eq_span_bankSubmatrix {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) :
    Submodule.span (ZMod 2) (v '' (S : Set (Fin J))) =
      Submodule.span (ZMod 2) (Set.range (bankSubmatrix v S).row) := by
  congr 1; ext x; simp [Set.mem_image, Set.mem_range, bankSubmatrix_row]

private lemma finrank_span_image_le_card {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (S : Set (Fin J)))) ≤ S.card := by
  rw [span_image_eq_span_bankSubmatrix, ← Matrix.rank_eq_finrank_span_row]
  simpa using Matrix.rank_le_card_height (bankSubmatrix v S)

private lemma rho_eq_finrank_inf {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    rho T v S =
      Module.finrank (ZMod 2)
        ↥(Submodule.span (ZMod 2) (v '' (S : Set (Fin J))) ⊓ rowSpaceT T) := by
  rw [rho_def, Matrix.rank_eq_finrank_span_row T,
    Matrix.rank_eq_finrank_span_row (bankSubmatrix v S),
    Matrix.rank_eq_finrank_span_row (Matrix.fromRows T (bankSubmatrix v S))]
  have hfrom : Submodule.span (ZMod 2) (Set.range (Matrix.fromRows T (bankSubmatrix v S)).row) =
      rowSpaceT T ⊔ Submodule.span (ZMod 2) (Set.range (bankSubmatrix v S).row) := by
    simp only [rowSpaceT_def, ← Submodule.span_union]; congr 1; ext x
    simp only [Set.mem_range, Sum.exists, Set.mem_union]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, hi⟩) fun ⟨⟨j, hj⟩, h⟩ ↦ Or.inr ⟨⟨j, hj⟩, h⟩,
      fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, hi⟩) fun ⟨⟨j, hj⟩, h⟩ ↦ Or.inr ⟨⟨j, hj⟩, h⟩⟩
  rw [hfrom, ← span_image_eq_span_bankSubmatrix v S, ← rowSpaceT_def]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (rowSpaceT T) (Submodule.span (ZMod 2) (v '' (S : Set (Fin J))))
  rw [inf_comm]; omega

private lemma finrank_span_eq_rho_add_finrank_span_vBar {d k J : ℕ}
    (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (S : Set (Fin J)))) =
      rho T v S +
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J)))) := by
  let W := Submodule.span (ZMod 2) (v '' (S : Set (Fin J)))
  have hrn := LinearMap.finrank_range_add_finrank_ker ((rowSpaceT T).mkQ.domRestrict W)
  have hrange : LinearMap.range ((rowSpaceT T).mkQ.domRestrict W) =
      Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J))) := by
    rw [LinearMap.range_domRestrict, LinearMap.map_span]; congr 1; ext y; simp
  have hker : Module.finrank (ZMod 2) (LinearMap.ker ((rowSpaceT T).mkQ.domRestrict W)) =
      rho T v S := by
    rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype]
    dsimp only [W]; rw [rho_eq_finrank_inf]
  dsimp only [W] at hrn; rw [hrange, hker] at hrn; omega

lemma finrank_le_finrank_span_eligSet {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (hU : Submodule.span (ZMod 2) (vBar T v '' (eligSet v T U : Set (Fin J))) = U) :
    Module.finrank (ZMod 2) U ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (eligSet v T U : Set (Fin J)))) := by
  have h := finrank_span_eq_rho_add_finrank_span_vBar T v (eligSet v T U)
  rw [hU] at h; omega

/-- Rank-nullity identity (`app:planner`): when `U` is generated by its eligible directions,
$t(U) = \dim(\mathrm{span}\{v_j : j \in \mathcal{E}(U)\} \cap \mathcal{T})$. -/
theorem targetGain_eq_finrank_inf_rowSpaceT {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (hU : Submodule.span (ZMod 2) (vBar T v '' (eligSet v T U : Set (Fin J))) = U) :
    targetGain T v U =
      Module.finrank (ZMod 2)
        ↥(Submodule.span (ZMod 2) (v '' (eligSet v T U : Set (Fin J))) ⊓ rowSpaceT T) := by
  have h := finrank_span_eq_rho_add_finrank_span_vBar T v (eligSet v T U)
  rw [hU, rho_eq_finrank_inf] at h; rw [targetGain_def]; omega

theorem rho_eligSet_eq_targetGain {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (hU : Submodule.span (ZMod 2) (vBar T v '' (eligSet v T U : Set (Fin J))) = U) :
    rho T v (eligSet v T U) = targetGain T v U := by
  rw [rho_eq_finrank_inf, targetGain_eq_finrank_inf_rowSpaceT T v hU]

end QuotientAndEligibility

section Theorem10QSP

private lemma span_insert_eq_sup {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (x : V) (s : Set V) :
    Submodule.span K (insert x s) = Submodule.span K s ⊔ Submodule.span K {x} := by
  rw [← Set.singleton_union, Submodule.span_union, sup_comm]

/-- Family $\mathcal{U} = \{\mathrm{span}(\bar{v}_j : j \in S) : S \subseteq [J]\}$ of
generated subspaces of the nuisance quotient. -/
def genSubspaces {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    Finset (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :=
  let _ := Classical.decEq (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T))
  (Finset.univ : Finset (Finset (Fin J))).image
    fun S : Finset (Fin J) ↦ Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J)))

lemma genSubspaces_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    genSubspaces T v =
      let _ := Classical.decEq (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T))
      (Finset.univ : Finset (Finset (Fin J))).image
        fun S : Finset (Fin J) ↦ Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J))) := by rfl

@[simp] lemma mem_genSubspaces_iff {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :
    U ∈ genSubspaces T v ↔
      ∃ S : Finset (Fin J), U = Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J))) := by
  classical rw [genSubspaces_def, Finset.mem_image]
  exact ⟨fun ⟨S, _, hS⟩ ↦ ⟨S, hS.symm⟩, fun ⟨S, hS⟩ ↦ ⟨S, Finset.mem_univ S, hS.symm⟩⟩

lemma bot_mem_genSubspaces {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    (⊥ : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) ∈ genSubspaces T v :=
  (mem_genSubspaces_iff T v _).mpr ⟨∅, by simp⟩

lemma le_quotientSpace_of_mem_genSubspaces {d k J : ℕ}
    (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2)
    {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (hU : U ∈ genSubspaces T v) : U ≤ quotientSpace T v := by
  obtain ⟨S, rfl⟩ := (mem_genSubspaces_iff T v U).mp hU
  rw [quotientSpace_eq_span_vBar]; exact Submodule.span_mono (Set.image_subset_range _ _)

lemma finrank_le_nuisanceDim_of_mem_genSubspaces {d k J : ℕ}
    (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2)
    {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (hU : U ∈ genSubspaces T v) : Module.finrank (ZMod 2) U ≤ nuisanceDim T v := by
  rw [← finrank_quotientSpace T v]
  exact Submodule.finrank_mono (le_quotientSpace_of_mem_genSubspaces T v hU)

lemma span_vBar_eligSet_eq_of_mem_genSubspaces {d k J : ℕ}
    (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2)
    {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (hU : U ∈ genSubspaces T v) :
    Submodule.span (ZMod 2) (vBar T v '' (eligSet v T U : Set (Fin J))) = U := by
  obtain ⟨S, rfl⟩ := (mem_genSubspaces_iff T v U).mp hU
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨j, hj, rfl⟩; exact (mem_eligSet v T _ j).mp (Finset.mem_coe.mp hj)
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_coe.mpr ((mem_eligSet v T _ j).mpr (Submodule.subset_span ⟨j, hj, rfl⟩)),
      rfl⟩

private lemma finrank_sup_span_singleton_of_notMem {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) {x : V} (hx : x ∉ W) :
    Module.finrank K ↥(W ⊔ Submodule.span K {x}) = Module.finrank K W + 1 := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ W.zero_mem)
  have hinf : W ⊓ Submodule.span K {x} = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨hyW, hyx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using W.smul_mem c⁻¹ hyW) hx
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {x})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hdim; exact hdim

private lemma exists_mem_notMem_of_finrank_lt_span {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {J : ℕ} (f : Fin J → V)
    (E : Finset (Fin J)) (W : Submodule (ZMod 2) V)
    (hW : W ≤ Submodule.span (ZMod 2) (f '' (E : Set (Fin J))))
    (hlt : Module.finrank (ZMod 2) W <
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (f '' (E : Set (Fin J))))) :
    ∃ j ∈ E, f j ∉ W := by
  by_contra h; push Not at h
  have hle : Submodule.span (ZMod 2) (f '' (E : Set (Fin J))) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; exact h j (Finset.mem_coe.mp hj)
  rw [le_antisymm hW hle] at hlt; exact lt_irrefl _ hlt

private lemma extend_quot_basis_list {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T))
    (hU : Submodule.span (ZMod 2) (vBar T v '' (eligSet v T U : Set (Fin J))) = U) :
    ∀ (m : ℕ) (L : List (Fin J)), L.Nodup → (∀ j ∈ L, j ∈ eligSet v T U) →
      Submodule.span (ZMod 2) (vBar T v '' (L.toFinset : Set (Fin J))) ≤ U →
      Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (vBar T v '' (L.toFinset : Set (Fin J)))) = L.length →
      L.length + m = Module.finrank (ZMod 2) U →
      ∃ L' : List (Fin J), L'.Nodup ∧ (∀ j ∈ L', j ∈ eligSet v T U) ∧
        L'.length = Module.finrank (ZMod 2) U ∧
        Submodule.span (ZMod 2) (vBar T v '' (L'.toFinset : Set (Fin J))) = U := by
  intro m; induction m with
  | zero =>
    intro L hnd hE hle hdim hlen
    exact ⟨L, hnd, hE, by omega, Submodule.eq_of_le_of_finrank_eq hle (by omega)⟩
  | succ m ih =>
    intro L hnd hE hle hdim hlen
    let W := Submodule.span (ZMod 2) (vBar T v '' (L.toFinset : Set (Fin J)))
    have hlt : Module.finrank (ZMod 2) W <
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (vBar T v '' (eligSet v T U : Set (Fin J)))) := by
      dsimp [W]; rw [hU]; omega
    obtain ⟨j, hjE, hjW⟩ := exists_mem_notMem_of_finrank_lt_span (vBar T v) (eligSet v T U) W
      (hU.symm ▸ hle) hlt
    have hjL : j ∉ L := fun h ↦
      hjW (Submodule.subset_span ⟨j, Finset.mem_coe.mpr (List.mem_toFinset.mpr h), rfl⟩)
    have hsp : Submodule.span (ZMod 2) (vBar T v '' ((j :: L).toFinset : Set (Fin J))) =
        W ⊔ Submodule.span (ZMod 2) {vBar T v j} := by
      simp only [List.toFinset_cons, Finset.coe_insert, Set.image_insert_eq,
        span_insert_eq_sup, W]
    have hdim' : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (vBar T v '' ((j :: L).toFinset : Set (Fin J)))) =
        (j :: L).length := by
      rw [hsp, finrank_sup_span_singleton_of_notMem W hjW]; dsimp [W]
      rw [hdim]
    have hle' : Submodule.span (ZMod 2) (vBar T v '' ((j :: L).toFinset : Set (Fin J))) ≤ U :=
      hsp ▸ sup_le hle (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr ((mem_eligSet v T U j).mp hjE)))
    exact ih (j :: L) (List.nodup_cons.mpr ⟨hjL, hnd⟩)
      (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hjE) (hE x))
      hle' hdim' (by simp [List.length_cons]; omega)

private lemma extend_orig_basis_list {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T))
    (hU : Submodule.span (ZMod 2) (vBar T v '' (eligSet v T U : Set (Fin J))) = U) :
    ∀ (m : ℕ) (L : List (Fin J)), L.Nodup → (∀ j ∈ L, j ∈ eligSet v T U) →
      Submodule.span (ZMod 2) (vBar T v '' (L.toFinset : Set (Fin J))) = U →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (L.toFinset : Set (Fin J)))) =
        L.length →
      L.length + m = Module.finrank (ZMod 2) U + targetGain T v U →
      ∃ ext : List (Fin J), (L ++ ext).Nodup ∧ (∀ j ∈ L ++ ext, j ∈ eligSet v T U) ∧
        ext.length = m ∧
        ∀ r ≤ m,
          Submodule.span (ZMod 2)
            (vBar T v '' (((L ++ ext).take (L.length + r)).toFinset : Set (Fin J))) = U ∧
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
            (v '' (((L ++ ext).take (L.length + r)).toFinset : Set (Fin J)))) = L.length + r := by
  intro m; induction m with
  | zero =>
    intro L hnd hE hbar hdim hlen
    refine ⟨[], by simpa, by simpa using hE, rfl, fun r hr ↦ ?_⟩
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
    rw [add_zero, List.append_nil, List.take_length]; exact ⟨hbar, hdim⟩
  | succ m ih =>
    intro L hnd hE hbar hdim hlen
    let E := eligSet v T U
    let W := Submodule.span (ZMod 2) (v '' (L.toFinset : Set (Fin J)))
    let W_E := Submodule.span (ZMod 2) (v '' (E : Set (Fin J)))
    have hW_le : W ≤ W_E := Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr
      fun j hj ↦ hE j (List.mem_toFinset.mp hj)))
    have hfin_E : Module.finrank (ZMod 2) W_E = Module.finrank (ZMod 2) U + targetGain T v U := by
      have := finrank_le_finrank_span_eligSet T v hU
      rw [targetGain_def]; dsimp [W_E, E]; omega
    have hlt : Module.finrank (ZMod 2) W < Module.finrank (ZMod 2) W_E := by dsimp [W]; omega
    obtain ⟨j, hjE, hjW⟩ := exists_mem_notMem_of_finrank_lt_span v E W hW_le hlt
    have hjL : j ∉ L := fun h ↦
      hjW (Submodule.subset_span ⟨j, Finset.mem_coe.mpr (List.mem_toFinset.mpr h), rfl⟩)
    let L' := L ++ [j]
    have hnd' : L'.Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton j, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact fun h ↦ hjL (h ▸ ha)⟩
    have hE' : ∀ x ∈ L', x ∈ E := fun x hx ↦
      (List.mem_append.mp hx).elim (hE x) fun h ↦ (List.mem_singleton.mp h) ▸ hjE
    have htoF : L'.toFinset = insert j L.toFinset := by ext x; simp [L']
    have hbar' : Submodule.span (ZMod 2) (vBar T v '' (L'.toFinset : Set (Fin J))) = U := by
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (mem_eligSet v T U x).mp (hE' x (List.mem_toFinset.mp (Finset.mem_coe.mp hx)))
      · rw [← hbar]; exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr fun x hx ↦ by
          rw [htoF]; exact Finset.mem_insert_of_mem hx))
    have hsp' : Submodule.span (ZMod 2) (v '' (L'.toFinset : Set (Fin J))) =
        W ⊔ Submodule.span (ZMod 2) {v j} := by
      rw [htoF, Finset.coe_insert, Set.image_insert_eq, span_insert_eq_sup]
    have hdim' : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (v '' (L'.toFinset : Set (Fin J)))) = L'.length := by
      rw [hsp', finrank_sup_span_singleton_of_notMem W hjW]; dsimp [W]
      rw [hdim, List.length_append, List.length_singleton]
    obtain ⟨ext, hext_nd, hext_E, hext_len, hext_pref⟩ :=
      ih L' hnd' hE' hbar' hdim' (by simp [L']; omega)
    have hcat : L ++ (j :: ext) = L' ++ ext := by simp [L']
    refine ⟨j :: ext, hcat ▸ hext_nd, fun x hx ↦ hext_E x (hcat ▸ hx), by simp [hext_len],
      fun r hr ↦ ?_⟩
    cases r with
    | zero => rw [add_zero, List.take_left' (by simp)]; exact ⟨hbar, hdim⟩
    | succ r =>
      have htake : (L ++ (j :: ext)).take (L.length + (r + 1)) =
          (L' ++ ext).take (L'.length + r) := by rw [hcat]; congr 1; simp [L']; omega
      rw [htake]
      have hpr := hext_pref r (Nat.le_of_succ_le_succ hr)
      exact ⟨hpr.1, hpr.2.trans (by simp [L']; omega)⟩

/-- **Theorem 10 attaining prefix witness (`app:planner`)**: for every generated quotient
subspace $U \in \mathcal{U}$, there is a duplicate-free list $L$ of eligible sources of length
$\dim U + t(U)$ whose prefixes of length $\dim U + s$ ($0 \le s \le t(U)$) attain target gain
$\rho(S) = s$. -/
theorem thm10_prefix_witness {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (hU : U ∈ genSubspaces T v) :
    ∃ L : List (Fin J), L.Nodup ∧ (∀ j ∈ L, j ∈ eligSet v T U) ∧
      L.length = Module.finrank (ZMod 2) U + targetGain T v U ∧
      ∀ s ≤ targetGain T v U,
        let S := (L.take (Module.finrank (ZMod 2) U + s)).toFinset
        S ⊆ eligSet v T U ∧ S.card = Module.finrank (ZMod 2) U + s ∧ rho T v S = s := by
  have hgen := span_vBar_eligSet_eq_of_mem_genSubspaces T v hU
  obtain ⟨L₁, hL₁_nd, hL₁_E, hL₁_len, hL₁_bar⟩ :=
    extend_quot_basis_list T v U hgen (Module.finrank (ZMod 2) U) [] List.nodup_nil
      (fun _ h ↦ by simp at h) (by simp)
      (by rw [List.toFinset_nil, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
        finrank_bot]; rfl) (by simp)
  have hL₁_dim : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (v '' (L₁.toFinset : Set (Fin J)))) = L₁.length := by
    have h1 := finrank_span_eq_rho_add_finrank_span_vBar T v L₁.toFinset
    rw [hL₁_bar, ← hL₁_len] at h1
    have h2 := finrank_span_image_le_card v L₁.toFinset
    have h3 : L₁.toFinset.card ≤ L₁.length := List.toFinset_card_le L₁
    omega
  obtain ⟨ext, hnd, hE, hex_len, hpref⟩ :=
    extend_orig_basis_list T v U hgen (targetGain T v U) L₁ hL₁_nd hL₁_E hL₁_bar hL₁_dim
      (by omega)
  refine ⟨L₁ ++ ext, hnd, hE, by simp [hL₁_len, hex_len], fun s hs ↦ ?_⟩
  have htake_nd : ((L₁ ++ ext).take (Module.finrank (ZMod 2) U + s)).Nodup :=
    hnd.sublist (List.take_sublist _ _)
  have htake_len : ((L₁ ++ ext).take (Module.finrank (ZMod 2) U + s)).length =
      Module.finrank (ZMod 2) U + s := by
    rw [List.length_take]; apply min_eq_left; simp [hL₁_len, hex_len]; omega
  obtain ⟨hbar_s, hdim_s⟩ := hL₁_len ▸ hpref s hs
  refine ⟨fun j hj ↦ hE j (List.mem_of_mem_take (List.mem_toFinset.mp hj)),
    by rw [List.toFinset_card_of_nodup htake_nd, htake_len], ?_⟩
  have hsp := finrank_span_eq_rho_add_finrank_span_vBar T v
    ((L₁ ++ ext).take (Module.finrank (ZMod 2) U + s)).toFinset
  rw [hbar_s, hdim_s] at hsp; omega

/-- Subset attainment for any generated quotient subspace `U` and budget `b ≥ dim U`. -/
theorem thm10_prefix_attains {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (hU : U ∈ genSubspaces T v) {b : ℕ} (hb : Module.finrank (ZMod 2) U ≤ b) :
    ∃ S : Finset (Fin J), S ⊆ eligSet v T U ∧
      S.card =
        Module.finrank (ZMod 2) U + min (targetGain T v U) (b - Module.finrank (ZMod 2) U) ∧
      S.card ≤ b ∧ rho T v S = min (targetGain T v U) (b - Module.finrank (ZMod 2) U) := by
  obtain ⟨L, _, _, _, hpref⟩ := thm10_prefix_witness T v hU
  obtain ⟨hsub, hcard, hrho⟩ :=
    hpref (min (targetGain T v U) (b - Module.finrank (ZMod 2) U)) (min_le_left _ _)
  have hle : min (targetGain T v U) (b - Module.finrank (ZMod 2) U) ≤
      b - Module.finrank (ZMod 2) U := min_le_right _ _
  exact ⟨_, hsub, hcard, by omega, hrho⟩

/-- **Theorem 10 (`thm:qsp`, eq. (13))**: for every source budget $b$,
$\rho_b = \max_{U \in \mathcal{U}} \min\{t(U), (b - \dim U)_+\}$. -/
theorem thm10_qsp {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (b : ℕ) :
    rhoB T v b =
      (genSubspaces T v).sup
        fun U ↦ min (targetGain T v U) (b - Module.finrank (ZMod 2) U) := by
  refine le_antisymm ?_ (Finset.sup_le fun U hU ↦ ?_)
  · obtain ⟨S, hS, hEq⟩ := exists_subset_rho_eq_rhoB T v b
    let U := Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J)))
    have hU : U ∈ genSubspaces T v := (mem_genSubspaces_iff T v U).mpr ⟨S, rfl⟩
    have hSE : S ⊆ eligSet v T U := fun j hj ↦
      (mem_eligSet v T U j).mpr (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
    have ht : rho T v S ≤ targetGain T v U :=
      (rho_mono T v hSE).trans_eq
        (rho_eligSet_eq_targetGain T v (span_vBar_eligSet_eq_of_mem_genSubspaces T v hU))
    have hspan_le := finrank_span_image_le_card v S
    have hsp := finrank_span_eq_rho_add_finrank_span_vBar T v S
    have hbu : rho T v S ≤ b - Module.finrank (ZMod 2) U := by dsimp only [U]; omega
    rw [← hEq]
    exact (le_min ht hbu).trans (Finset.le_sup
      (f := fun U ↦ min (targetGain T v U) (b - Module.finrank (ZMod 2) U)) hU)
  · rcases le_or_gt (Module.finrank (ZMod 2) U) b with hle | hgt
    · obtain ⟨S, _, _, hSb, hrho⟩ := thm10_prefix_attains T v hU hle
      exact hrho ▸ rho_le_rhoB T v hSb
    · rw [Nat.sub_eq_zero_of_le hgt.le, _root_.min_zero]; exact Nat.zero_le _

end Theorem10QSP

section ClosureAndGaussianBounds

/-- One closure expansion step: adjoin $U \sqcup \mathrm{span}\{\bar{v}_j\}$ for all
$U \in \mathcal{C}$ and $j \in [J]$. -/
def closureStep {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    (𝒞 : Finset (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T))) :
    Finset (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :=
  let _ := Classical.decEq (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T))
  𝒞 ∪ 𝒞.biUnion fun U ↦ (Finset.univ : Finset (Fin J)).image
    fun j ↦ U ⊔ Submodule.span (ZMod 2) {vBar T v j}

lemma closureStep_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    (𝒞 : Finset (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T))) :
    closureStep T v 𝒞 =
      let _ := Classical.decEq (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T))
      𝒞 ∪ 𝒞.biUnion fun U ↦ (Finset.univ : Finset (Fin J)).image
        fun j ↦ U ⊔ Submodule.span (ZMod 2) {vBar T v j} := by rfl

@[simp] lemma mem_closureStep {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    (𝒞 : Finset (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)))
    (W : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :
    W ∈ closureStep T v 𝒞 ↔
      W ∈ 𝒞 ∨ ∃ U ∈ 𝒞, ∃ j : Fin J, W = U ⊔ Submodule.span (ZMod 2) {vBar T v j} := by
  classical rw [closureStep_def, Finset.mem_union, Finset.mem_biUnion]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨U, hU, j, hj⟩ ↦ Or.inr ⟨U, hU, j, hj.symm⟩,
    fun h ↦ h.elim Or.inl fun ⟨U, hU, j, hj⟩ ↦ Or.inr ⟨U, hU, j, hj.symm⟩⟩

/-- Iterative closure starting from $\{\bot\}$. -/
def closureIter {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    ℕ → Finset (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T))
  | 0 => {⊥}
  | n + 1 => closureStep T v (closureIter T v n)

lemma closureIter_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) :
    closureIter T v n = match n with
      | 0 => {⊥} | m + 1 => closureStep T v (closureIter T v m) := by cases n <;> rfl

@[simp] lemma closureIter_zero {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : closureIter T v 0 = {⊥} := by rfl

@[simp] lemma closureIter_succ {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) :
    closureIter T v (n + 1) = closureStep T v (closureIter T v n) := by rfl

/-- Bounded-depth closure enumeration over the nuisance quotient. -/
def closureEnum {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    Finset (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :=
  closureIter T v (nuisanceDim T v)

lemma closureEnum_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : closureEnum T v = closureIter T v (nuisanceDim T v) := by rfl

private lemma closureIter_mono {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {m n : ℕ} (hmn : m ≤ n) :
    closureIter T v m ⊆ closureIter T v n := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => intro U hU; rw [closureIter_succ, mem_closureStep]; exact Or.inl (ih hU)

private lemma closureIter_subset_genSubspaces {d k J : ℕ}
    (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2) (n : ℕ) :
    closureIter T v n ⊆ genSubspaces T v := by
  induction n with
  | zero =>
    intro U hU; rw [closureIter_zero, Finset.mem_singleton] at hU
    exact hU ▸ bot_mem_genSubspaces T v
  | succ n ih =>
    intro W hW; rw [closureIter_succ, mem_closureStep] at hW
    rcases hW with hW | ⟨U, hU, j, rfl⟩
    · exact ih hW
    · obtain ⟨S, rfl⟩ := (mem_genSubspaces_iff T v U).mp (ih hU)
      refine (mem_genSubspaces_iff T v _).mpr ⟨insert j S, ?_⟩
      simp only [Finset.coe_insert, Set.image_insert_eq, span_insert_eq_sup]

private lemma span_vBar_list_mem_closureIter {d k J : ℕ}
    (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2) :
    ∀ L : List (Fin J),
      Submodule.span (ZMod 2) (vBar T v '' (L.toFinset : Set (Fin J))) ∈
        closureIter T v L.length
  | [] => by simp
  | j :: L => by
    rw [List.length_cons, closureIter_succ, mem_closureStep]
    refine Or.inr ⟨Submodule.span (ZMod 2) (vBar T v '' (L.toFinset : Set (Fin J))),
      span_vBar_list_mem_closureIter T v L, j, ?_⟩
    simp only [List.toFinset_cons, Finset.coe_insert, Set.image_insert_eq, span_insert_eq_sup]

lemma closureIter_eq_genSubspaces_of_le {d k J : ℕ}
    (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2)
    {n : ℕ} (hn : nuisanceDim T v ≤ n) : closureIter T v n = genSubspaces T v := by
  refine Finset.Subset.antisymm (closureIter_subset_genSubspaces T v n) fun U hU ↦ ?_
  obtain ⟨L, _, _, hlen, hbar⟩ :=
    extend_quot_basis_list T v U (span_vBar_eligSet_eq_of_mem_genSubspaces T v hU)
      (Module.finrank (ZMod 2) U) [] List.nodup_nil (fun _ h ↦ by simp at h) (by simp)
      (by rw [List.toFinset_nil, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
        finrank_bot]; rfl) (by simp)
  have hle : L.length ≤ n := by
    rw [hlen]; exact (finrank_le_nuisanceDim_of_mem_genSubspaces T v hU).trans hn
  exact closureIter_mono T v hle (hbar ▸ span_vBar_list_mem_closureIter T v L)

/-- **Closure enumeration completeness (`app:planner` §M.2)**:
(1) any finite collection containing `⊥` and closed under adjoining `span {vBar T v j}`
contains `genSubspaces T v`;
(2) `closureEnum T v = genSubspaces T v`. -/
theorem thm10_closure_complete {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    (∀ 𝒞 : Finset (Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)),
      ⊥ ∈ 𝒞 → (∀ U ∈ 𝒞, ∀ j : Fin J, U ⊔ Submodule.span (ZMod 2) {vBar T v j} ∈ 𝒞) →
      genSubspaces T v ⊆ 𝒞) ∧
      closureEnum T v = genSubspaces T v := by
  refine ⟨fun 𝒞 hbot hclosed U hU ↦ ?_,
    by rw [closureEnum_def]; exact closureIter_eq_genSubspaces_of_le T v le_rfl⟩
  obtain ⟨S, rfl⟩ := (mem_genSubspaces_iff T v U).mp hU
  clear hU
  induction S using Finset.induction_on with
  | empty => simpa using hbot
  | @insert j S _ ih =>
    simpa only [Finset.coe_insert, Set.image_insert_eq, span_insert_eq_sup] using
      hclosed _ ih j

/-- Number of `u`-dimensional subspaces of an `h`-dimensional $\mathbb{F}_2$-vector space equals
the Gaussian binomial coefficient $\binom{h}{u}_2$. -/
theorem card_subspaces_finrank_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {h : ℕ} (hV : Module.finrank (ZMod 2) V = h) (u : ℕ)
    [DecidablePred fun U : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) U = u] :
    (Finset.univ.filter fun U : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) U = u).card =
      qBinom (2 : ℕ) h u := by
  rw [Submodule.card_finrank_eq, ZMod.card, hV]

/-- `Nat.card` form of `card_subspaces_finrank_eq` without requiring `[Fintype V]`. -/
private theorem natCard_subspaces_finrank_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {h : ℕ} (hV : Module.finrank (ZMod 2) V = h) (u : ℕ) :
    Nat.card {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = u} =
      qBinom (2 : ℕ) h u := by
  rw [Submodule.natCard_finrank_eq, Nat.card_zmod, hV]

/-- Every generated quotient subspace lies inside `quotientSpace T v`, so the number of generated
states is at most $\mathcal{N}_h = \sum_{u=0}^h \binom{h}{u}_2$. -/
theorem card_genSubspaces_le {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    (genSubspaces T v).card ≤
      ∑ u ∈ Finset.range (nuisanceDim T v + 1), qBinom (2 : ℕ) (nuisanceDim T v) u := by
  classical
  let _ : Fintype ((Fin d → ZMod 2) ⧸ rowSpaceT T) := Fintype.ofFinite _
  have hsub : genSubspaces T v ⊆
      (Finset.range (nuisanceDim T v + 1)).biUnion fun u ↦
        Finset.univ.filter fun U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T) ↦
          U ≤ quotientSpace T v ∧ Module.finrank (ZMod 2) U = u := by
    intro U hU; rw [Finset.mem_biUnion]
    exact ⟨Module.finrank (ZMod 2) U,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (finrank_le_nuisanceDim_of_mem_genSubspaces T v hU)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ U,
        le_quotientSpace_of_mem_genSubspaces T v hU, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [Submodule.card_le_and_finrank_eq (quotientSpace T v) u, ZMod.card, finrank_quotientSpace]

private lemma prod_one_sub_inv_pow_ge_from_four (m : ℕ) :
    (7 / 8 : ℝ) + (2⁻¹ : ℝ) ^ (4 + m) ≤
      ∏ j ∈ Finset.range m, (1 - (2⁻¹ : ℝ) ^ (4 + j + 1)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hx_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (4 + m + 1) := by positivity
    have hx_le : (2⁻¹ : ℝ) ^ (4 + m + 1) ≤ (1 / 32 : ℝ) :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num : (2⁻¹ : ℝ) ≤ 1)
        (by omega : 5 ≤ 4 + m + 1)).trans (by norm_num)
    have hprev : (2⁻¹ : ℝ) ^ (4 + m) = 2 * (2⁻¹ : ℝ) ^ (4 + m + 1) := by rw [pow_succ']; ring
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - (2⁻¹ : ℝ) ^ (4 + m + 1))
    have hdiff : 0 ≤ (2⁻¹ : ℝ) ^ (4 + m + 1) * (1 / 8 - 2 * (2⁻¹ : ℝ) ^ (4 + m + 1)) :=
      mul_nonneg hx_pos.le (by linarith)
    rw [show 4 + (m + 1) = 4 + m + 1 by omega]; rw [hprev] at hmul; linarith

private lemma prod_one_sub_inv_pow_ge_quarter (u : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range u, (1 - (2⁻¹ : ℝ) ^ (j + 1)) := by
  rcases lt_or_ge u 4 with hu | hu
  · interval_cases u <;> simp [Finset.prod_range_succ] <;> norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [Finset.prod_range_add]
    have hhead : ∏ j ∈ Finset.range 4, (1 - (2⁻¹ : ℝ) ^ (j + 1)) = 315 / 1024 := by
      simp [Finset.prod_range_succ]; norm_num
    have htail : (7 / 8 : ℝ) ≤ ∏ j ∈ Finset.range m, (1 - (2⁻¹ : ℝ) ^ (4 + j + 1)) := by
      have h1 := prod_one_sub_inv_pow_ge_from_four m
      have h2 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (4 + m) := by positivity
      linarith
    rw [hhead]; nlinarith

/-- Binary Gaussian binomial upper bound (`app:planner` §M.2):
$\binom{h}{u}_2 \le 4 \cdot 2^{u(h-u)} \le 2^{h^2/4 + 2}$. -/
theorem qBinom_two_le_four_mul (h u : ℕ) :
    (qBinom (2 : ℕ) h u : ℝ) ≤ 4 * (2 : ℝ) ^ (u * (h - u)) ∧
      4 * (2 : ℝ) ^ (u * (h - u)) ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 4 + 2) := by
  have h1 : (qBinom (2 : ℕ) h u : ℝ) ≤ 4 * (2 : ℝ) ^ (u * (h - u)) := by
    norm_num
    rcases le_or_gt u h with huh | hhu
    · rw [qBinom_eq_pow_mul_prod_div_prod (by norm_num : (1 : ℝ) < 2) huh]
      have hnum : ∏ j ∈ Finset.range u, (1 - (2 : ℝ)⁻¹ ^ (h - j)) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
        · have : (2 : ℝ)⁻¹ ^ (h - j) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
        · have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (h - j) := by positivity
          linarith
      have hden_ge := prod_one_sub_inv_pow_ge_quarter u
      have hden_pos : 0 < ∏ j ∈ Finset.range u, (1 - (2 : ℝ)⁻¹ ^ (j + 1)) := by linarith
      rw [div_le_iff₀ hden_pos]
      calc (2 : ℝ) ^ (u * (h - u)) * ∏ j ∈ Finset.range u, (1 - (2 : ℝ)⁻¹ ^ (h - j))
          ≤ (2 : ℝ) ^ (u * (h - u)) * 1 := mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = 4 * (2 : ℝ) ^ (u * (h - u)) * (1 / 4) := by ring
        _ ≤ 4 * (2 : ℝ) ^ (u * (h - u)) * ∏ j ∈ Finset.range u, (1 - (2 : ℝ)⁻¹ ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    · rw [qBinom_eq_zero_of_lt (2 : ℝ) hhu]; positivity
  have h2 : 4 * (2 : ℝ) ^ (u * (h - u)) ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 4 + 2) := by
    have hnat : 4 * (u * (h - u)) ≤ h ^ 2 := by
      rcases le_or_gt u h with huh | hhu
      · zify [huh]; nlinarith [sq_nonneg ((h : ℤ) - 2 * u)]
      · rw [Nat.sub_eq_zero_of_le hhu.le]; omega
    have hexp : ((u * (h - u) : ℕ) : ℝ) + 2 ≤ (h : ℝ) ^ 2 / 4 + 2 := by
      have hreal : (4 : ℝ) * ((u * (h - u) : ℕ) : ℝ) ≤ (h : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    calc 4 * (2 : ℝ) ^ (u * (h - u))
        = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((u * (h - u) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; norm_num
      _ = (2 : ℝ) ^ (((u * (h - u) : ℕ) : ℝ) + 2) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm]
      _ ≤ (2 : ℝ) ^ ((h : ℝ) ^ 2 / 4 + 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  exact ⟨h1, h2⟩

/-- Total subspace count bound (`eq:Nh`, `app:planner` §M.2):
$\mathcal{N}_h = \sum_{u=0}^h \binom{h}{u}_2 \le (h + 1)\, 2^{h^2/4 + 2}$. -/
theorem Nh_le (h : ℕ) :
    ∑ u ∈ Finset.range (h + 1), (qBinom (2 : ℕ) h u : ℝ) ≤
      ((h : ℝ) + 1) * (2 : ℝ) ^ ((h : ℝ) ^ 2 / 4 + 2) := by
  calc ∑ u ∈ Finset.range (h + 1), (qBinom (2 : ℕ) h u : ℝ)
      ≤ ∑ _u ∈ Finset.range (h + 1), (2 : ℝ) ^ ((h : ℝ) ^ 2 / 4 + 2) :=
        Finset.sum_le_sum fun u _ ↦
          (qBinom_two_le_four_mul h u).1.trans (qBinom_two_le_four_mul h u).2
    _ = ((h : ℝ) + 1) * (2 : ℝ) ^ ((h : ℝ) ^ 2 / 4 + 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl

theorem card_genSubspaces_le_Nh_bound {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    ((genSubspaces T v).card : ℝ) ≤
      ((nuisanceDim T v : ℝ) + 1) * (2 : ℝ) ^ ((nuisanceDim T v : ℝ) ^ 2 / 4 + 2) := by
  have h1 : ((genSubspaces T v).card : ℝ) ≤
      ∑ u ∈ Finset.range (nuisanceDim T v + 1), (qBinom (2 : ℕ) (nuisanceDim T v) u : ℝ) := by
    have hnat : ((genSubspaces T v).card : ℝ) ≤
        ∑ u ∈ Finset.range (nuisanceDim T v + 1),
          ((qBinom (2 : ℕ) (nuisanceDim T v) u : ℕ) : ℝ) := by
      exact_mod_cast card_genSubspaces_le T v
    refine hnat.trans_eq (Finset.sum_congr rfl fun u _ ↦ ?_)
    simpa using qBinom_natCast (R := ℝ) 2 (nuisanceDim T v) u
  exact h1.trans (Nh_le (nuisanceDim T v))

end ClosureAndGaussianBounds

section Certificates

/-- Checkable proof object exported by the QSP planner (`app:planner` §M.3). -/
structure QSPCertificate (d k J : ℕ) where
  /-- Reported nuisance quotient dimension $h = \dim(\mathcal{V}/\mathcal{T})$. -/
  quotDim : ℕ
  /-- Witness linear quotient map $\mathbb{F}_2^d \to \mathbb{F}_2^h$ killing $\mathcal{T}$. -/
  quotMap : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin quotDim → ZMod 2)
  /-- Quotient images $\bar{v}_j \in \mathbb{F}_2^h$ of source rows $v_j$. -/
  qImages : Fin J → (Fin quotDim → ZMod 2)
  /-- Enumerated finite set of generated subspaces $U \le \mathbb{F}_2^h$. -/
  states : Finset (Submodule (ZMod 2) (Fin quotDim → ZMod 2))
  /-- Reported eligible-source set $\mathcal{E}(U) = \{j : \bar{v}_j \in U\}$. -/
  elig : Submodule (ZMod 2) (Fin quotDim → ZMod 2) → Finset (Fin J)
  /-- Reported dimension $\dim U$ for each state $U$. -/
  quotRank : Submodule (ZMod 2) (Fin quotDim → ZMod 2) → ℕ
  /-- Reported rank $\mathrm{rank}\{v_j : j \in \mathcal{E}(U)\}$ for each state $U$. -/
  origRank : Submodule (ZMod 2) (Fin quotDim → ZMod 2) → ℕ
  /-- Witness prefix basis of eligible sources achieving $\rho(S) = s$ for $s \le t(U)$. -/
  achievingBasis : Submodule (ZMod 2) (Fin quotDim → ZMod 2) → List (Fin J)
  /-- Reported profile $\hat{\rho}_b$ as a function of call budget $b$. -/
  profile : ℕ → ℕ
  /-- Witness source subset $S_b$ of size $\le b$ attaining $\hat{\rho}_b$. -/
  chosenSubset : ℕ → Finset (Fin J)

/-- Independent verifier predicate checking conditions (i)–(vi) of Appendix M.3 (`app:planner`). -/
def IsValidQSPCertificate {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (c : QSPCertificate d k J) : Prop :=
  (c.quotDim = nuisanceDim T v ∧
    rowSpaceT T ≤ LinearMap.ker c.quotMap ∧
    Module.finrank (ZMod 2) (Submodule.map c.quotMap (jointSpace T v)) = nuisanceDim T v ∧
    ∀ j : Fin J, c.qImages j = c.quotMap (v j)) ∧
  ((⊥ : Submodule (ZMod 2) (Fin c.quotDim → ZMod 2)) ∈ c.states ∧
    ∀ U ∈ c.states, ∀ j : Fin J, U ⊔ Submodule.span (ZMod 2) {c.qImages j} ∈ c.states) ∧
  (∀ U ∈ c.states, Submodule.span (ZMod 2) (c.qImages '' (c.elig U : Set (Fin J))) = U) ∧
  (∀ U ∈ c.states,
    (∀ j : Fin J, j ∈ c.elig U ↔ c.qImages j ∈ U) ∧
    c.quotRank U = Module.finrank (ZMod 2) U ∧
    c.origRank U = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (v '' (c.elig U : Set (Fin J))))) ∧
  (∀ U ∈ c.states,
    (c.achievingBasis U).Nodup ∧
    (∀ j ∈ c.achievingBasis U, j ∈ c.elig U) ∧
    (c.achievingBasis U).length = c.origRank U ∧
    ∀ s ≤ c.origRank U - c.quotRank U,
      let S := ((c.achievingBasis U).take (c.quotRank U + s)).toFinset
      S.card = c.quotRank U + s ∧ rho T v S = s) ∧
  (∀ b : ℕ,
    c.profile b = c.states.sup (fun U ↦ min (c.origRank U - c.quotRank U) (b - c.quotRank U)) ∧
    (c.chosenSubset b).card ≤ b ∧ rho T v (c.chosenSubset b) = c.profile b)

lemma isValidQSPCertificate_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (c : QSPCertificate d k J) :
    IsValidQSPCertificate T v c ↔
      (c.quotDim = nuisanceDim T v ∧
        rowSpaceT T ≤ LinearMap.ker c.quotMap ∧
        Module.finrank (ZMod 2) (Submodule.map c.quotMap (jointSpace T v)) = nuisanceDim T v ∧
        ∀ j : Fin J, c.qImages j = c.quotMap (v j)) ∧
      ((⊥ : Submodule (ZMod 2) (Fin c.quotDim → ZMod 2)) ∈ c.states ∧
        ∀ U ∈ c.states, ∀ j : Fin J, U ⊔ Submodule.span (ZMod 2) {c.qImages j} ∈ c.states) ∧
      (∀ U ∈ c.states, Submodule.span (ZMod 2) (c.qImages '' (c.elig U : Set (Fin J))) = U) ∧
      (∀ U ∈ c.states,
        (∀ j : Fin J, j ∈ c.elig U ↔ c.qImages j ∈ U) ∧
        c.quotRank U = Module.finrank (ZMod 2) U ∧
        c.origRank U = Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (v '' (c.elig U : Set (Fin J))))) ∧
      (∀ U ∈ c.states,
        (c.achievingBasis U).Nodup ∧
        (∀ j ∈ c.achievingBasis U, j ∈ c.elig U) ∧
        (c.achievingBasis U).length = c.origRank U ∧
        ∀ s ≤ c.origRank U - c.quotRank U,
          let S := ((c.achievingBasis U).take (c.quotRank U + s)).toFinset
          S.card = c.quotRank U + s ∧ rho T v S = s) ∧
      (∀ b : ℕ,
        c.profile b = c.states.sup
          (fun U ↦ min (c.origRank U - c.quotRank U) (b - c.quotRank U)) ∧
        (c.chosenSubset b).card ≤ b ∧ rho T v (c.chosenSubset b) = c.profile b) := by rfl

private def pushSub {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    (e : quotientSpace T v ≃ₗ[ZMod 2] V')
    (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) : Submodule (ZMod 2) V' :=
  Submodule.map e.toLinearMap (U.comap (quotientSpace T v).subtype)

private def pullSub {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    (e : quotientSpace T v ≃ₗ[ZMod 2] V') (U' : Submodule (ZMod 2) V') :
    Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T) :=
  Submodule.map (quotientSpace T v).subtype (U'.comap e.toLinearMap)

private lemma pullSub_le {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    (e : quotientSpace T v ≃ₗ[ZMod 2] V') (U' : Submodule (ZMod 2) V') :
    pullSub e U' ≤ quotientSpace T v := by rintro x ⟨⟨y, hyQ⟩, _, rfl⟩; exact hyQ

private lemma pullSub_pushSub {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    (e : quotientSpace T v ≃ₗ[ZMod 2] V')
    {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)} (hU : U ≤ quotientSpace T v) :
    pullSub e (pushSub e U) = U := by
  ext x; constructor
  · rintro ⟨⟨y, hyQ⟩, ⟨⟨z, hzQ⟩, hzU, hzy⟩, rfl⟩
    have hzy' : z = y := congrArg Subtype.val (e.injective hzy)
    exact hzy' ▸ hzU
  · intro hx; exact ⟨⟨x, hU hx⟩, ⟨⟨x, hU hx⟩, hx, rfl⟩, rfl⟩

private lemma pushSub_pullSub {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    (e : quotientSpace T v ≃ₗ[ZMod 2] V') (U' : Submodule (ZMod 2) V') :
    pushSub e (pullSub e U') = U' := by
  ext y; obtain ⟨⟨x, hxQ⟩, rfl⟩ := e.surjective y; constructor
  · rintro ⟨⟨z, hzQ⟩, ⟨⟨w, hwQ⟩, hw, hwz⟩, hze⟩
    have hzx : (⟨z, hzQ⟩ : quotientSpace T v) = ⟨x, hxQ⟩ := e.injective hze
    have hwz' : (⟨w, hwQ⟩ : quotientSpace T v) = ⟨z, hzQ⟩ := Subtype.ext hwz
    simpa [← hzx, ← hwz'] using hw
  · intro hy; exact ⟨⟨x, hxQ⟩, ⟨⟨x, hxQ⟩, hy, rfl⟩, rfl⟩

private lemma finrank_pushSub {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    (e : quotientSpace T v ≃ₗ[ZMod 2] V')
    {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)} (hU : U ≤ quotientSpace T v) :
    Module.finrank (ZMod 2) (pushSub e U) = Module.finrank (ZMod 2) U := by
  rw [pushSub, LinearEquiv.finrank_map_eq, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, inf_eq_right.mpr hU]

private lemma mem_pushSub_iff {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    (e : quotientSpace T v ≃ₗ[ZMod 2] V') (qImg : Fin J → V')
    (he : ∀ j, e ⟨vBar T v j, mem_quotientSpace_vBar T v j⟩ = qImg j)
    {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (_hU : U ≤ quotientSpace T v) (j : Fin J) : qImg j ∈ pushSub e U ↔ vBar T v j ∈ U := by
  constructor
  · rintro ⟨⟨x, hxQ⟩, hxU, hxe⟩
    have hxj : x = vBar T v j := congrArg Subtype.val (e.injective (hxe.trans (he j).symm))
    exact hxj ▸ hxU
  · intro hj; exact ⟨⟨vBar T v j, mem_quotientSpace_vBar T v j⟩, hj, he j⟩

private lemma pushSub_span {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    (e : quotientSpace T v ≃ₗ[ZMod 2] V') (qImg : Fin J → V')
    (he : ∀ j, e ⟨vBar T v j, mem_quotientSpace_vBar T v j⟩ = qImg j) (S : Finset (Fin J)) :
    pushSub e (Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J)))) =
      Submodule.span (ZMod 2) (qImg '' (S : Set (Fin J))) := by
  have hle := le_quotientSpace_of_mem_genSubspaces T v ((mem_genSubspaces_iff T v _).mpr ⟨S, rfl⟩)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨x, hxQ⟩, hxU, rfl⟩
    have hsub : Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J))) ≤
        pullSub e (Submodule.span (ZMod 2) (qImg '' (S : Set (Fin J)))) := by
      rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
      refine ⟨⟨vBar T v j, mem_quotientSpace_vBar T v j⟩, ?_, rfl⟩
      change e ⟨vBar T v j, mem_quotientSpace_vBar T v j⟩ ∈
        Submodule.span (ZMod 2) (qImg '' (S : Set (Fin J)))
      rw [he j]; exact Submodule.subset_span ⟨j, hj, rfl⟩
    obtain ⟨⟨z, hzQ⟩, hz, hzx⟩ := hsub hxU
    rw [show (⟨x, hxQ⟩ : quotientSpace T v) = ⟨z, hzQ⟩ from Subtype.ext hzx.symm]; exact hz
  · rintro _ ⟨j, hj, rfl⟩
    exact (mem_pushSub_iff e qImg he hle j).mpr (Submodule.subset_span ⟨j, hj, rfl⟩)

private lemma pullSub_span {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {V' : Type*} [AddCommGroup V'] [Module (ZMod 2) V']
    (e : quotientSpace T v ≃ₗ[ZMod 2] V') (qImg : Fin J → V')
    (he : ∀ j, e ⟨vBar T v j, mem_quotientSpace_vBar T v j⟩ = qImg j) (S : Finset (Fin J)) :
    pullSub e (Submodule.span (ZMod 2) (qImg '' (S : Set (Fin J)))) =
      Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J))) := by
  rw [← pushSub_span e qImg he S]
  exact pullSub_pushSub e
    (le_quotientSpace_of_mem_genSubspaces T v ((mem_genSubspaces_iff T v _).mpr ⟨S, rfl⟩))

private noncomputable def certQuotEquiv {d k J : ℕ}
    {T : Matrix (Fin k) (Fin d) (ZMod 2)} {v : Fin J → Fin d → ZMod 2}
    {c : QSPCertificate d k J} (hval : IsValidQSPCertificate T v c) :
    quotientSpace T v ≃ₗ[ZMod 2] (Fin c.quotDim → ZMod 2) := by
  have hi := ((isValidQSPCertificate_def T v c).mp hval).1
  let φ : ((Fin d → ZMod 2) ⧸ rowSpaceT T) →ₗ[ZMod 2] (Fin c.quotDim → ZMod 2) :=
    (rowSpaceT T).liftQ c.quotMap hi.2.1
  let φQ := φ.domRestrict (quotientSpace T v)
  have hrange_eq : LinearMap.range φQ = Submodule.map c.quotMap (jointSpace T v) := by
    rw [LinearMap.range_domRestrict, quotientSpace_def, ← Submodule.map_comp]; rfl
  have hrange_top : LinearMap.range φQ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrange_eq, hi.2.2.1, Module.finrank_fin_fun, hi.1])
  have hker_bot : LinearMap.ker φQ = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φQ
    rw [hrange_top, finrank_top, Module.finrank_fin_fun, finrank_quotientSpace] at hrn
    have hcd : c.quotDim = nuisanceDim T v := hi.1
    exact Submodule.finrank_eq_zero.mp (by omega)
  exact LinearEquiv.ofBijective φQ
    ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩

private lemma certQuotEquiv_apply {d k J : ℕ}
    {T : Matrix (Fin k) (Fin d) (ZMod 2)} {v : Fin J → Fin d → ZMod 2}
    {c : QSPCertificate d k J} (hval : IsValidQSPCertificate T v c) (j : Fin J) :
    certQuotEquiv hval ⟨vBar T v j, mem_quotientSpace_vBar T v j⟩ = c.qImages j := by
  have hi := ((isValidQSPCertificate_def T v c).mp hval).1
  change (rowSpaceT T).liftQ c.quotMap hi.2.1 ((rowSpaceT T).mkQ (v j)) = c.qImages j
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply, hi.2.2.2 j]

/-- **Soundness of checkable QSP proof objects (`app:planner` §M.3)**:
any valid certificate reports the exact profile `rhoB T v` everywhere, and its state set has the
same cardinality as `genSubspaces T v`. -/
theorem thm10_certificate_sound {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    {v : Fin J → Fin d → ZMod 2} {c : QSPCertificate d k J}
    (hval : IsValidQSPCertificate T v c) :
    (∀ b : ℕ, c.profile b = rhoB T v b) ∧ c.states.card = (genSubspaces T v).card := by
  classical
  let e := certQuotEquiv hval
  have he : ∀ j, e ⟨vBar T v j, mem_quotientSpace_vBar T v j⟩ = c.qImages j :=
    certQuotEquiv_apply hval
  have hmem_states {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
      (hU : U ∈ genSubspaces T v) : pushSub e U ∈ c.states := by
    obtain ⟨S, rfl⟩ := (mem_genSubspaces_iff T v U).mp hU
    rw [pushSub_span e c.qImages he S]; clear hU
    induction S using Finset.induction_on with
    | empty => simpa using hval.2.1.1
    | @insert j S _ ih =>
      simpa only [Finset.coe_insert, Set.image_insert_eq, span_insert_eq_sup] using
        hval.2.1.2 _ ih j
  have hprof : ∀ b : ℕ, c.profile b = rhoB T v b := fun b ↦ by
    refine le_antisymm ?_ ?_
    · have hvi := hval.2.2.2.2.2 b; exact hvi.2.2 ▸ rho_le_rhoB T v hvi.2.1
    · rw [thm10_qsp]
      refine Finset.sup_le fun U hU ↦ ?_
      have hU' := hmem_states hU
      have hU_le := le_quotientSpace_of_mem_genSubspaces T v hU
      have hdim_eq := finrank_pushSub e hU_le
      have helig_eq : c.elig (pushSub e U) = eligSet v T U := Finset.ext fun j ↦ by
        rw [(hval.2.2.2.1 _ hU').1 j, mem_eligSet, mem_pushSub_iff e c.qImages he hU_le j]
      have hiv := hval.2.2.2.1 _ hU'
      have hgain_eq : c.origRank (pushSub e U) - c.quotRank (pushSub e U) = targetGain T v U := by
        rw [hiv.2.1, hiv.2.2, helig_eq, hdim_eq, targetGain_def]
      rw [← hdim_eq, ← hiv.2.1, ← hgain_eq, (hval.2.2.2.2.2 b).1]
      exact Finset.le_sup
        (f := fun U' ↦ min (c.origRank U' - c.quotRank U') (b - c.quotRank U')) hU'
  refine ⟨hprof, Finset.card_bij (fun U' _ ↦ pullSub e U') ?_ ?_ ?_⟩
  · intro U' hU'
    refine (mem_genSubspaces_iff T v _).mpr ⟨c.elig U', ?_⟩
    rw [← pullSub_span e c.qImages he (c.elig U'), hval.2.2.1 U' hU']
  · intro U₁ _ U₂ _ heq; rw [← pushSub_pullSub e U₁, ← pushSub_pullSub e U₂, heq]
  · intro U hU
    exact ⟨pushSub e U, hmem_states hU,
      pullSub_pushSub e (le_quotientSpace_of_mem_genSubspaces T v hU)⟩

/-- Non-vacuity witness: every `(T, v)` admits a valid `QSPCertificate`. -/
theorem exists_valid_qspCertificate {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    ∃ c : QSPCertificate d k J, IsValidQSPCertificate T v c := by
  classical
  let Q := quotientSpace T v
  have hQ_dim : Module.finrank (ZMod 2) Q =
      Module.finrank (ZMod 2) (Fin (nuisanceDim T v) → ZMod 2) := by
    rw [finrank_quotientSpace, Module.finrank_fin_fun]
  let e : Q ≃ₗ[ZMod 2] (Fin (nuisanceDim T v) → ZMod 2) := LinearEquiv.ofFinrankEq Q _ hQ_dim
  obtain ⟨C, hQC⟩ := Submodule.exists_isCompl Q
  let proj := Submodule.projectionOnto Q C hQC
  let qMap : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin (nuisanceDim T v) → ZMod 2) :=
    (e.toLinearMap.comp proj).comp (rowSpaceT T).mkQ
  let qImg : Fin J → (Fin (nuisanceDim T v) → ZMod 2) := fun j ↦ qMap (v j)
  have he : ∀ j, e ⟨vBar T v j, mem_quotientSpace_vBar T v j⟩ = qImg j := fun j ↦ by
    change _ = e (proj (vBar T v j))
    rw [Submodule.projectionOnto_apply_of_mem_left hQC (mem_quotientSpace_vBar T v j)]
  let states := (genSubspaces T v).image (pushSub e)
  have hmem_pull {U' : Submodule (ZMod 2) (Fin (nuisanceDim T v) → ZMod 2)}
      (hU' : U' ∈ states) : pullSub e U' ∈ genSubspaces T v ∧ pushSub e (pullSub e U') = U' := by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hU'
    have hround := pullSub_pushSub e (le_quotientSpace_of_mem_genSubspaces T v hU)
    refine ⟨?_, ?_⟩ <;> [rw [hround]; rw [hround]]
    exact hU
  let eligFn : Submodule (ZMod 2) (Fin (nuisanceDim T v) → ZMod 2) → Finset (Fin J) :=
    fun U' ↦ Finset.univ.filter fun j ↦ qImg j ∈ U'
  have helig_eq {U' : Submodule (ZMod 2) (Fin (nuisanceDim T v) → ZMod 2)}
      (hU' : U' ∈ states) : eligFn U' = eligSet v T (pullSub e U') := by
    have hround := (hmem_pull hU').2
    ext j; simp only [eligFn, Finset.mem_filter, Finset.mem_univ, true_and, mem_eligSet]
    rw [← mem_pushSub_iff e qImg he (pullSub_le e U') j, hround]
  have hdim_eq {U' : Submodule (ZMod 2) (Fin (nuisanceDim T v) → ZMod 2)}
      (hU' : U' ∈ states) :
      Module.finrank (ZMod 2) (pullSub e U') = Module.finrank (ZMod 2) U' := by
    have hfd := (finrank_pushSub e (pullSub_le e U')).symm
    rwa [(hmem_pull hU').2] at hfd
  let basisFn : Submodule (ZMod 2) (Fin (nuisanceDim T v) → ZMod 2) → List (Fin J) :=
    fun U' ↦ if hU' : U' ∈ states then
      Classical.choose (thm10_prefix_witness T v (hmem_pull hU').1) else []
  let chosenFn : ℕ → Finset (Fin J) := fun b ↦
    Classical.choose (exists_subset_rho_eq_rhoB T v b)
  let cert : QSPCertificate d k J :=
    ⟨nuisanceDim T v, qMap, qImg, states, eligFn,
     fun U' ↦ Module.finrank (ZMod 2) U',
     fun U' ↦ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (eligFn U' : Set (Fin J)))),
     basisFn, rhoB T v, chosenFn⟩
  refine ⟨cert, ⟨rfl, ?_, ?_, fun _ ↦ rfl⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [LinearMap.mem_ker]; change e (proj ((rowSpaceT T).mkQ x)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (rowSpaceT T)).mpr hx, map_zero,
      map_zero]
  · have hmap : Submodule.map qMap (jointSpace T v) = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
      obtain ⟨⟨x, hxQ⟩, rfl⟩ := e.surjective y; obtain ⟨w, hw, rfl⟩ := hxQ
      refine ⟨w, hw, ?_⟩; change e (proj ((rowSpaceT T).mkQ w)) = _
      rw [Submodule.projectionOnto_apply_of_mem_left hQC (Submodule.mem_map_of_mem hw)]
    rw [hmap, finrank_top, Module.finrank_fin_fun]
  · refine Finset.mem_image.mpr ⟨⊥, bot_mem_genSubspaces T v, ?_⟩; ext y; simp [pushSub]
  · intro U' hU' j
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hU'
    obtain ⟨S, rfl⟩ := (mem_genSubspaces_iff T v U).mp hU
    refine Finset.mem_image.mpr ⟨Submodule.span (ZMod 2) (vBar T v '' ((insert j S : Finset _) :
        Set (Fin J))), (mem_genSubspaces_iff T v _).mpr ⟨insert j S, rfl⟩, ?_⟩
    change pushSub e _ = pushSub e _ ⊔ Submodule.span (ZMod 2) {qImg j}
    rw [pushSub_span e qImg he S, pushSub_span e qImg he (insert j S)]
    simp only [Finset.coe_insert, Set.image_insert_eq, span_insert_eq_sup]
  · intro U' hU'
    obtain ⟨hmem, hround⟩ := hmem_pull hU'
    have hsp := span_vBar_eligSet_eq_of_mem_genSubspaces T v hmem
    rw [← helig_eq hU'] at hsp
    calc Submodule.span (ZMod 2) (qImg '' (eligFn U' : Set (Fin J)))
        = pushSub e (Submodule.span (ZMod 2) (vBar T v '' (eligFn U' : Set (Fin J)))) :=
          (pushSub_span e qImg he (eligFn U')).symm
      _ = pushSub e (pullSub e U') := by rw [hsp]
      _ = U' := hround
  · intro U' _; exact ⟨fun j ↦ by dsimp only [cert, eligFn]; simp, rfl, rfl⟩
  · intro U' hU'
    obtain ⟨hmem, _⟩ := hmem_pull hU'
    have hs := Classical.choose_spec (thm10_prefix_witness T v hmem)
    have hgain : targetGain T v (pullSub e U') =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (eligFn U' : Set (Fin J)))) -
          Module.finrank (ZMod 2) U' := by rw [targetGain_def, helig_eq hU', hdim_eq hU']
    have hbas : cert.achievingBasis U' =
        Classical.choose (thm10_prefix_witness T v hmem) := by
      dsimp only [cert, basisFn]; exact dite_eq_left hU'
    rw [hbas]
    refine ⟨hs.1, fun j hj ↦ ?_, ?_, fun s hss ↦ ?_⟩
    · dsimp only [cert]; rw [helig_eq hU']; exact hs.2.1 j hj
    · have hle := finrank_le_finrank_span_eligSet T v
        (span_vBar_eligSet_eq_of_mem_genSubspaces T v hmem)
      dsimp only [cert]
      rw [hs.2.2.1, targetGain_def, Nat.add_sub_cancel' hle, ← helig_eq hU']
    · dsimp only [cert] at hss ⊢
      obtain ⟨_, hcard, hrho⟩ := hs.2.2.2 s (hgain ▸ hss)
      change (List.take (Module.finrank (ZMod 2) U' + s) _).toFinset.card =
          Module.finrank (ZMod 2) U' + s ∧ _
      rw [← hdim_eq hU']; exact ⟨hcard, hrho⟩
  · intro b
    have hch := Classical.choose_spec (exists_subset_rho_eq_rhoB T v b)
    refine ⟨?_, hch.1, hch.2⟩
    change rhoB T v b = states.sup
      fun U' ↦ min (cert.origRank U' - cert.quotRank U') (b - cert.quotRank U')
    rw [thm10_qsp]
    refine le_antisymm (Finset.sup_le fun U hU ↦ ?_) (Finset.sup_le fun U' hU' ↦ ?_)
    · have hU' : pushSub e U ∈ states := Finset.mem_image.mpr ⟨U, hU, rfl⟩
      have hpull := pullSub_pushSub e (le_quotientSpace_of_mem_genSubspaces T v hU)
      have hd := hdim_eq hU'; have heq := helig_eq hU'; rw [hpull] at hd heq
      have hval_eq : cert.origRank (pushSub e U) - cert.quotRank (pushSub e U) =
          targetGain T v U := by dsimp only [cert]; rw [heq, ← hd, targetGain_def]
      have hq_eq : cert.quotRank (pushSub e U) = Module.finrank (ZMod 2) U := hd.symm
      rw [← hval_eq, ← hq_eq]
      exact Finset.le_sup (f := fun U' ↦
        min (cert.origRank U' - cert.quotRank U') (b - cert.quotRank U')) hU'
    · obtain ⟨hmem, _⟩ := hmem_pull hU'
      have hval_eq : cert.origRank U' - cert.quotRank U' = targetGain T v (pullSub e U') := by
        dsimp only [cert]; rw [helig_eq hU', ← hdim_eq hU', targetGain_def]
      dsimp only [cert] at hval_eq ⊢
      rw [hval_eq, ← hdim_eq hU']
      exact Finset.le_sup (f := fun U ↦ min (targetGain T v U) (b - Module.finrank (ZMod 2) U))
        hmem

end Certificates

section Corollary11QSP

/-- Minimal nuisance dimension $u(\kappa) = \min \{\dim U : U \in \mathcal{U},\, t(U) \ge \kappa\}$
among generated quotient subspaces achieving at least target gain $\kappa$ (defaults to `0` when
infeasible, i.e., $\rho_J < \kappa$). -/
def nuisanceCost {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (κ : ℕ) : ℕ :=
  sInf {u : ℕ | ∃ U ∈ genSubspaces T v, κ ≤ targetGain T v U ∧ Module.finrank (ZMod 2) U = u}

lemma nuisanceCost_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (κ : ℕ) :
    nuisanceCost T v κ =
      sInf {u : ℕ | ∃ U ∈ genSubspaces T v, κ ≤ targetGain T v U ∧ Module.finrank (ZMod 2) U = u} :=
  by rfl

/-- Extended hard cap $b_n \in \mathbb{N} \cup \{\infty\}$ (`cor:waste`):
$b_n = \kappa + u(\kappa)$ when feasible ($\rho_J \ge \kappa$), and $\infty$ when
$\rho_J < \kappa$. -/
def qspHardCap {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (κ : ℕ) : WithTop ℕ :=
  if κ ≤ rhoB T v J then ((κ + nuisanceCost T v κ : ℕ) : WithTop ℕ) else ⊤

lemma qspHardCap_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (κ : ℕ) :
    qspHardCap T v κ =
      if κ ≤ rhoB T v J then ((κ + nuisanceCost T v κ : ℕ) : WithTop ℕ) else ⊤ := by rfl

lemma exists_genSubspace_targetGain_ge_iff {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (κ : ℕ) :
    (∃ U ∈ genSubspaces T v, κ ≤ targetGain T v U) ↔ κ ≤ rhoB T v J := by
  constructor
  · rintro ⟨U, hU, hκ⟩
    have hrho := rho_eligSet_eq_targetGain T v (span_vBar_eligSet_eq_of_mem_genSubspaces T v hU)
    have hcard : (eligSet v T U).card ≤ J := by simpa using Finset.card_le_univ (eligSet v T U)
    exact hκ.trans (hrho ▸ rho_le_rhoB T v hcard)
  · intro hfeas; rw [thm10_qsp] at hfeas
    obtain ⟨U, hU, hEq⟩ := Finset.exists_mem_eq_sup (genSubspaces T v)
      ⟨⊥, bot_mem_genSubspaces T v⟩
      (fun U ↦ min (targetGain T v U) (J - Module.finrank (ZMod 2) U))
    rw [hEq] at hfeas; exact ⟨U, hU, hfeas.trans (min_le_left _ _)⟩

lemma exists_genSubspace_nuisanceCost {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {κ : ℕ} (hfeas : κ ≤ rhoB T v J) :
    ∃ U ∈ genSubspaces T v, κ ≤ targetGain T v U ∧
      Module.finrank (ZMod 2) U = nuisanceCost T v κ := by
  obtain ⟨U, hU, hκ⟩ := (exists_genSubspace_targetGain_ge_iff T v κ).mpr hfeas
  have hmem : nuisanceCost T v κ ∈ {u : ℕ | ∃ U ∈ genSubspaces T v,
      κ ≤ targetGain T v U ∧ Module.finrank (ZMod 2) U = u} := by
    rw [nuisanceCost_def]
    exact Nat.sInf_mem ⟨Module.finrank (ZMod 2) U, U, hU, hκ, rfl⟩
  obtain ⟨U', hU', hκ', hdim'⟩ := hmem
  exact ⟨U', hU', hκ', hdim'⟩

lemma nuisanceCost_le_of_mem {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {κ : ℕ}
    {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)}
    (hU : U ∈ genSubspaces T v) (hκ : κ ≤ targetGain T v U) :
    nuisanceCost T v κ ≤ Module.finrank (ZMod 2) U :=
  Nat.sInf_le ⟨U, hU, hκ, rfl⟩

lemma nuisanceCost_le_nuisanceDim {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (κ : ℕ) : nuisanceCost T v κ ≤ nuisanceDim T v := by
  by_cases hfeas : κ ≤ rhoB T v J
  · obtain ⟨U, hU, _, hdim⟩ := exists_genSubspace_nuisanceCost T v hfeas
    exact hdim ▸ finrank_le_nuisanceDim_of_mem_genSubspaces T v hU
  · have hemp : {u : ℕ | ∃ U ∈ genSubspaces T v,
        κ ≤ targetGain T v U ∧ Module.finrank (ZMod 2) U = u} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨U, hU, hκ, _⟩
      exact hfeas ((exists_genSubspace_targetGain_ge_iff T v κ).mp ⟨U, hU, hκ⟩)
    rw [nuisanceCost_def, hemp, Nat.sInf_empty]; exact Nat.zero_le _

/-- **Corollary 11 (QSP nuisance decomposition, `cor:waste`)**:
for any feasible $n$, the minimal hard cap equals $\kappa + u(\kappa)$, the nuisance cost
satisfies $u(\kappa) \le h$, and $\rho_{b_n} = \kappa$. -/
theorem cor11_qsp_nuisance {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) (hfeas : kappa k n ≤ rhoB T v J) :
    minHardCap T v n hfeas = kappa k n + nuisanceCost T v (kappa k n) ∧
      nuisanceCost T v (kappa k n) ≤ nuisanceDim T v ∧
      rhoB T v (minHardCap T v n hfeas) = kappa k n := by
  have hle1 : minHardCap T v n hfeas ≤ kappa k n + nuisanceCost T v (kappa k n) := by
    rw [minHardCap_def]
    refine @Nat.find_min' (fun b ↦ kappa k n ≤ rhoB T v b) _ ⟨J, hfeas⟩ _ ?_
    obtain ⟨U₀, hU₀, hκ₀, hdim₀⟩ := exists_genSubspace_nuisanceCost T v hfeas
    rw [thm10_qsp]
    refine (le_min hκ₀ (by rw [hdim₀]; omega)).trans (Finset.le_sup
      (f := fun U ↦ min (targetGain T v U)
        (kappa k n + nuisanceCost T v (kappa k n) - Module.finrank (ZMod 2) U)) hU₀)
  have hle2 : kappa k n + nuisanceCost T v (kappa k n) ≤ minHardCap T v n hfeas := by
    by_cases hk0 : kappa k n = 0
    · have hu0 : nuisanceCost T v 0 = 0 := Nat.eq_zero_of_le_zero
        (by simpa using nuisanceCost_le_of_mem T v (bot_mem_genSubspaces T v) (Nat.zero_le _))
      rw [hk0, hu0, zero_add]; exact Nat.zero_le _
    · have hspec : kappa k n ≤ rhoB T v (minHardCap T v n hfeas) := by
        rw [minHardCap_def]; exact @Nat.find_spec (fun b ↦ kappa k n ≤ rhoB T v b) _ ⟨J, hfeas⟩
      rw [thm10_qsp] at hspec
      obtain ⟨U, hU, hEq⟩ := Finset.exists_mem_eq_sup (genSubspaces T v)
        ⟨⊥, bot_mem_genSubspaces T v⟩
        (fun U ↦ min (targetGain T v U) (minHardCap T v n hfeas - Module.finrank (ZMod 2) U))
      rw [hEq] at hspec
      have hκU := hspec.trans (min_le_left _ _)
      have hbu := hspec.trans (min_le_right _ _)
      have hu := nuisanceCost_le_of_mem T v hU hκU
      omega
  exact ⟨le_antisymm hle1 hle2, nuisanceCost_le_nuisanceDim T v (kappa k n),
    cor11_rhoB_minHardCap_eq_kappa T v n hfeas⟩

/-- **Corollary 11 (zero-excess characterization, `cor:waste`)**:
$u(\kappa) = 0$ if and only if there exists an optimal source subset of size $\kappa$ resolving
$\kappa$ target dimensions (one new target dimension per call). -/
theorem cor11_zero_excess_iff {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (n : ℕ) (hfeas : kappa k n ≤ rhoB T v J) :
    nuisanceCost T v (kappa k n) = 0 ↔
      ∃ S : Finset (Fin J), S.card = kappa k n ∧ rho T v S = kappa k n := by
  constructor
  · intro hu0
    obtain ⟨U, hU, hκU, hdim⟩ := exists_genSubspace_nuisanceCost T v hfeas
    rw [hu0] at hdim
    obtain ⟨L, _, _, _, hpref⟩ := thm10_prefix_witness T v hU
    obtain ⟨_, hcard, hrho⟩ := hpref (kappa k n) hκU
    rw [hdim, zero_add] at hcard hrho; exact ⟨_, hcard, hrho⟩
  · rintro ⟨S, hcard, hrho⟩
    let U := Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J)))
    have hU : U ∈ genSubspaces T v := (mem_genSubspaces_iff T v U).mpr ⟨S, rfl⟩
    have hSE : S ⊆ eligSet v T U := fun j hj ↦
      (mem_eligSet v T U j).mpr (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
    have hκU : kappa k n ≤ targetGain T v U := by
      rw [← rho_eligSet_eq_targetGain T v (span_vBar_eligSet_eq_of_mem_genSubspaces T v hU), ← hrho]
      exact rho_mono T v hSE
    have hspan_le := finrank_span_image_le_card v S
    have hsp := finrank_span_eq_rho_add_finrank_span_vBar T v S
    have hdimU : Module.finrank (ZMod 2) U = 0 := by dsimp only [U]; omega
    exact Nat.eq_zero_of_le_zero (hdimU ▸ nuisanceCost_le_of_mem T v hU hκU)

/-- **Corollary 11 (hard-cap `WithTop ℕ` iff, `cor:waste`)**:
for every $b, n \in \mathbb{N}$ (feasible or infeasible), rectangular-cap zero error holds iff
$(b : \mathbb{N}_\infty) \ge b_n$. -/
theorem cor11_hardcap_qsp_iff {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (b n : ℕ) :
    sSup {x : ℝ | ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
        t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.qdepth ≤ b ∧ t.toProto.vdepth ≤ n ∧
        x = t.toProto.pAcc (targetAcc T) exactVerifier
          (PMF.uniformFintype (Fin d → ZMod 2))} = 1 ↔
      qspHardCap T v (kappa k n) ≤ (b : WithTop ℕ) := by
  by_cases hfeas : kappa k n ≤ rhoB T v J
  · rw [cor11_hardcap_min_iff hT v b n hfeas, qspHardCap_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hfeas h), Nat.cast_le, (cor11_qsp_nuisance T v n hfeas).1]
  · rw [qspHardCap_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hfeas), top_le_iff]
    exact ⟨fun h ↦ absurd h (cor11_infeasible hT v (lt_of_not_ge hfeas) b).ne,
      fun h ↦ absurd h WithTop.coe_ne_top⟩

/-- **Corollary 11 (source-first expected calls and QSP cost, `cor:waste`)**:
under feasibility, every zero-error source-first protocol with `vdepth ≤ n` has expected calls
at least $\kappa + u(\kappa)$, and a fixed subset attains $\kappa + u(\kappa)$ on every path. -/
theorem cor11_sourceFirst_qsp_ecalls {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) {n : ℕ} (hfeas : kappa k n ≤ rhoB T v J) :
    (∀ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
        t.RespectsBank (linearSourceBank v) [] → t.toProto.IsSourceFirst → t.toProto.vdepth ≤ n →
        1 ≤ t.toProto.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) →
        ((kappa k n + nuisanceCost T v (kappa k n) : ℕ) : ℝ) ≤
          t.toProto.pEcalls (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2))) ∧
      ∃ t : FixedProto (Fin d → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
        t.RespectsBank (linearSourceBank v) [] ∧ t.toProto.IsSourceFirst ∧
        t.toProto.qdepth ≤ kappa k n + nuisanceCost T v (kappa k n) ∧ t.toProto.vdepth ≤ n ∧
        t.toProto.pAcc (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) = 1 ∧
        (∀ w : Fin d → ZMod 2,
          t.toProto.ecalls (targetAcc T) exactVerifier w =
            ((kappa k n + nuisanceCost T v (kappa k n) : ℕ) : ℝ)) ∧
        t.toProto.pEcalls (targetAcc T) exactVerifier (PMF.uniformFintype (Fin d → ZMod 2)) =
          ((kappa k n + nuisanceCost T v (kappa k n) : ℕ) : ℝ) := by
  have hbn := (cor11_qsp_nuisance T v n hfeas).1
  refine ⟨fun t hB hsf hv hacc ↦ ?_, ?_⟩
  · simpa [hbn] using (cor11_sourceFirst_ecalls_ge hT v hfeas t hB hsf hv hacc).2
  · obtain ⟨t, hB, hsf, hq, hv, hp, hec, hpE⟩ := cor11_sourceFirst_ecalls_attain hT v hfeas
    exact ⟨t, hB, hsf, hbn ▸ hq, hv, hp, fun w ↦ by simpa [hbn] using hec w,
      by simpa [hbn] using hpE⟩

/-- Quotient-space verification of the interleaved separation example (`cor:waste`):
for `T = 1`, `v = 1` in `Fin 2 → ZMod 2`, `nuisanceDim = 0`, `nuisanceCost = 0`, and
`qspHardCap = 1`, matching `cor11_interleave_example`. -/
theorem cor11_interleave_nuisance_witness :
    let T : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let v : Fin 2 → Fin 2 → ZMod 2 := (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
    nuisanceDim T v = 0 ∧ nuisanceCost T v (kappa 2 2) = 0 ∧
      qspHardCap T v (kappa 2 2) = (1 : ℕ) := by
  intro T v
  have hT_top : rowSpaceT T = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [rowSpaceT_def]
    have hsp : Submodule.span (ZMod 2) (Set.range T.row) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [← Matrix.rank_eq_finrank_span_row, show T.rank = 2 by simp [T], Module.finrank_fin_fun]
    rw [hsp]; trivial
  have hj_top : jointSpace T v = ⊤ := by rw [jointSpace_def, hT_top, top_sup_eq]
  have hnuis : nuisanceDim T v = 0 := by rw [nuisanceDim_def, hj_top, hT_top, Nat.sub_self]
  have hcost : nuisanceCost T v (kappa 2 2) = 0 :=
    Nat.eq_zero_of_le_zero (hnuis ▸ nuisanceCost_le_nuisanceDim T v (kappa 2 2))
  obtain ⟨_, hk, hfeas, _⟩ := cor11_interleave_example
  have hcap : qspHardCap T v (kappa 2 2) = (1 : ℕ) := by
    rw [qspHardCap_def, ite_eq_left_iff.mpr (fun h ↦ absurd hfeas h), hcost, hk, add_zero]
  exact ⟨hnuis, hcost, hcap⟩

end Corollary11QSP

end Papers.arxiv_2610_12211

end
