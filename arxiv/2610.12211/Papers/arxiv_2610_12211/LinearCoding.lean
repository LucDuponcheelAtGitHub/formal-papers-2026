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

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.LinearAlgebra.Dual.Defs
public import Papers.arxiv_2610_12211.LinearQSP
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Linear Coding Duality, Section 4 Ruler, and Bank Recovery (Proposition 14)

Formalizes Appendix N (`app:coding`, eq. (14) relative generalized Hamming weights, Forney duality,
and syndrome-decoding reduction), Section 4 (`sec:neuralexp`, eq. (15) ruler, sampling lower
bound, ordered verification count from `tab:curricula27`, and per-bit autoregressive Jensen
inequality from `tab:perbit`), and Appendix O (`app:learnlinear`, Proposition 14 `thm:learnlinear`,
eqs. (32)–(33), and basis-invariant semantic transfer) from `arXiv:2610.12211v1` under standard
Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open Finset InformationTheory

namespace Papers.arxiv_2610_12211

section RelativeGHWAndForney

/-- Source evaluation map $B : \mathbb{F}_2^J \to \mathbb{F}_2^d$ sending $e_j \mapsto v_j$. -/
def sourceEvalMap {d J : ℕ} (v : Fin J → Fin d → ZMod 2) :
    (Fin J → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) where
  toFun x := ∑ j : Fin J, x j • v j
  map_add' _ _ := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
lemma sourceEvalMap_def {d J : ℕ} (v : Fin J → Fin d → ZMod 2) :
    (sourceEvalMap v : (Fin J → ZMod 2) → (Fin d → ZMod 2)) = fun x ↦ ∑ j, x j • v j := by rfl
@[simp] lemma sourceEvalMap_apply {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (x : Fin J → ZMod 2) :
    sourceEvalMap v x = ∑ j : Fin J, x j • v j := by rfl
lemma sourceEvalMap_single {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (j : Fin J) :
    sourceEvalMap v (Pi.single j (1 : ZMod 2)) = v j := by
  classical simp [sourceEvalMap_apply, Pi.single_apply]

/-- Quotient evaluation map $N = p \circ B : \mathbb{F}_2^J \to \mathbb{F}_2^d / \mathcal{T}$
sending $e_j \mapsto \bar{v}_j$. -/
def quotEvalMap {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2) :
    (Fin J → ZMod 2) →ₗ[ZMod 2] ((Fin d → ZMod 2) ⧸ rowSpaceT T) :=
  (rowSpaceT T).mkQ.comp (sourceEvalMap v)
lemma quotEvalMap_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    quotEvalMap T v = (rowSpaceT T).mkQ.comp (sourceEvalMap v) := by rfl
@[simp] lemma quotEvalMap_apply {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (x : Fin J → ZMod 2) :
    quotEvalMap T v x = (rowSpaceT T).mkQ (sourceEvalMap v x) := by rfl
lemma quotEvalMap_single {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (j : Fin J) :
    quotEvalMap T v (Pi.single j (1 : ZMod 2)) = vBar T v j := by
  rw [quotEvalMap_apply, sourceEvalMap_single, vBar_apply]

/-- Linear dependency kernel $K_0 = \ker B \le \mathbb{F}_2^J$. -/
def codeK0 {d J : ℕ} (v : Fin J → Fin d → ZMod 2) : TauCeti.LinearCode (ZMod 2) (Fin J) :=
  LinearMap.ker (sourceEvalMap v)
lemma codeK0_def {d J : ℕ} (v : Fin J → Fin d → ZMod 2) :
    codeK0 v = LinearMap.ker (sourceEvalMap v) := by rfl
@[simp] lemma mem_codeK0 {d J : ℕ} (v : Fin J → Fin d → ZMod 2) (x : Fin J → ZMod 2) :
    x ∈ codeK0 v ↔ sourceEvalMap v x = 0 := by rfl

/-- Quotient dependency kernel $K_1 = \ker N \le \mathbb{F}_2^J$. -/
def codeK1 {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2) :
    TauCeti.LinearCode (ZMod 2) (Fin J) := LinearMap.ker (quotEvalMap T v)
lemma codeK1_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2) :
    codeK1 T v = LinearMap.ker (quotEvalMap T v) := by rfl
@[simp] lemma mem_codeK1 {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (x : Fin J → ZMod 2) :
    x ∈ codeK1 T v ↔ quotEvalMap T v x = 0 := by rfl
lemma codeK0_le_codeK1 {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : codeK0 v ≤ codeK1 T v := fun x hx ↦ by
  rw [mem_codeK1, quotEvalMap_apply, (mem_codeK0 v x).mp hx, map_zero]

/-- Coordinate subspace $\mathbb{F}_2^S = \{x \in \mathbb{F}_2^J : \forall j \notin S,\,
x_j = 0\}$ supported on `S`. -/
def coordSub {J : ℕ} (S : Finset (Fin J)) : Submodule (ZMod 2) (Fin J → ZMod 2) where
  carrier := {x : Fin J → ZMod 2 | ∀ j ∉ S, x j = 0}
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' _ _ := rfl
  smul_mem' _ x hx j hj := by simp [hx j hj]
lemma coordSub_def {J : ℕ} (S : Finset (Fin J)) :
    (coordSub S : Set (Fin J → ZMod 2)) = {x : Fin J → ZMod 2 | ∀ j ∉ S, x j = 0} := by rfl
@[simp] lemma mem_coordSub {J : ℕ} (S : Finset (Fin J)) (x : Fin J → ZMod 2) :
    x ∈ coordSub S ↔ ∀ j ∉ S, x j = 0 := by rfl

lemma coordSub_eq_span {J : ℕ} (S : Finset (Fin J)) :
    coordSub S = Submodule.span (ZMod 2)
      ((fun j : Fin J ↦ Pi.single j (1 : ZMod 2)) '' (S : Set (Fin J))) := by
  classical
  refine le_antisymm (fun x hx ↦ (show x = ∑ j ∈ S, x j • Pi.single j (1 : ZMod 2) by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero]; by_cases hi : i ∈ S <;> simp [hi, hx i]) ▸ Submodule.sum_mem _
    fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, mem_coe.mpr hj, rfl⟩))
    (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, hj, rfl⟩ i hi
  exact Pi.single_eq_of_ne (by rintro rfl; exact hi (mem_coe.mp hj)) 1

lemma finrank_coordSub {J : ℕ} (S : Finset (Fin J)) :
    Module.finrank (ZMod 2) (coordSub S) = S.card := by
  let e : coordSub S ≃ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun y ↦ ⟨fun j ↦ if hj : j ∈ S then y ⟨j, hj⟩ else 0, fun j hj ↦ by simp [hj]⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun j ↦ by by_cases hj : j ∈ S <;> simp [hj, x.2 j]
      right_inv := fun _ ↦ funext fun ⟨_, hj⟩ ↦ by simp [hj]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

lemma vBar_mem_quotientSpace {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (j : Fin J) : vBar T v j ∈ quotientSpace T v := by
  rw [quotientSpace_eq_span_vBar]; exact Submodule.subset_span ⟨j, rfl⟩

private lemma range_sourceEvalMap_domRestrict {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) : LinearMap.range ((sourceEvalMap v).domRestrict (coordSub S)) =
      Submodule.span (ZMod 2) (v '' (S : Set (Fin J))) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨⟨x, hx⟩, rfl⟩; change sourceEvalMap v x ∈ _
    rw [sourceEvalMap_apply, ← sum_subset (subset_univ S) fun j _ hj ↦ by simp [hx j hj]]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, mem_coe.mpr hj, rfl⟩)
  · rintro _ ⟨j, hj, rfl⟩; exact ⟨⟨Pi.single j 1, fun _ hi ↦
      Pi.single_eq_of_ne (by rintro rfl; exact hi (mem_coe.mp hj)) 1⟩, sourceEvalMap_single v j⟩

private lemma range_quotEvalMap_domRestrict {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    LinearMap.range ((quotEvalMap T v).domRestrict (coordSub S)) =
      Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J))) := by
  rw [show (quotEvalMap T v).domRestrict (coordSub S) = (rowSpaceT T).mkQ.comp
    ((sourceEvalMap v).domRestrict (coordSub S)) from rfl, LinearMap.range_comp,
    range_sourceEvalMap_domRestrict, LinearMap.map_span]; congr 1; ext; simp

private lemma rho_eq_finrank_inf {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) : rho T v S = Module.finrank (ZMod 2)
      ↥(Submodule.span (ZMod 2) (v '' (S : Set (Fin J))) ⊓ rowSpaceT T) := by
  let W := Submodule.span (ZMod 2) (v '' (S : Set (Fin J)))
  have hsp : W = Submodule.span (ZMod 2) (Set.range (bankSubmatrix v S).row) := by
    dsimp only [W]; congr 1; ext x; simp [Set.mem_image, Set.mem_range, bankSubmatrix_row]
  have hfrom : Submodule.span (ZMod 2) (Set.range (Matrix.fromRows T (bankSubmatrix v S)).row) =
      rowSpaceT T ⊔ W := by
    simp only [hsp, rowSpaceT_def, ← Submodule.span_union]
    congr 1; ext x; simp only [Set.mem_range, Sum.exists, Set.mem_union]; rfl
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (rowSpaceT T) W
  rw [rho_def, ← finrank_rowSpaceT T, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row, ← hsp, hfrom]
  dsimp only [W] at hdim ⊢; rw [inf_comm] at hdim; omega

private lemma finrank_span_eq_rho_add_finrank_span_vBar {d k J : ℕ}
    (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (v '' (S : Set (Fin J)))) = rho T v S +
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (vBar T v '' (S : Set (Fin J)))) := by
  let W := Submodule.span (ZMod 2) (v '' (S : Set (Fin J)))
  have hrn := LinearMap.finrank_range_add_finrank_ker ((rowSpaceT T).mkQ.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.map_span, show (rowSpaceT T).mkQ ''
      (v '' (S : Set (Fin J))) = vBar T v '' (S : Set (Fin J)) by ext; simp,
    LinearMap.ker_domRestrict, Submodule.ker_mkQ, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, ← rho_eq_finrank_inf T v S] at hrn
  dsimp only [W] at hrn; omega

/-- **Equation (14) (`eq:relative`, `app:coding`)**:
$\rho(S) = \dim(K_1 \cap \mathbb{F}_2^S) - \dim(K_0 \cap \mathbb{F}_2^S)$. -/
theorem eq14_rho_eq_rghw_diff {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) : rho T v S =
      Module.finrank (ZMod 2) (codeK1 T v ⊓ coordSub S : Submodule (ZMod 2) (Fin J → ZMod 2)) -
        Module.finrank (ZMod 2)
          (codeK0 v ⊓ coordSub S : Submodule (ZMod 2) (Fin J → ZMod 2)) := by
  have hr0 := LinearMap.finrank_range_add_finrank_ker ((sourceEvalMap v).domRestrict (coordSub S))
  have hr1 := LinearMap.finrank_range_add_finrank_ker ((quotEvalMap T v).domRestrict (coordSub S))
  rw [range_sourceEvalMap_domRestrict, LinearMap.ker_domRestrict, ← codeK0_def,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm,
    finrank_coordSub] at hr0
  rw [range_quotEvalMap_domRestrict, LinearMap.ker_domRestrict, ← codeK1_def,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm,
    finrank_coordSub] at hr1
  have hsp := finrank_span_eq_rho_add_finrank_span_vBar T v S; omega

/-- Relative generalized Hamming weight $d_t(K_1, K_0)$ (`luo2005`, `kurihara2012`): minimum
support cardinality of a $t$-dimensional subcode $D \le K_1$ disjoint from $K_0$. -/
def rghw {F ι : Type*} [Field F] (K1 K0 : TauCeti.LinearCode F ι) (t : ℕ) : ℕ :=
  sInf {(TauCeti.subcodeSupport D).ncard | (D : TauCeti.LinearCode F ι)
    (_ : D ≤ K1 ∧ Disjoint D K0 ∧ Module.finrank F D = t)}
lemma rghw_def {F ι : Type*} [Field F] (K1 K0 : TauCeti.LinearCode F ι) (t : ℕ) :
    rghw K1 K0 t = sInf {(TauCeti.subcodeSupport D).ncard | (D : TauCeti.LinearCode F ι)
      (_ : D ≤ K1 ∧ Disjoint D K0 ∧ Module.finrank F D = t)} := by rfl

/-- When $K_0 = \bot$, relative generalized Hamming weight reduces to Wei's generalized Hamming
weight $d_t(K_1)$. -/
theorem rghw_eq_generalizedHammingWeight_bot {F ι : Type*} [Field F]
    (K1 : TauCeti.LinearCode F ι) (t : ℕ) :
    rghw K1 ⊥ t = TauCeti.generalizedHammingWeight K1 t := by
  simp only [rghw_def, TauCeti.generalizedHammingWeight_def, disjoint_bot_right, true_and]
  congr 1; ext; simp [and_assoc]

/-- Relative subcode threshold equivalence (`app:coding`): there exists a `t`-dimensional subcode
$D \le K_1$ disjoint from $K_0$ with $\mathrm{Supp}(D) \subseteq S$ iff $t \le \rho(S)$. -/
theorem exists_subcode_support_subset_iff_le_rho {d k J : ℕ}
    (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) (t : ℕ) : (∃ D : TauCeti.LinearCode (ZMod 2) (Fin J),
      D ≤ codeK1 T v ∧ Disjoint D (codeK0 v) ∧ Module.finrank (ZMod 2) D = t ∧
      TauCeti.subcodeSupport D ⊆ (S : Set (Fin J))) ↔ t ≤ rho T v S := by
  constructor
  · rintro ⟨D, hDK1, hDisj, rfl, hsupp⟩
    have hDS : D ≤ coordSub S := fun c hc j hj ↦
      TauCeti.subcodeSupport_subset_iff.mp hsupp c hc j (mem_coe.not.mpr hj)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq D (codeK0 v ⊓ coordSub S)
    rw [(hDisj.mono_right inf_le_left).eq_bot, finrank_bot, add_zero] at hdim
    have hsup := Submodule.finrank_mono
      (sup_le (le_inf hDK1 hDS) (inf_le_inf_right (coordSub S) (codeK0_le_codeK1 T v)))
    rw [eq14_rho_eq_rghw_diff]; omega
  · intro ht; let A := codeK0 v ⊓ coordSub S; let B := codeK1 T v ⊓ coordSub S
    obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (A.comap B.subtype)
    let M : TauCeti.LinearCode (ZMod 2) (Fin J) := C'.map B.subtype
    have hMB : M ≤ B := Submodule.map_subtype_le B C'
    have hdisj : Disjoint M (codeK0 v) := disjoint_iff.mpr <| eq_bot_iff.mpr <| by
      rintro _ ⟨⟨⟨y, hyB⟩, hyC', rfl⟩, hxK0⟩
      exact congrArg Subtype.val ((Submodule.mem_bot _).mp
        ((disjoint_iff.mp hC'.disjoint).le ⟨⟨hxK0, hyB.2⟩, hyC'⟩) : (⟨y, hyB⟩ : B) = 0)
    have hfinM : Module.finrank (ZMod 2) M = rho T v S := by
      have hsub := Submodule.finrank_add_eq_of_isCompl hC'
      rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
        inf_eq_right.mpr (inf_le_inf_right (coordSub S) (codeK0_le_codeK1 T v)),
        ← Submodule.finrank_map_subtype_eq B C'] at hsub
      dsimp only [M, A, B] at hsub ⊢; rw [eq14_rho_eq_rghw_diff]; omega
    obtain ⟨D, hDM, hfinD⟩ := TauCeti.exists_subcode_finrank_eq M (ht.trans_eq hfinM.symm)
    exact ⟨D, hDM.trans (hMB.trans inf_le_left), hdisj.mono_left hDM, hfinD,
      TauCeti.subcodeSupport_subset_iff.mpr fun _ hc j hj ↦ (hMB (hDM hc)).2 j (mem_coe.not.mp hj)⟩

/-- For every feasible $t \le \rho_J$ and budget $b$, $d_t(K_1, K_0) \le b \iff \rho_b \ge t$. -/
theorem rghw_le_iff_rhoB_ge {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) {t : ℕ} (ht : t ≤ rhoB T v J) (b : ℕ) :
    rghw (codeK1 T v) (codeK0 v) t ≤ b ↔ t ≤ rhoB T v b := by
  classical
  constructor
  · intro hle; obtain ⟨S₀, _, hEq₀⟩ := exists_subset_rho_eq_rhoB T v J
    obtain ⟨D₀, hD₀1, hD₀0, hfin₀, _⟩ :=
      (exists_subcode_support_subset_iff_le_rho T v S₀ t).mpr (ht.trans_eq hEq₀.symm)
    obtain ⟨D, ⟨hD1, hD0, hfin⟩, hcard⟩ := Nat.sInf_mem (s := {(TauCeti.subcodeSupport D).ncard |
      (D : TauCeti.LinearCode (ZMod 2) (Fin J)) (_ : D ≤ codeK1 T v ∧ Disjoint D (codeK0 v) ∧
        Module.finrank (ZMod 2) D = t)}) ⟨_, D₀, ⟨hD₀1, hD₀0, hfin₀⟩, rfl⟩
    rw [← rghw_def] at hcard; rw [← hcard] at hle; let S := (TauCeti.subcodeSupport D).toFinset
    exact ((exists_subcode_support_subset_iff_le_rho T v S t).mp ⟨D, hD1, hD0, hfin, fun _ hj ↦ by
      simp [S, hj]⟩).trans (rho_le_rhoB T v (by simpa [S, Set.ncard_eq_toFinset_card'] using hle))
  · intro htb; obtain ⟨S, hS, hEq⟩ := exists_subset_rho_eq_rhoB T v b
    obtain ⟨D, hD1, hD0, hfin, hsupp⟩ :=
      (exists_subcode_support_subset_iff_le_rho T v S t).mpr (htb.trans_eq hEq.symm)
    rw [rghw_def]; refine le_trans (Nat.sInf_le ⟨D, ⟨hD1, hD0, hfin⟩, rfl⟩)
      ((Set.ncard_le_ncard hsupp).trans (by simpa using hS))

/-- Relative generalized Hamming weights are the inverse thresholds of the linear-bank profile:
$d_t(K_1, K_0) = \min \{b : \rho_b \ge t\}$ (with `0` when infeasible). -/
theorem rghw_eq_sInf_rhoB {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (t : ℕ) :
    rghw (codeK1 T v) (codeK0 v) t = sInf {b : ℕ | t ≤ rhoB T v b} := by
  by_cases ht : t ≤ rhoB T v J
  · exact le_antisymm (le_csInf ⟨J, ht⟩ fun b hb ↦ (rghw_le_iff_rhoB_ge T v ht b).mpr hb)
      (Nat.sInf_le ((rghw_le_iff_rhoB_ge T v ht _).mp le_rfl))
  · have h1 : {(TauCeti.subcodeSupport D).ncard | (D : TauCeti.LinearCode (ZMod 2) (Fin J))
        (_ : D ≤ codeK1 T v ∧ Disjoint D (codeK0 v) ∧ Module.finrank (ZMod 2) D = t)} = ∅ := by
      ext; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨D, ⟨h1, h0, hf⟩, _⟩; exact ht (((exists_subcode_support_subset_iff_le_rho T v univ
        t).mp ⟨D, h1, h0, hf, by simp⟩).trans (rho_le_rhoB T v (by simp)))
    have h2 : {b : ℕ | t ≤ rhoB T v b} = ∅ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ ht (h.trans ((rhoB_eq_rhoB_min T v b).symm ▸
        rhoB_mono T v (min_le_right b J)))
    rw [rghw_def, h1, h2]

/-- The image of `quotEvalMap T v` equals the nuisance quotient `quotientSpace T v`. -/
theorem range_quotEvalMap {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) : LinearMap.range (quotEvalMap T v) = quotientSpace T v := by
  have h1 := range_quotEvalMap_domRestrict T v univ
  rwa [show coordSub (univ : Finset (Fin J)) = ⊤ by ext; simp, LinearMap.range_domRestrict,
    Submodule.map_top, coe_univ, Set.image_univ, ← quotientSpace_eq_span_vBar] at h1

/-- Dimension of the dual code $K_1^\perp$ equals the nuisance dimension $h$ (`app:coding`). -/
theorem finrank_euclideanDual_codeK1 {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    Module.finrank (ZMod 2) (Submodule.euclideanDual (codeK1 T v)) = nuisanceDim T v := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (quotEvalMap T v)
  have hdual := Submodule.finrank_add_finrank_euclideanDual (codeK1 T v)
  rw [range_quotEvalMap, finrank_quotientSpace, ← codeK1_def, Module.finrank_fin_fun] at hrn
  rw [Fintype.card_fin] at hdual; omega

private lemma quotEvalMap_coe_sum {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (x : Fin J → ZMod 2) :
    (⟨quotEvalMap T v x, range_quotEvalMap T v ▸ LinearMap.mem_range_self _ x⟩ :
        quotientSpace T v) = ∑ j : Fin J, x j • ⟨vBar T v j, vBar_mem_quotientSpace T v j⟩ :=
  Subtype.ext (by simp)

/-- Canonical Forney duality linear equivalence between `(quotientSpace T v)*` and `K_1^⊥`
sending `φ` to `(φ (vBar T v j))_j`. -/
def forneyEquiv {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2) :
    Module.Dual (ZMod 2) (quotientSpace T v) ≃ₗ[ZMod 2] Submodule.euclideanDual (codeK1 T v) :=
  let φMap : Module.Dual (ZMod 2) (quotientSpace T v) →ₗ[ZMod 2]
      Submodule.euclideanDual (codeK1 T v) :=
    { toFun := fun φ ↦ ⟨fun j ↦ φ ⟨vBar T v j, vBar_mem_quotientSpace T v j⟩,
        Submodule.mem_euclideanDual.mpr fun x hx ↦ by
          rw [show x ⬝ᵥ (fun j ↦ φ ⟨vBar T v j, vBar_mem_quotientSpace T v j⟩) =
              φ ⟨quotEvalMap T v x, range_quotEvalMap T v ▸ LinearMap.mem_range_self _ x⟩ by
              rw [dotProduct, quotEvalMap_coe_sum, map_sum]
              exact sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul],
            show (⟨quotEvalMap T v x, _⟩ : quotientSpace T v) = 0 from
              Subtype.ext ((mem_codeK1 T v x).mp hx), map_zero]⟩
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  LinearEquiv.ofBijective φMap <| by
    have hinj : Function.Injective φMap := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro φ hφ; rw [Submodule.mem_bot]; ext ⟨_, hu⟩
      rw [← range_quotEvalMap] at hu; obtain ⟨x, rfl⟩ := hu
      have h0 : ∀ j, φ ⟨vBar T v j, vBar_mem_quotientSpace T v j⟩ = 0 :=
        fun j ↦ congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hφ)) j
      change φ ⟨quotEvalMap T v x, _⟩ = 0; rw [quotEvalMap_coe_sum, map_sum]
      exact sum_eq_zero fun j _ ↦ by rw [map_smul, h0 j, smul_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank <| by
      rw [Subspace.dual_finrank_eq, finrank_quotientSpace, finrank_euclideanDual_codeK1]).mp hinj⟩
@[simp] lemma forneyEquiv_apply {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (φ : Module.Dual (ZMod 2) (quotientSpace T v)) (j : Fin J) :
    (forneyEquiv T v φ : Fin J → ZMod 2) j = φ ⟨vBar T v j, vBar_mem_quotientSpace T v j⟩ := by rfl

/-- Forney annihilator subcode in `K_1^⊥` associated to `U ≤ quotientSpace T v`. -/
def forneyAnnSubcode {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :
    TauCeti.LinearCode (ZMod 2) (Fin J) :=
  ((U.comap (quotientSpace T v).subtype).dualAnnihilator.map
    (forneyEquiv T v).toLinearMap).map (Submodule.euclideanDual (codeK1 T v)).subtype
lemma forneyAnnSubcode_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :
    forneyAnnSubcode T v U = ((U.comap (quotientSpace T v).subtype).dualAnnihilator.map
      (forneyEquiv T v).toLinearMap).map (Submodule.euclideanDual (codeK1 T v)).subtype := by rfl
lemma forneyAnnSubcode_le_euclideanDual {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :
    forneyAnnSubcode T v U ≤ Submodule.euclideanDual (codeK1 T v) := by
  rw [forneyAnnSubcode_def]; exact Submodule.map_subtype_le _ _
@[simp] lemma mem_forneyAnnSubcode_iff {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) (y : Fin J → ZMod 2) :
    y ∈ forneyAnnSubcode T v U ↔ ∃ φ ∈ (U.comap (quotientSpace T v).subtype).dualAnnihilator,
      (forneyEquiv T v φ : Fin J → ZMod 2) = y := by
  rw [forneyAnnSubcode_def]; simp only [Submodule.mem_map, Submodule.coe_subtype,
    LinearEquiv.coe_coe]
  exact ⟨by rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; exact ⟨φ, hφ, rfl⟩,
    by rintro ⟨φ, hφ, rfl⟩; exact ⟨forneyEquiv T v φ, ⟨φ, hφ, rfl⟩, rfl⟩⟩

/-- Dimension complementarity for Forney annihilator subcodes: $\dim(\mathrm{Ann}(U)) + \dim U =
h$ whenever $U \le \mathcal{V}/\mathcal{T}$. -/
theorem finrank_forneyAnnSubcode_add {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)} (hU : U ≤ quotientSpace T v) :
    Module.finrank (ZMod 2) (forneyAnnSubcode T v U) + Module.finrank (ZMod 2) U =
      nuisanceDim T v := by
  rw [forneyAnnSubcode_def, Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (U.comap (quotientSpace T v).subtype)
  rw [show Module.finrank (ZMod 2) (U.comap (quotientSpace T v).subtype) =
      Module.finrank (ZMod 2) U by rw [← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype, inf_eq_right.mpr hU], finrank_quotientSpace] at h1; omega

/-- Forney order-reversing bijection between subspaces of $\mathcal{V}/\mathcal{T}$ and subcodes
of $K_1^\perp$. -/
def forneyOrderIso {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) :
    {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T) // U ≤ quotientSpace T v} ≃o
      ({D : TauCeti.LinearCode (ZMod 2) (Fin J) //
        D ≤ Submodule.euclideanDual (codeK1 T v)})ᵒᵈ :=
  (Submodule.MapSubtype.orderIso (quotientSpace T v)).symm.trans
    ((Subspace.orderIsoFiniteDimensional (K := ZMod 2) (V := quotientSpace T v)).trans
      (OrderIso.dual ((Submodule.orderIsoMapComap (forneyEquiv T v : _ ≃ₗ[ZMod 2] _)).trans
        (Submodule.MapSubtype.orderIso (Submodule.euclideanDual (codeK1 T v))))))
@[simp] lemma forneyOrderIso_apply {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2)
    (U : {U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T) // U ≤ quotientSpace T v}) :
    (OrderDual.ofDual (forneyOrderIso T v U)).1 = forneyAnnSubcode T v U.1 := by rfl

/-- **Forney support duality (`app:coding`)**: $\mathcal{E}(U) = \mathrm{Supp}(\mathrm{Ann}(U))^c$
for every subspace $U$ of $\mathbb{F}_2^d / \mathcal{T}$. -/
theorem forney_annihilator_elig {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (U : Submodule (ZMod 2) ((Fin d → ZMod 2) ⧸ rowSpaceT T)) :
    (eligSet v T U : Set (Fin J)) = (TauCeti.subcodeSupport (forneyAnnSubcode T v U))ᶜ := by
  ext j; simp only [mem_coe, mem_eligSet, Set.mem_compl_iff, TauCeti.mem_subcodeSupport,
    mem_forneyAnnSubcode_iff, not_exists, not_and, not_not]
  rw [show vBar T v j ∈ U ↔ (⟨vBar T v j, vBar_mem_quotientSpace T v j⟩ : quotientSpace T v) ∈
      U.comap (quotientSpace T v).subtype from Iff.rfl,
    ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  exact ⟨fun h _ ⟨φ, hφ, hy⟩ ↦ hy ▸ h φ hφ, fun h φ hφ ↦ h _ ⟨φ, hφ, rfl⟩⟩

/-- **Syndrome-decoding reduction (`app:coding`)**: for any parity-check matrix $H$, nonzero
syndrome $t_0 \ne 0$, and weight cap $b$, taking $T = [t_0^\top]$ and $v_j = H_{\cdot, j}$ gives
$\rho_b \ge 1 \iff \exists c,\, Hc = t_0 \wedge \mathrm{wt}(c) \le b$. -/
theorem syndrome_decoding_iff_one_le_rhoB {d J : ℕ} (H : Matrix (Fin d) (Fin J) (ZMod 2))
    {t0 : Fin d → ZMod 2} (ht0 : t0 ≠ 0) (b : ℕ) :
    let T : Matrix (Fin 1) (Fin d) (ZMod 2) := Matrix.of ![t0]
    let v : Fin J → Fin d → ZMod 2 := fun j ↦ H.col j
    1 ≤ rhoB T v b ↔ ∃ c : Fin J → ZMod 2, H *ᵥ c = t0 ∧ (Function.support c).ncard ≤ b := by
  intro T v
  have hmul_eq (c : Fin J → ZMod 2) : H *ᵥ c = sourceEvalMap v c := by
    ext i; simp [Matrix.mulVec, dotProduct, sourceEvalMap_apply, v, mul_comm]
  have hrho_iff (S : Finset (Fin J)) :
      1 ≤ rho T v S ↔ t0 ∈ Submodule.span (ZMod 2) (v '' (S : Set (Fin J))) := by
    rw [rho_eq_finrank_inf, show rowSpaceT T = Submodule.span (ZMod 2) {t0} by
      rw [rowSpaceT_def]; congr 1; ext; simp [T]]
    refine ⟨fun h1 ↦ ?_, fun htS ↦ ?_⟩
    · have hne : (Submodule.span (ZMod 2) (v '' (S : Set (Fin J))) ⊓
          Submodule.span (ZMod 2) {t0}) ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at h1; omega
      obtain ⟨_, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx.2
      simpa [show a ≠ 0 from fun ha ↦ hx0 (by simp [ha])] using
        (Submodule.span (ZMod 2) (v '' (S : Set (Fin J)))).smul_mem a⁻¹ hx.1
    · rw [inf_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr htS)),
        finrank_span_singleton ht0]
  constructor
  · intro hrb; obtain ⟨S, hSb, hEq⟩ := exists_subset_rho_eq_rhoB T v b
    obtain ⟨⟨c, hc⟩, hc_eq⟩ :=
      (range_sourceEvalMap_domRestrict v S).symm ▸ (hrho_iff S).mp (hEq ▸ hrb)
    exact ⟨c, hmul_eq c ▸ hc_eq, (Set.ncard_le_ncard fun j hj ↦ by
      by_contra hjS; exact hj (hc j (mem_coe.not.mp hjS))).trans (by simpa using hSb)⟩
  · rintro ⟨c, hHc, hwt⟩; let S : Finset (Fin J) := univ.filter fun j ↦ c j ≠ 0
    have hSb : S.card ≤ b := by rwa [← Set.ncard_coe_finset S, show (S : Set (Fin J)) =
      Function.support c by ext; simp [S, Function.mem_support]]
    exact ((hrho_iff S).mpr ((range_sourceEvalMap_domRestrict v S) ▸ ⟨⟨c, fun j hj ↦ by
      by_contra hj0; exact hj (mem_filter.mpr ⟨mem_univ j, hj0⟩)⟩,
      by change sourceEvalMap v c = t0; rw [← hmul_eq, hHc]⟩)).trans (rho_le_rhoB T v hSb)

end RelativeGHWAndForney

section RulerAndVerification

private lemma log_two_pos_coding : 0 < Real.log 2 := Real.log_pos (by norm_num)
private lemma logb_two_rpow_coding (x : ℝ) : Real.logb 2 ((2 : ℝ) ^ x) = x := by
  rw [Real.logb, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _ log_two_pos_coding.ne']
private lemma logb_two_le_coding {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos_coding.le

private lemma logb_two_jensen {α : Type*} [Fintype α] (w f : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : α, w a = 1) (hf : ∀ a, 0 < f a) :
    ∑ a : α, w a * Real.logb 2 (f a) ≤ Real.logb 2 (∑ a : α, w a * f a) := by
  have hlog := log_sum_le_bits univ w (fun a ↦ w a * f a) (fun a _ ↦ hw a)
    (fun a _ ↦ mul_nonneg (hw a) (hf a).le) fun a _ ha ↦ mul_ne_zero ha (hf a).ne'
  have hden0 : ∑ a : α, w a * f a ≠ 0 := fun h0 ↦ absurd hw1 <| ne_of_eq_of_ne (sum_eq_zero
    fun a _ ↦ (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun a' _ ↦ mul_nonneg (hw a')
      (hf a').le).mp h0 a (mem_univ a))).resolve_right (hf a).ne') one_ne_zero.symm
  rw [hw1, one_mul, Real.logb, Real.log_div one_ne_zero hden0, Real.log_one, zero_sub, neg_div,
    show ∑ a : α, w a * Real.logb 2 (w a / (w a * f a)) = -∑ a : α, w a * Real.logb 2 (f a) by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun a _ ↦ ?_
      rcases (hw a).eq_or_lt with h0 | hp
      · simp [← h0]
      · rw [div_mul_cancel_left₀ hp.ne', Real.logb, Real.log_inv, neg_div, mul_neg]; rfl] at hlog
  change -Real.logb 2 (∑ a : α, w a * f a) ≤ -∑ a : α, w a * Real.logb 2 (f a) at hlog; linarith

private lemma sum_univ_eq_sum_sourceFiber {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) (f : (S → ZMod 2) → (Fin d → ZMod 2) → ℝ) :
    (∑ w : Fin d → ZMod 2, f (bankSubmatrix v S *ᵥ w) w) = ∑ z ∈ (univ : Finset
      (Fin d → ZMod 2)).image (bankSubmatrix v S).mulVec, ∑ w ∈ sourceFiber v S z, f z w := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (g := (bankSubmatrix v S).mulVec)
    (t := (univ : Finset (Fin d → ZMod 2)).image (bankSubmatrix v S).mulVec)
    fun _ hw ↦ mem_image_of_mem _ hw]
  exact sum_congr rfl fun z _ ↦ sum_congr (by ext; simp [sourceFiber_def])
    fun w hw ↦ by rw [(mem_sourceFiber v S z w).mp (by simpa [sourceFiber_def] using hw)]

private lemma card_image_bankSubmatrix {d J : ℕ} (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) : ((univ : Finset (Fin d → ZMod 2)).image
      (bankSubmatrix v S).mulVec).card = 2 ^ (bankSubmatrix v S).rank := by
  let Zimg := (univ : Finset (Fin d → ZMod 2)).image (bankSubmatrix v S).mulVec
  have hsum : ∑ z ∈ Zimg, (sourceFiber v S z).card = 2 ^ d := by
    have h1 := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin d → ZMod 2))) (t := Zimg)
      (f := (bankSubmatrix v S).mulVec) fun _ hw ↦ mem_image_of_mem _ hw
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card 2] at h1
    rw [h1]; exact sum_congr rfl fun _ _ ↦ by simp [sourceFiber_def]
  rw [sum_congr rfl fun z hz ↦ let ⟨w, _, hw⟩ := mem_image.mp hz
      hw ▸ card_sourceFiber v S _ ⟨w, (mem_sourceFiber v S _ w).mpr rfl⟩,
    sum_const, smul_eq_mul, ← show 2 ^ (bankSubmatrix v S).rank *
      2 ^ (d - (bankSubmatrix v S).rank) = 2 ^ d by rw [← pow_add, Nat.add_sub_cancel' (by
        simpa using Matrix.rank_le_card_width (bankSubmatrix v S))]] at hsum
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hsum

private lemma sum_toReal_mul_comp_coding {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    (f : α → β) (g : β → ℝ) : (∑ a, (p a).toReal * g (f a)) = ∑ b, ((p.map f) b).toReal * g b := by
  classical
  rw [← sum_fiberwise univ f fun a ↦ (p a).toReal * g (f a)]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [show (p.map f) b = ∑ a ∈ univ.filter (fun a ↦ f a = b), p a by
    rw [PMF.map_apply, tsum_fintype, sum_congr rfl (g := fun a ↦ if f a = b then p a else 0)
      fun a _ ↦ by by_cases ha : f a = b <;> simp [ha, eq_comm (a := b)], ← sum_filter],
    ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, sum_mul]
  exact sum_congr rfl fun a ha ↦ by rw [(mem_filter.mp ha).2]

/-- Expected probability placed by predictor `P` on the true target $A^\star = TW$ over uniform
$W \in \mathbb{F}_2^d$ (`sec:neuralexp`). -/
def expPredProb {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (P : (S → ZMod 2) → PMF (Fin k → ZMod 2)) : ℝ :=
  ∑ w : Fin d → ZMod 2, ((2 ^ d : ℕ) : ℝ)⁻¹ * (P (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal
lemma expPredProb_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (P : (S → ZMod 2) → PMF (Fin k → ZMod 2)) : expPredProb T v S P = ∑ w : Fin d → ZMod 2,
      ((2 ^ d : ℕ) : ℝ)⁻¹ * (P (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal := by rfl

/-- Bits used by predictor `P`: $k + \log_2 \mathbb{E}_W[P(TW \mid B_S W)]$ (eq. (15)). -/
def bitsUsed {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (P : (S → ZMod 2) → PMF (Fin k → ZMod 2)) : ℝ :=
  (k : ℝ) + Real.logb 2 (expPredProb T v S P)
lemma bitsUsed_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (P : (S → ZMod 2) → PMF (Fin k → ZMod 2)) :
    bitsUsed T v S P = (k : ℝ) + Real.logb 2 (expPredProb T v S P) := by rfl

/-- Pooled expected target probability across a finite bank family `ι` with weights `μ`. -/
def pooledExpPredProb {ι : Type*} [Fintype ι] (μ : PMF ι) {k : ℕ} {d J : ι → ℕ}
    (T : ∀ i, Matrix (Fin k) (Fin (d i)) (ZMod 2)) (v : ∀ i, Fin (J i) → Fin (d i) → ZMod 2)
    (S : ∀ i, Finset (Fin (J i))) (P : ∀ i, (S i → ZMod 2) → PMF (Fin k → ZMod 2)) : ℝ :=
  ∑ i : ι, (μ i).toReal * expPredProb (T i) (v i) (S i) (P i)
lemma pooledExpPredProb_def {ι : Type*} [Fintype ι] (μ : PMF ι) {k : ℕ} {d J : ι → ℕ}
    (T : ∀ i, Matrix (Fin k) (Fin (d i)) (ZMod 2)) (v : ∀ i, Fin (J i) → Fin (d i) → ZMod 2)
    (S : ∀ i, Finset (Fin (J i))) (P : ∀ i, (S i → ZMod 2) → PMF (Fin k → ZMod 2)) :
    pooledExpPredProb μ T v S P =
      ∑ i : ι, (μ i).toReal * expPredProb (T i) (v i) (S i) (P i) := by rfl

/-- Pooled bits used $k + \log_2 \mathbb{E}[P(A^\star \mid \text{acquired})]$ over `(ι, μ)`. -/
def pooledBitsUsed {ι : Type*} [Fintype ι] (μ : PMF ι) {k : ℕ} {d J : ι → ℕ}
    (T : ∀ i, Matrix (Fin k) (Fin (d i)) (ZMod 2)) (v : ∀ i, Fin (J i) → Fin (d i) → ZMod 2)
    (S : ∀ i, Finset (Fin (J i))) (P : ∀ i, (S i → ZMod 2) → PMF (Fin k → ZMod 2)) : ℝ :=
  (k : ℝ) + Real.logb 2 (pooledExpPredProb μ T v S P)
lemma pooledBitsUsed_def {ι : Type*} [Fintype ι] (μ : PMF ι) {k : ℕ} {d J : ι → ℕ}
    (T : ∀ i, Matrix (Fin k) (Fin (d i)) (ZMod 2)) (v : ∀ i, Fin (J i) → Fin (d i) → ZMod 2)
    (S : ∀ i, Finset (Fin (J i))) (P : ∀ i, (S i → ZMod 2) → PMF (Fin k → ZMod 2)) :
    pooledBitsUsed μ T v S P = (k : ℝ) + Real.logb 2 (pooledExpPredProb μ T v S P) := by rfl

/-- Pooled bits delivered $k + \log_2 \mathbb{E}[2^{\rho(S) - k}]$ over `(ι, μ)` (eq. (15)). -/
def pooledBitsDelivered {ι : Type*} [Fintype ι] (μ : PMF ι) {k : ℕ} {d J : ι → ℕ}
    (T : ∀ i, Matrix (Fin k) (Fin (d i)) (ZMod 2)) (v : ∀ i, Fin (J i) → Fin (d i) → ZMod 2)
    (S : ∀ i, Finset (Fin (J i))) : ℝ := (k : ℝ) + Real.logb 2
  (∑ i : ι, (μ i).toReal * (2 : ℝ) ^ (-(k : ℤ) + (rho (T i) (v i) (S i) : ℤ)))
lemma pooledBitsDelivered_def {ι : Type*} [Fintype ι] (μ : PMF ι) {k : ℕ} {d J : ι → ℕ}
    (T : ∀ i, Matrix (Fin k) (Fin (d i)) (ZMod 2)) (v : ∀ i, Fin (J i) → Fin (d i) → ZMod 2)
    (S : ∀ i, Finset (Fin (J i))) : pooledBitsDelivered μ T v S = (k : ℝ) + Real.logb 2
      (∑ i : ι, (μ i).toReal * (2 : ℝ) ^ (-(k : ℤ) + (rho (T i) (v i) (S i) : ℤ))) := by rfl

/-- **Equation (15) expected-probability bound (`sec:neuralexp`)**: unconditionally for `P`,
$\mathbb{E}_W[P(TW \mid B_S W)] \le 2^{-k + \rho(S)}$ when $\mathrm{rank}(T) = k$. -/
theorem eq15_expPredProb_le {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (P : (S → ZMod 2) → PMF (Fin k → ZMod 2)) :
    expPredProb T v S P ≤ (2 : ℝ) ^ (-(k : ℤ) + (rho T v S : ℤ)) := by
  have hinner (z : S → ZMod 2) : ∑ w ∈ sourceFiber v S z, (P z (T *ᵥ w)).toReal ≤
      ((2 ^ (d - (Matrix.fromRows T (bankSubmatrix v S)).rank) : ℕ) : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (s := sourceFiber v S z) (t := targetFiberImage T v S z)
      (g := T.mulVec) fun _ hw ↦ by rw [targetFiberImage_def]; exact mem_image_of_mem _ hw,
      sum_congr rfl fun a ha ↦ by rw [sum_congr rfl fun w hw ↦ by rw [(mem_filter.mp hw).2],
        sum_const, nsmul_eq_mul, card_sourceFiber_filter_target T v S z ha], ← mul_sum]
    exact mul_le_of_le_one_right (by positivity)
      ((sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq (P z).sum_toReal_eq_one)
  rw [expPredProb_def, ← mul_sum, sum_univ_eq_sum_sourceFiber v S fun z w ↦ (P z (T *ᵥ w)).toReal]
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun z _ ↦ hinner z).trans_eq (by
    rw [sum_const, nsmul_eq_mul, card_image_bankSubmatrix v S])) (by positivity)).trans_eq ?_
  have hrk : (bankSubmatrix v S).rank + (d - (Matrix.fromRows T (bankSubmatrix v S)).rank) +
      (T.rank - rho T v S) = d := by
    have := rank_fromRows_ge_right T (bankSubmatrix v S)
    have := rank_fromRows_le_add T (bankSubmatrix v S)
    have : (Matrix.fromRows T (bankSubmatrix v S)).rank ≤ d := by
      simpa using Matrix.rank_le_card_width (Matrix.fromRows T (bankSubmatrix v S))
    rw [rho_def] at *; omega
  rw [show (2 : ℝ) ^ (-(k : ℤ) + (rho T v S : ℤ)) = ((2 ^ (T.rank - rho T v S) : ℕ) : ℝ)⁻¹ by
    rw [hT, show -(k : ℤ) + (rho T v S : ℤ) = -((k - rho T v S : ℕ) : ℤ) by
      have : rho T v S ≤ k := (rho_le_rank T v S).trans_eq hT; omega, zpow_neg, zpow_natCast]
    push_cast; rfl]
  push_cast; rw [show (2 : ℝ) ^ d = (2 : ℝ) ^ (bankSubmatrix v S).rank *
    (2 : ℝ) ^ (d - (Matrix.fromRows T (bankSubmatrix v S)).rank) *
    (2 : ℝ) ^ (T.rank - rho T v S) by rw [← pow_add, ← pow_add, hrk]]; field_simp

/-- **Equation (15) ruler bound (`sec:neuralexp`)**: under positivity $0 < \mathbb{E}[P(A^\star)]$,
$\text{bits used} \le \rho(S)$. -/
theorem eq15_bitsUsed_le_delivered {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (P : (S → ZMod 2) → PMF (Fin k → ZMod 2)) (hpos : 0 < expPredProb T v S P) :
    bitsUsed T v S P ≤ (rho T v S : ℝ) := by
  have hlog := logb_two_le_coding hpos (eq15_expPredProb_le hT v S P)
  rw [← Real.rpow_intCast, logb_two_rpow_coding] at hlog
  rw [bitsUsed_def]; push_cast at hlog; linarith

/-- **Equation (15) pooled ruler bound (`sec:neuralexp`)**: pooled across `(ι, μ)`,
$\text{bits used} \le \text{bits delivered}$. -/
theorem eq15_pooled_bitsUsed_le_delivered {ι : Type*} [Fintype ι] (μ : PMF ι) {k : ℕ}
    {d J : ι → ℕ} {T : ∀ i, Matrix (Fin k) (Fin (d i)) (ZMod 2)} (hT : ∀ i, (T i).rank = k)
    (v : ∀ i, Fin (J i) → Fin (d i) → ZMod 2) (S : ∀ i, Finset (Fin (J i)))
    (P : ∀ i, (S i → ZMod 2) → PMF (Fin k → ZMod 2)) (hpos : 0 < pooledExpPredProb μ T v S P) :
    pooledBitsUsed μ T v S P ≤ pooledBitsDelivered μ T v S := by
  rw [pooledBitsUsed_def, pooledBitsDelivered_def]
  exact add_le_add_right (logb_two_le_coding hpos <| sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (eq15_expPredProb_le (hT i) (v i) (S i) (P i))
      ENNReal.toReal_nonneg) _

/-- Exact geometric waiting-time series: for $0 < p \le 1$, $\sum_{m=0}^\infty (m + 1) p (1 - p)^m
= p^{-1}$. -/
theorem tsum_geom_waiting_time {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' m : ℕ, ((m : ℝ) + 1) * p * (1 - p) ^ m = p⁻¹ := by
  rcases eq_or_lt_of_le hp1 with rfl | _
  · rw [tsum_eq_single 0 fun m hm ↦ by simp [zero_pow hm]]; norm_num
  · have hnorm : ‖(1 - p : ℝ)‖ < 1 := by rw [Real.norm_of_nonneg (sub_nonneg.mpr hp1)]; linarith
    have hadd := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left p).add
      ((hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1) (by linarith)).mul_left p)
    rw [show (fun m : ℕ ↦ p * ((m : ℝ) * (1 - p) ^ m) + p * (1 - p) ^ m) =
        fun m : ℕ ↦ ((m : ℝ) + 1) * p * (1 - p) ^ m from funext fun _ ↦ by ring] at hadd
    refine hadd.tsum_eq.trans ?_; rw [show 1 - (1 - p) = p by ring]; field_simp [hp0.ne']; ring

private lemma cs_weighted_inv_le {α : Type*} [Fintype α] (w a b : α → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hab : ∀ x, 1 ≤ a x * b x)
    (hpos : 0 < ∑ x, w x * a x) : (∑ x, w x * a x)⁻¹ ≤ ∑ x, w x * b x := by
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset α)
    (fun x ↦ Real.sqrt (w x * a x)) (fun x ↦ Real.sqrt (w x * b x))
  have hlhs : 1 ≤ ∑ x, Real.sqrt (w x * a x) * Real.sqrt (w x * b x) := hw1.symm.trans_le <|
    sum_le_sum fun x _ ↦ by
      rw [← Real.sqrt_mul (mul_nonneg (hw x) (ha x))]
      exact (Real.sqrt_sq (hw x)).symm.trans_le <|
        Real.sqrt_le_sqrt <| by nlinarith [hab x, sq_nonneg (w x)]
  rw [sum_congr rfl fun x _ ↦ Real.sq_sqrt (mul_nonneg (hw x) (ha x)),
    sum_congr rfl fun x _ ↦ Real.sq_sqrt (mul_nonneg (hw x) (hb x))] at hcs
  exact (inv_le_iff_one_le_mul₀' hpos).mpr
    ((by nlinarith : 1 ≤ (∑ x, Real.sqrt (w x * a x) * Real.sqrt (w x * b x)) ^ 2).trans hcs)

private lemma rpow_sub_logb_cancel {k : ℕ} {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ ((k : ℝ) - ((k : ℝ) + Real.logb 2 x)) = x⁻¹ := by
  rw [show (k : ℝ) - ((k : ℝ) + Real.logb 2 x) = -Real.logb 2 x by ring,
    Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx]

/-- **Sampling verification lower bound (`sec:neuralexp`)**: sampling until acceptance takes
$\mathbb{E}[1 / P(A^\star \mid B_S W)] \ge 2^{k - \text{bits used}}$. -/
theorem sampling_expected_inv_ge {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (P : (S → ZMod 2) → PMF (Fin k → ZMod 2))
    (hP : ∀ w : Fin d → ZMod 2, 0 < (P (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal) :
    (2 : ℝ) ^ ((k : ℝ) - bitsUsed T v S P) ≤ ∑ w : Fin d → ZMod 2,
      ((2 ^ d : ℕ) : ℝ)⁻¹ * ((P (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal)⁻¹ := by
  have hpos : 0 < expPredProb T v S P :=
    sum_pos (fun w _ ↦ mul_pos (by positivity) (hP w)) ⟨0, mem_univ _⟩
  rw [bitsUsed_def, rpow_sub_logb_cancel hpos, expPredProb_def]
  exact cs_weighted_inv_le _ _ _ (fun _ ↦ by positivity) (by simp [sum_const])
    (fun w ↦ (hP w).le) (fun _ ↦ by positivity) (fun w ↦ (mul_inv_cancel₀ (hP w).ne').ge) hpos

/-- Pooled sampling verification lower bound over `(ι, μ)`. -/
theorem sampling_pooled_expected_inv_ge {ι : Type*} [Fintype ι] (μ : PMF ι) {k : ℕ}
    {d J : ι → ℕ} (T : ∀ i, Matrix (Fin k) (Fin (d i)) (ZMod 2))
    (v : ∀ i, Fin (J i) → Fin (d i) → ZMod 2) (S : ∀ i, Finset (Fin (J i)))
    (P : ∀ i, (S i → ZMod 2) → PMF (Fin k → ZMod 2))
    (hP : ∀ i (w : Fin (d i) → ZMod 2),
      0 < (P i (bankSubmatrix (v i) (S i) *ᵥ w) (T i *ᵥ w)).toReal) :
    (2 : ℝ) ^ ((k : ℝ) - pooledBitsUsed μ T v S P) ≤
      ∑ i : ι, (μ i).toReal * ∑ w : Fin (d i) → ZMod 2, ((2 ^ (d i) : ℕ) : ℝ)⁻¹ *
        ((P i (bankSubmatrix (v i) (S i) *ᵥ w) (T i *ᵥ w)).toReal)⁻¹ := by
  have hexp (i : ι) : 0 < expPredProb (T i) (v i) (S i) (P i) :=
    sum_pos (fun w _ ↦ mul_pos (by positivity) (hP i w)) ⟨0, mem_univ _⟩
  obtain ⟨i₀, hi₀⟩ := μ.support_nonempty
  have hpool : 0 < pooledExpPredProb μ T v S P := lt_of_lt_of_le
    (mul_pos (ENNReal.toReal_pos ((μ.mem_support_iff i₀).mp hi₀) (μ.apply_ne_top i₀)) (hexp i₀))
    (single_le_sum (fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hexp i).le) (mem_univ i₀))
  rw [pooledBitsUsed_def, rpow_sub_logb_cancel hpool, pooledExpPredProb_def]
  refine cs_weighted_inv_le _ _ _ (fun _ ↦ ENNReal.toReal_nonneg) μ.sum_toReal_eq_one
    (fun i ↦ (hexp i).le) (fun _ ↦ sum_nonneg fun _ _ ↦ by positivity) (fun i ↦ ?_) hpool
  have hsi := sampling_expected_inv_ge (T i) (v i) (S i) (P i) (hP i)
  rw [bitsUsed_def, rpow_sub_logb_cancel (hexp i)] at hsi
  exact (inv_le_iff_one_le_mul₀' (hexp i)).mp hsi

/-- Exact Bayesian target posterior $P^\star(a \mid z) = \mathbf{1}\{a \in T(B_S^{-1}(z))\}
2^{\rho(S) - \mathrm{rank}(T)}$ given source replies `z` on `S`. -/
def exactPosterior {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2)) (v : Fin J → Fin d → ZMod 2)
    (S : Finset (Fin J)) (z : S → ZMod 2) : PMF (Fin k → ZMod 2) :=
  if hne : (sourceFiber v S z).Nonempty then (sourceFiberPMF v S z hne).map T.mulVec
  else PMF.pure 0
lemma exactPosterior_def {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (z : S → ZMod 2) :
    exactPosterior T v S z = if hne : (sourceFiber v S z).Nonempty then
      (sourceFiberPMF v S z hne).map T.mulVec else PMF.pure 0 := by rfl
@[simp] lemma exactPosterior_apply_of_nonempty {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) {z : S → ZMod 2}
    (hne : (sourceFiber v S z).Nonempty) :
    exactPosterior T v S z = (sourceFiberPMF v S z hne).map T.mulVec := by
  rw [exactPosterior_def]; split_ifs; rfl

/-- Exact posterior attains `expPredProb = 2^(ρ(S) - k)`, `bitsUsed = ρ(S)`, and expected
inverse probability `2^(k - ρ(S))`. -/
theorem sampling_exact_posterior {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) :
    expPredProb T v S (exactPosterior T v S) = (2 : ℝ) ^ (-(k : ℤ) + (rho T v S : ℤ)) ∧
      bitsUsed T v S (exactPosterior T v S) = (rho T v S : ℝ) ∧
      ∑ w : Fin d → ZMod 2, ((2 ^ d : ℕ) : ℝ)⁻¹ *
          ((exactPosterior T v S (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal)⁻¹ =
        (2 : ℝ) ^ ((k : ℤ) - (rho T v S : ℤ)) := by
  have hpt (w : Fin d → ZMod 2) : (exactPosterior T v S (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal
      = (2 : ℝ) ^ (-(k : ℤ) + (rho T v S : ℤ)) := by
    have hne : (sourceFiber v S (bankSubmatrix v S *ᵥ w)).Nonempty :=
      ⟨w, (mem_sourceFiber v S _ w).mpr rfl⟩
    rw [exactPosterior_apply_of_nonempty T v S hne, map_mulVec_sourceFiberPMF, ite_eq_left_iff.mpr
      fun h ↦ absurd ((mem_targetFiberImage T v S _ _).mpr ⟨w, rfl, rfl⟩) h, hT,
      show -(k : ℤ) + (rho T v S : ℤ) = -((k - rho T v S : ℕ) : ℤ) by
        have : rho T v S ≤ k := (rho_le_rank T v S).trans_eq hT; omega, zpow_neg, zpow_natCast]
    push_cast; rfl
  have hexp : expPredProb T v S (exactPosterior T v S) =
      (2 : ℝ) ^ (-(k : ℤ) + (rho T v S : ℤ)) := by
    rw [expPredProb_def]; simp_rw [hpt, ← sum_mul, show ∑ _ : Fin d → ZMod 2,
      ((2 ^ d : ℕ) : ℝ)⁻¹ = 1 by simp [sum_const], one_mul]
  refine ⟨hexp, ?_, ?_⟩
  · rw [bitsUsed_def, hexp, ← Real.rpow_intCast, logb_two_rpow_coding]; push_cast; ring
  · simp_rw [hpt, ← sum_mul, show ∑ _ : Fin d → ZMod 2, ((2 ^ d : ℕ) : ℝ)⁻¹ = 1 by
      simp [sum_const], one_mul, ← zpow_neg, neg_add, neg_neg, sub_eq_add_neg]

namespace Proto

/-- Expected number of target verification calls `E[N | Θ = θ]` along a protocol. -/
def evcalls {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool) (G : DiscreteChannel Bool Bool) :
    Proto Θ Y Z → Θ → ℝ
  | .stop _, _ => 0
  | .verify y next, θ => 1 + ∑ b : Bool, (G (f θ y) b).toReal * evcalls f G (next b) θ
  | .call K next, θ => ∑ z : Z, (K θ z).toReal * evcalls f G (next z) θ
  | .rand μ next, θ => ∑ z : Z, (μ z).toReal * evcalls f G (next z) θ
@[simp] lemma evcalls_stop {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (out : Y) (θ : Θ) :
    evcalls (Z := Z) f G (.stop out) θ = 0 := by rfl
@[simp] lemma evcalls_verify {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (y : Y) (next : Bool → Proto Θ Y Z) (θ : Θ) :
    evcalls f G (.verify y next) θ =
      1 + ∑ b : Bool, (G (f θ y) b).toReal * evcalls f G (next b) θ := by rfl
@[simp] lemma evcalls_call {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (K : DiscreteChannel Θ Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    evcalls f G (.call K next) θ = ∑ z : Z, (K θ z).toReal * evcalls f G (next z) θ := by rfl
@[simp] lemma evcalls_rand {Θ Y Z : Type*} [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (μ : PMF Z) (next : Z → Proto Θ Y Z) (θ : Θ) :
    evcalls f G (.rand μ next) θ = ∑ z : Z, (μ z).toReal * evcalls f G (next z) θ := by rfl

/-- Prior-averaged expected target verification calls `E[N]`. -/
def pEvcalls {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) : ℝ :=
  ∑ θ : Θ, (q θ).toReal * t.evcalls f G θ
lemma pEvcalls_def {Θ Y Z : Type*} [Fintype Θ] [Fintype Z] (f : Θ → Y → Bool)
    (G : DiscreteChannel Bool Bool) (t : Proto Θ Y Z) (q : PMF Θ) :
    t.pEvcalls f G q = ∑ θ : Θ, (q θ).toReal * t.evcalls f G θ := by rfl

end Proto

/-- Target-only protocol verifying every candidate in `L` sequentially (terminating with fallback
`d₀` if none succeeds). -/
def verifyAllProto {Θ Y Z : Type*} (d₀ : Y) : List Y → Proto Θ Y Z
  | [] => .stop d₀
  | y :: rest => .verify y fun b ↦ if b then .stop y else verifyAllProto d₀ rest
lemma verifyAllProto_def {Θ Y Z : Type*} (d₀ : Y) (L : List Y) :
    verifyAllProto (Θ := Θ) (Z := Z) d₀ L = match L with
      | [] => .stop d₀
      | y :: rest => .verify y fun b ↦ if b then .stop y else verifyAllProto d₀ rest := by
  cases L <;> rfl
@[simp] lemma verifyAllProto_nil {Θ Y Z : Type*} (d₀ : Y) :
    verifyAllProto (Θ := Θ) (Z := Z) d₀ [] = .stop d₀ := by rfl
@[simp] lemma verifyAllProto_cons {Θ Y Z : Type*} (d₀ : Y) (y : Y) (rest : List Y) :
    verifyAllProto (Θ := Θ) (Z := Z) d₀ (y :: rest) =
      .verify y fun b ↦ if b then .stop y else verifyAllProto d₀ rest := by rfl

private lemma evcalls_verifyAllProto_targetAcc {d k : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (d₀ : Fin k → ZMod 2) : ∀ (L : List (Fin k → ZMod 2)) (w : Fin d → ZMod 2),
      (verifyAllProto (Θ := Fin d → ZMod 2) (Z := ZMod 2) d₀ L).evcalls
        (targetAcc T) exactVerifier w = (verifyAllProto (Θ := Fin k → ZMod 2)
        (Z := ZMod 2) d₀ L).evcalls uniqAcc exactVerifier (T *ᵥ w)
  | [], _ => rfl
  | y :: rest, w => by
      simp only [verifyAllProto_cons, Proto.evcalls_verify, Fintype.sum_bool,
        exactVerifier_apply, targetAcc_def]
      by_cases h : uniqAcc (T *ᵥ w) y = true <;>
        simp [h, Bool.eq_false_iff, evcalls_verifyAllProto_targetAcc T d₀ rest w]

private lemma sum_evcalls_verifyAllProto {Y Z : Type*} [Fintype Z] [DecidableEq Y] (d₀ : Y) :
    ∀ L : List Y, L.Nodup → ∑ a ∈ L.toFinset, (verifyAllProto (Θ := Y) (Z := Z) d₀ L).evcalls
        uniqAcc exactVerifier a = (L.length : ℝ) * ((L.length : ℝ) + 1) / 2
  | [], _ => by simp
  | y :: rest, hnd => by
      obtain ⟨hy, hrest⟩ := List.nodup_cons.mp hnd; have hy_fin : y ∉ rest.toFinset := by simpa
      have hval : ∀ a ∈ rest.toFinset, (verifyAllProto (Θ := Y) (Z := Z) d₀ (y :: rest)).evcalls
          uniqAcc exactVerifier a = 1 + (verifyAllProto (Θ := Y) (Z := Z) d₀ rest).evcalls
          uniqAcc exactVerifier a := fun a ha ↦ by
        simp [uniqAcc_def, show a ≠ y from fun h ↦ hy_fin (h ▸ ha)]
      rw [List.toFinset_cons, sum_insert hy_fin, show (verifyAllProto (Θ := Y) (Z := Z) d₀
          (y :: rest)).evcalls uniqAcc exactVerifier y = 1 by simp [uniqAcc_def],
        sum_congr rfl hval, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
        List.toFinset_card_of_nodup hrest, sum_evcalls_verifyAllProto d₀ rest hrest,
        List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- **Ordered verification count on a fiber (`tab:curricula27`)**: enumerating the `2^(k - ρ(S))`
compatible targets without duplicates yields `(2^(k - ρ(S)) + 1) / 2` expected verifications under
the conditional fiber distribution. -/
theorem ordered_expected_verif_fiber {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)}
    (hT : T.rank = k) (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (d₀ : Fin k → ZMod 2) {z : S → ZMod 2} (hne : (sourceFiber v S z).Nonempty)
    {L : List (Fin k → ZMod 2)} (hnd : L.Nodup) (hset : L.toFinset = targetFiberImage T v S z) :
    (verifyAllProto (Θ := Fin d → ZMod 2) (Z := ZMod 2) d₀ L).pEvcalls
        (targetAcc T) exactVerifier (sourceFiberPMF v S z hne) =
      ((2 : ℝ) ^ (k - rho T v S) + 1) / 2 := by
  rw [Proto.pEvcalls_def]; simp_rw [evcalls_verifyAllProto_targetAcc T d₀ L]
  rw [sum_toReal_mul_comp_coding]
  simp only [map_mulVec_sourceFiberPMF, hT, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  rw [← mul_sum, ← hset, sum_evcalls_verifyAllProto d₀ L hnd, show L.length =
      2 ^ (k - rho T v S) by rw [← List.toFinset_card_of_nodup hnd, hset,
        card_targetFiberImage_of_rank hT v S z hne]]; push_cast; field_simp

/-- **Ordered verification count over uniform secrets (`tab:curricula27`)**: averaging over uniform
$W \in \mathbb{F}_2^d$ gives `(2^(k - ρ(S)) + 1) / 2` expected distinct verifications. -/
theorem ordered_expected_verif {d k J : ℕ} {T : Matrix (Fin k) (Fin d) (ZMod 2)} (hT : T.rank = k)
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J)) (d₀ : Fin k → ZMod 2)
    (L : (S → ZMod 2) → List (Fin k → ZMod 2))
    (hL : ∀ z : S → ZMod 2, (L z).Nodup ∧ (L z).toFinset = targetFiberImage T v S z) :
    ∑ w : Fin d → ZMod 2, ((2 ^ d : ℕ) : ℝ)⁻¹ * (verifyAllProto (Θ := Fin d → ZMod 2)
        (Z := ZMod 2) d₀ (L (bankSubmatrix v S *ᵥ w))).evcalls (targetAcc T) exactVerifier w =
      ((2 : ℝ) ^ (k - rho T v S) + 1) / 2 := by
  have hfib (z : S → ZMod 2) (hz : z ∈ (univ : Finset (Fin d → ZMod 2)).image
      (bankSubmatrix v S).mulVec) : (∑ w ∈ sourceFiber v S z, (verifyAllProto (Θ := Fin d →
      ZMod 2) (Z := ZMod 2) d₀ (L z)).evcalls (targetAcc T) exactVerifier w) =
      ((2 ^ (d - (bankSubmatrix v S).rank) : ℕ) : ℝ) * (((2 : ℝ) ^ (k - rho T v S) + 1) / 2) := by
    obtain ⟨w₀, _, rfl⟩ := mem_image.mp hz
    have hne : (sourceFiber v S (bankSubmatrix v S *ᵥ w₀)).Nonempty :=
      ⟨w₀, (mem_sourceFiber v S _ w₀).mpr rfl⟩
    have hpe := ordered_expected_verif_fiber hT v S d₀ hne (hL _).1 (hL _).2
    simp only [Proto.pEvcalls_def, sourceFiberPMF_apply, apply_ite ENNReal.toReal,
      ENNReal.toReal_zero, ENNReal.toReal_inv, ENNReal.toReal_natCast, ite_mul, zero_mul,
      sum_ite_mem, univ_inter] at hpe
    rw [← mul_sum] at hpe; rw [← hpe]; field_simp
  rw [← mul_sum, sum_univ_eq_sum_sourceFiber v S fun z w ↦ (verifyAllProto (Θ := Fin d → ZMod 2)
      (Z := ZMod 2) d₀ (L z)).evcalls (targetAcc T) exactVerifier w, sum_congr rfl hfib,
    sum_const, nsmul_eq_mul, card_image_bankSubmatrix v S]
  push_cast; rw [show (2 : ℝ) ^ d = (2 : ℝ) ^ (bankSubmatrix v S).rank *
    (2 : ℝ) ^ (d - (bankSubmatrix v S).rank) by rw [← pow_add, Nat.add_sub_cancel' (by
      simpa using Matrix.rank_le_card_width (bankSubmatrix v S))]]; field_simp

/-- Prefix marginal probability $P(a_{<m})$ under `P : PMF (Fin k → ZMod 2)`. -/
def prefixTargetProb {k : ℕ} (P : PMF (Fin k → ZMod 2)) (a : Fin k → ZMod 2) (m : ℕ) : ℝ :=
  ∑ b ∈ (univ.filter fun b : Fin k → ZMod 2 ↦ ∀ j : Fin k, j.1 < m → b j = a j), (P b).toReal
lemma prefixTargetProb_def {k : ℕ} (P : PMF (Fin k → ZMod 2)) (a : Fin k → ZMod 2) (m : ℕ) :
    prefixTargetProb P a m = ∑ b ∈ (univ.filter fun b : Fin k → ZMod 2 ↦
      ∀ j : Fin k, j.1 < m → b j = a j), (P b).toReal := by rfl
@[simp] lemma prefixTargetProb_zero {k : ℕ} (P : PMF (Fin k → ZMod 2))
    (a : Fin k → ZMod 2) : prefixTargetProb P a 0 = 1 := by
  rw [prefixTargetProb_def, show (univ.filter fun b : Fin k → ZMod 2 ↦
    ∀ j : Fin k, j.1 < 0 → b j = a j) = univ by ext; simp, P.sum_toReal_eq_one]
@[simp] lemma prefixTargetProb_self {k : ℕ} (P : PMF (Fin k → ZMod 2))
    (a : Fin k → ZMod 2) : prefixTargetProb P a k = (P a).toReal := by
  rw [prefixTargetProb_def, show (univ.filter fun b : Fin k → ZMod 2 ↦
    ∀ j : Fin k, j.1 < k → b j = a j) = {a} by ext; simp [funext_iff], sum_singleton]

private lemma prefixTargetProb_antitone {k : ℕ} (P : PMF (Fin k → ZMod 2)) (a : Fin k → ZMod 2)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : prefixTargetProb P a m₂ ≤ prefixTargetProb P a m₁ :=
  sum_le_sum_of_subset_of_nonneg (fun _ hb ↦ mem_filter.mpr ⟨mem_univ _, fun j hj ↦
    (mem_filter.mp hb).2 j (hj.trans_le hm)⟩) fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Autoregressive conditional probability $P(a_i \mid a_{<i})$ for `i : Fin k`. -/
def condTargetBitProb {k : ℕ} (P : PMF (Fin k → ZMod 2)) (a : Fin k → ZMod 2) (i : Fin k) : ℝ :=
  prefixTargetProb P a (i.1 + 1) / prefixTargetProb P a i.1
lemma condTargetBitProb_def {k : ℕ} (P : PMF (Fin k → ZMod 2)) (a : Fin k → ZMod 2) (i : Fin k) :
    condTargetBitProb P a i = prefixTargetProb P a (i.1 + 1) / prefixTargetProb P a i.1 := by rfl

/-- **Per-bit autoregressive Jensen inequality (`tab:perbit`)**: the per-bit uses sum to
$k + \mathbb{E}[\log_2 P(A^\star)] \le \text{bits used} = k + \log_2 \mathbb{E}[P(A^\star)]$. -/
theorem perBit_jensen {d k J : ℕ} (T : Matrix (Fin k) (Fin d) (ZMod 2))
    (v : Fin J → Fin d → ZMod 2) (S : Finset (Fin J))
    (P : (S → ZMod 2) → PMF (Fin k → ZMod 2))
    (hP : ∀ w : Fin d → ZMod 2, 0 < (P (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal) :
    ∑ i : Fin k, (1 + ∑ w : Fin d → ZMod 2, ((2 ^ d : ℕ) : ℝ)⁻¹ *
        Real.logb 2 (condTargetBitProb (P (bankSubmatrix v S *ᵥ w)) (T *ᵥ w) i)) =
      (k : ℝ) + ∑ w : Fin d → ZMod 2, ((2 ^ d : ℕ) : ℝ)⁻¹ *
        Real.logb 2 ((P (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal) ∧
    (k : ℝ) + ∑ w : Fin d → ZMod 2, ((2 ^ d : ℕ) : ℝ)⁻¹ *
        Real.logb 2 ((P (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal) ≤ bitsUsed T v S P := by
  have hsum_w (w : Fin d → ZMod 2) : ∑ i : Fin k, Real.logb 2 (condTargetBitProb
      (P (bankSubmatrix v S *ᵥ w)) (T *ᵥ w) i) =
      Real.logb 2 ((P (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal) := by
    set q := P (bankSubmatrix v S *ᵥ w); set a := T *ᵥ w
    have hpos_m : ∀ m ≤ k, 0 < prefixTargetProb q a m :=
      fun m hm ↦ lt_of_lt_of_le (by simpa [q, a] using hP w) (prefixTargetProb_antitone q a hm)
    simp_rw [show ∀ i : Fin k, Real.logb 2 (condTargetBitProb q a i) = Real.logb 2
        (prefixTargetProb q a (i.1 + 1)) - Real.logb 2 (prefixTargetProb q a i.1) from fun i ↦ by
      rw [condTargetBitProb_def, Real.logb, Real.logb, Real.logb,
        Real.log_div (hpos_m _ i.isLt).ne' (hpos_m _ i.isLt.le).ne', sub_div]]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ Real.logb 2 (prefixTargetProb q a (m + 1)) -
      Real.logb 2 (prefixTargetProb q a m)) k,
      sum_range_sub (fun m ↦ Real.logb 2 (prefixTargetProb q a m)) k]; simp
  refine ⟨by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sum_comm]; congr 1; exact sum_congr rfl fun w _ ↦ by rw [← mul_sum, hsum_w w], by
    have hj := logb_two_jensen (fun _ ↦ ((2 ^ d : ℕ) : ℝ)⁻¹) (fun w ↦
      (P (bankSubmatrix v S *ᵥ w) (T *ᵥ w)).toReal) (fun _ ↦ by positivity) (by simp [sum_const]) hP
    rw [bitsUsed_def, expPredProb_def]; linarith⟩

end RulerAndVerification

section LearningAndSemanticTransfer

private lemma pmf_toOuterMeasure_toReal {α : Type*} [Fintype α] (p : PMF α) (s : Set α)
    [DecidablePred (· ∈ s)] :
    (p.toOuterMeasure s).toReal = ∑ x ∈ univ.filter (· ∈ s), (p x).toReal := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun x _ ↦ by
    by_cases hx : x ∈ s <;> simp [hx, p.apply_ne_top x], sum_filter]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

private lemma card_filter_submodule {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (W : Submodule (ZMod 2) V) [DecidablePred (· ∈ W)] :
    (univ.filter fun x : V ↦ x ∈ W).card = 2 ^ Module.finrank (ZMod 2) W := by
  let _ : Fintype W := Fintype.ofFinite W
  rw [show (univ.filter fun x : V ↦ x ∈ W).card = Fintype.card W from card_bij (fun x hx ↦
      ⟨x, (mem_filter.mp hx).2⟩) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      fun ⟨x, hx⟩ _ ↦ ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card 2]

/-- Joint IID uniform distribution over `m` training vectors from `Xsub ≤ 𝔽₂ⁿ`. -/
def jointSamplePMF {n : ℕ} (Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)) (m : ℕ) :
    PMF (Fin m → Xsub) :=
  let _ : Fintype Xsub := Fintype.ofFinite Xsub
  PMF.pi fun _ : Fin m ↦ PMF.uniformFintype Xsub
lemma jointSamplePMF_def {n : ℕ} (Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)) (m : ℕ) :
    jointSamplePMF Xsub m =
      let _ : Fintype Xsub := Fintype.ofFinite Xsub
      PMF.pi fun _ : Fin m ↦ PMF.uniformFintype Xsub := by rfl
@[simp] lemma jointSamplePMF_apply {n ℓ : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) Xsub = ℓ) (m : ℕ) (xs : Fin m → Xsub) :
    (jointSamplePMF Xsub m xs).toReal = ((2 ^ (ℓ * m) : ℕ) : ℝ)⁻¹ := by
  let _ : Fintype Xsub := Fintype.ofFinite Xsub
  rw [jointSamplePMF_def, PMF.pi_apply, ENNReal.toReal_prod]
  simp [PMF.uniformFintype_apply, Module.card_eq_pow_finrank (K := ZMod 2) (V := Xsub),
    ZMod.card 2, hdim, ← inv_pow, ← pow_mul]

private lemma jointSamplePMF_prob_eq {n ℓ m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    [Fintype Xsub] (hdim : Module.finrank (ZMod 2) Xsub = ℓ) (s : Set (Fin m → Xsub))
    [DecidablePred (· ∈ s)] : ((jointSamplePMF Xsub m).toOuterMeasure s).toReal =
      ((univ.filter (· ∈ s)).card : ℝ) * ((2 ^ (ℓ * m) : ℕ) : ℝ)⁻¹ := by
  rw [pmf_toOuterMeasure_toReal, sum_congr rfl fun xs _ ↦ jointSamplePMF_apply hdim m xs,
    sum_const, nsmul_eq_mul]

/-- Subspace of `Xsub` spanned by `m` training samples (`app:learnlinear`). -/
def sampleSpan {n m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)} (xs : Fin m → Xsub) :
    Submodule (ZMod 2) Xsub := Submodule.span (ZMod 2) (Set.range xs)
lemma sampleSpan_def {n m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)} (xs : Fin m → Xsub) :
    sampleSpan xs = Submodule.span (ZMod 2) (Set.range xs) := by rfl
lemma sampleSpan_eq_top_iff {n m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (xs : Fin m → Xsub) : sampleSpan xs = ⊤ ↔
      Submodule.span (ZMod 2) (Set.range fun i ↦ (xs i : Fin n → ZMod 2)) = Xsub := by
  rw [← show (sampleSpan xs).map Xsub.subtype =
      Submodule.span (ZMod 2) (Set.range fun i ↦ (xs i : Fin n → ZMod 2)) by
    rw [sampleSpan_def, LinearMap.map_span, ← Set.range_comp]; rfl]
  refine ⟨fun h ↦ by rw [h, Submodule.map_top, Submodule.range_subtype], fun h ↦ eq_top_iff.mpr
    fun x _ ↦ by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (by rw [h]; exact x.2)
      exact Subtype.ext hyx ▸ hy⟩

private lemma card_dual_vanish_finset {n ℓ m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    [Fintype Xsub] (hdim : Module.finrank (ZMod 2) Xsub = ℓ) {φ : Module.Dual (ZMod 2) Xsub}
    (hφ : φ ≠ 0) : ((univ.filter fun xs : Fin m → Xsub ↦ ∀ i : Fin m, φ (xs i) = 0).card : ℝ) *
      ((2 ^ (ℓ * m) : ℕ) : ℝ)⁻¹ = (2 : ℝ) ^ (-(m : ℤ)) := by
  classical
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [show LinearMap.range φ = ⊤ from eq_top_iff.mpr fun c _ ↦ by
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Xsub, φ x₀ ≠ 0 := by
        by_contra h; push Not at h; exact hφ (LinearMap.ext h)
      exact ⟨(c * (φ x₀)⁻¹) • x₀, by simp [map_smul, smul_eq_mul, hx₀]⟩,
    finrank_top, Module.finrank_self, hdim] at hrn
  rw [show (univ.filter fun xs : Fin m → Xsub ↦ ∀ i : Fin m, φ (xs i) = 0) = Fintype.piFinset
      fun _ : Fin m ↦ univ.filter fun x : Xsub ↦ φ x = 0 by ext; simp [Fintype.mem_piFinset],
    Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    show (univ.filter fun x : Xsub ↦ φ x = 0).card = 2 ^ (ℓ - 1) by rw [show (univ.filter fun
      x : Xsub ↦ φ x = 0) = univ.filter (· ∈ LinearMap.ker φ) by ext; simp, card_filter_submodule,
      show Module.finrank (ZMod 2) (LinearMap.ker φ) = ℓ - 1 by omega], ← pow_mul, zpow_neg,
    zpow_natCast, show (2 : ℕ) ^ (ℓ * m) = 2 ^ ((ℓ - 1) * m) * 2 ^ m by rw [← pow_add,
      ← add_one_mul, Nat.sub_add_cancel (by omega)]]; push_cast; field_simp

/-- Each nonzero functional on `Xsub` vanishes on `m` uniform samples with prob. `2^(-m)`. -/
theorem thm14_dual_vanish_prob {n ℓ m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) Xsub = ℓ) {φ : Module.Dual (ZMod 2) Xsub} (hφ : φ ≠ 0) :
    ((jointSamplePMF Xsub m).toOuterMeasure
      {xs : Fin m → Xsub | ∀ i : Fin m, φ (xs i) = 0}).toReal = (2 : ℝ) ^ (-(m : ℤ)) := by
  classical
  let _ : Fintype Xsub := Fintype.ofFinite Xsub
  exact (jointSamplePMF_prob_eq hdim _).trans (card_dual_vanish_finset hdim hφ)

/-- **Proposition 14 union-of-hyperplanes bound (`app:learnlinear`)**:
$P(\widehat{\mathcal X} \ne \mathcal X) \le (2^\ell - 1) 2^{-m} < 2^{\ell - m}$. -/
theorem thm14_recovery_union_bound {n ℓ m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) Xsub = ℓ) :
    ((jointSamplePMF Xsub m).toOuterMeasure {xs : Fin m → Xsub | sampleSpan xs ≠ ⊤}).toReal ≤
        ((2 ^ ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ∧
      ((2 ^ ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) < (2 : ℝ) ^ ((ℓ : ℤ) - (m : ℤ)) := by
  classical
  let _ : Fintype Xsub := Fintype.ofFinite Xsub
  let _ := Finite.of_injective (α := Module.Dual (ZMod 2) Xsub) DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual (ZMod 2) Xsub) := Fintype.ofFinite _
  let nzDuals := (univ : Finset (Module.Dual (ZMod 2) Xsub)).erase 0
  have hsub : univ.filter (· ∈ {xs : Fin m → Xsub | sampleSpan xs ≠ ⊤}) ⊆ nzDuals.biUnion
      fun φ ↦ univ.filter fun xs : Fin m → Xsub ↦ ∀ i : Fin m, φ (xs i) = 0 := by
    intro xs hxs
    have hne : (sampleSpan xs).dualAnnihilator ≠ ⊥ := fun hb ↦ (by simpa using hxs :
        sampleSpan xs ≠ ⊤) (Submodule.eq_top_of_finrank_eq <| by
      have := Subspace.finrank_add_finrank_dualAnnihilator_eq (sampleSpan xs)
      rw [hb, finrank_bot, add_zero] at this; exact this)
    obtain ⟨φ, hφ_mem, hφ0⟩ := (Submodule.ne_bot_iff _).mp hne
    exact mem_biUnion.mpr ⟨φ, mem_erase.mpr ⟨hφ0, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, fun i ↦
      (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (sampleSpan xs) (xs i)).mpr
        (sampleSpan_def xs ▸ Submodule.subset_span (Set.mem_range_self i)) φ hφ_mem⟩⟩
  have hcard : nzDuals.card = 2 ^ ℓ - 1 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, Module.card_eq_pow_finrank (K := ZMod 2)
      (V := Module.Dual (ZMod 2) Xsub), ZMod.card 2, Subspace.dual_finrank_eq, hdim]
  refine ⟨(jointSamplePMF_prob_eq hdim _).trans_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <|
      (card_le_card hsub).trans card_biUnion_le) (by positivity)).trans_eq (by rw [Nat.cast_sum,
      sum_mul, sum_congr rfl fun φ hφ ↦ card_dual_vanish_finset hdim (mem_erase.mp hφ).1,
      sum_const, hcard, nsmul_eq_mul])), (mul_lt_mul_of_pos_right (show ((2 ^ ℓ - 1 : ℕ) : ℝ) <
      (2 : ℝ) ^ (ℓ : ℤ) by rw [Nat.cast_sub (Nat.one_le_pow ℓ 2 (by norm_num)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, zpow_natCast]; linarith) (by positivity)).trans_eq
      (by rw [← zpow_add₀ (by norm_num), sub_eq_add_neg])⟩

/-- **Proposition 14 sample complexity (`eq:sample`, eq. (32))**: if $\ell \le \ell_0$ and
$m \ge \ell_0 + \lceil \log_2(1/\delta) \rceil$, then $P(\widehat{\mathcal X} = \mathcal X) \ge
1 - \delta$. -/
theorem thm14_sample_complexity {n ℓ ℓ₀ m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) Xsub = ℓ) (hℓ : ℓ ≤ ℓ₀) {δ : ℝ} (hδ : 0 < δ)
    (hm : ℓ₀ + Nat.ceil (Real.logb 2 (1 / δ)) ≤ m) :
    1 - δ ≤ ((jointSamplePMF Xsub m).toOuterMeasure
        {xs : Fin m → Xsub | sampleSpan xs = ⊤}).toReal := by
  classical
  let _ : Fintype Xsub := Fintype.ofFinite Xsub
  have hpart : ((jointSamplePMF Xsub m).toOuterMeasure {xs : Fin m → Xsub | sampleSpan xs =
      ⊤}).toReal + ((jointSamplePMF Xsub m).toOuterMeasure {xs : Fin m → Xsub |
      sampleSpan xs ≠ ⊤}).toReal = 1 := by
    rw [pmf_toOuterMeasure_toReal, pmf_toOuterMeasure_toReal, show univ.filter (· ∈ {xs : Fin m →
      Xsub | sampleSpan xs ≠ ⊤}) = univ.filter (fun xs ↦ ¬ xs ∈ {xs : Fin m → Xsub |
      sampleSpan xs = ⊤}) by ext; simp, sum_filter_add_sum_filter_not,
      (jointSamplePMF Xsub m).sum_toReal_eq_one]
  have hpow_le : (2 : ℝ) ^ ((ℓ : ℤ) - (m : ℤ)) ≤ δ := by
    have h2 : (ℓ : ℝ) + Real.logb 2 (1 / δ) ≤ m := le_trans (add_le_add (Nat.cast_le.mpr hℓ)
      (Nat.le_ceil _)) (mod_cast hm)
    rw [← Real.rpow_intCast]; push_cast
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      rw [Real.logb, one_div, Real.log_inv, neg_div] at h2
      change (ℓ : ℝ) + -Real.logb 2 δ ≤ (m : ℝ) at h2; linarith)).trans_eq
      (Real.rpow_logb (by norm_num) (by norm_num) hδ)
  obtain ⟨_, hbd⟩ := thm14_recovery_union_bound (m := m) hdim; linarith

private lemma linearIndependent_fin_snoc_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {r : ℕ} (f : Fin r → V) (u : V) : LinearIndependent K (Fin.snoc f u) ↔
      LinearIndependent K f ∧ u ∉ Submodule.span K (Set.range f) := by
  refine ⟨fun h ↦ ⟨?_, fun hu ↦ ?_⟩, fun ⟨hf, hu⟩ ↦ Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  · simpa [Function.comp_def] using h.comp Fin.castSucc (Fin.castSucc_injective r)
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hu
    simpa using Fintype.linearIndependent_iff.mp h (Fin.snoc (α := fun _ ↦ K) c (-1))
      (by rw [Fin.sum_univ_castSucc]; simp [hc]) (Fin.last r)
  · rw [Fin.sum_univ_castSucc] at hg; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
    have hlast : g (Fin.last r) = 0 := by by_contra h0; exact hu ((show u = (-(g (Fin.last r))⁻¹)
        • ∑ i : Fin r, g i.castSucc • f i by rw [neg_smul, ← smul_neg,
        ← eq_neg_of_add_eq_zero_right hg, smul_smul, inv_mul_cancel₀ h0, one_smul]) ▸
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩)))
    exact Fin.lastCases hlast (Fintype.linearIndependent_iff.mp hf _ (by simpa [hlast] using hg))

private lemma card_linearIndependent_fin (m : ℕ) : ∀ r ≤ m,
    Nat.card {f : Fin r → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) f} =
      ∏ i ∈ range r, (2 ^ m - 2 ^ i)
  | 0, _ => by
      let _ : Unique {f : Fin 0 → (Fin m → ZMod 2) // LinearIndependent (ZMod 2) f} :=
        ⟨⟨0, linearIndependent_empty_type⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩; simp
  | r + 1, hrm => by
      classical
      let Sprev := univ.filter fun f : Fin r → (Fin m → ZMod 2) ↦ LinearIndependent (ZMod 2) f
      have hbij : (univ.filter fun g : Fin (r + 1) → Fin m → ZMod 2 ↦
          LinearIndependent (ZMod 2) g).card = (Sprev.sigma fun f ↦ univ.filter fun u : Fin m →
          ZMod 2 ↦ u ∉ Submodule.span (ZMod 2) (Set.range f)).card :=
        card_bij (fun g _ ↦ ⟨fun i ↦ g i.castSucc, g (Fin.last r)⟩) (fun g hg ↦ by
          obtain ⟨hf, hu⟩ := (linearIndependent_fin_snoc_iff _ _).mp ((funext (Fin.lastCases
            (by simp) fun _ ↦ by simp) : Fin.snoc (fun i ↦ g i.castSucc) (g (Fin.last r)) =
            g).symm ▸ (mem_filter.mp hg).2)
          exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hf⟩, mem_filter.mpr ⟨mem_univ _, hu⟩⟩)
          (fun _ _ _ _ h ↦ let ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
            funext (Fin.lastCases (eq_of_heq h2) fun i ↦ congrFun h1 i))
          fun ⟨f, u⟩ hfu ↦ ⟨Fin.snoc f u, mem_filter.mpr ⟨mem_univ _,
            (linearIndependent_fin_snoc_iff f u).mpr ⟨(mem_filter.mp (mem_sigma.mp hfu).1).2,
              (mem_filter.mp (mem_sigma.mp hfu).2).2⟩⟩, by ext <;> simp⟩
      have hfib (f : Fin r → (Fin m → ZMod 2)) (hf : f ∈ Sprev) : (univ.filter fun u : Fin m →
          ZMod 2 ↦ u ∉ Submodule.span (ZMod 2) (Set.range f)).card = 2 ^ m - 2 ^ r := by
        have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → ZMod 2)))
          fun u ↦ u ∈ Submodule.span (ZMod 2) (Set.range f)
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card 2, card_filter_submodule,
          finrank_span_eq_card (mem_filter.mp hf).2, Fintype.card_fin] at hpart; omega
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hbij, card_sigma, sum_congr rfl hfib,
        sum_const, smul_eq_mul, show Sprev.card = Nat.card {f : Fin r → (Fin m → ZMod 2) //
          LinearIndependent (ZMod 2) f} by rw [Nat.card_eq_fintype_card, Fintype.card_subtype],
        card_linearIndependent_fin m r (Nat.le_of_succ_le hrm), prod_range_succ]

/-- **Proposition 14 exact recovery probability when $m < \ell$ (`eq:spanexact`)**: zero. -/
theorem thm14_span_exact_lt {n ℓ m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) Xsub = ℓ) (hm : m < ℓ) :
    ((jointSamplePMF Xsub m).toOuterMeasure {xs : Fin m → Xsub | sampleSpan xs = ⊤}).toReal =
      0 := by
  classical
  let _ : Fintype Xsub := Fintype.ofFinite Xsub
  rw [pmf_toOuterMeasure_toReal, filter_eq_empty_iff.mpr fun xs _ htop ↦ ?_, sum_empty]
  have hle : Module.finrank (ZMod 2) Xsub ≤ m := by
    rw [← finrank_top (ZMod 2) Xsub, ← (by simpa using htop : sampleSpan xs = ⊤), sampleSpan_def,
      ← Fintype.range_linearCombination]
    exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun (ZMod 2))
  omega

/-- **Proposition 14 exact recovery probability when $\ell \le m$ (`eq:spanexact`, eq. (33))**:
$P(\widehat{\mathcal X} = \mathcal X) = \prod_{i=0}^{\ell-1} (1 - 2^{i - m})$. -/
theorem thm14_span_exact_ge {n ℓ m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) Xsub = ℓ) (hm : ℓ ≤ m) :
    ((jointSamplePMF Xsub m).toOuterMeasure {xs : Fin m → Xsub | sampleSpan xs = ⊤}).toReal =
      ∏ i ∈ range ℓ, (1 - (2 : ℝ) ^ ((i : ℤ) - (m : ℤ))) := by
  classical
  let _ : Fintype Xsub := Fintype.ofFinite Xsub
  let B := Module.finBasisOfFinrankEq (ZMod 2) Xsub hdim
  let E : (Fin m → Xsub) ≃ (Fin ℓ → (Fin m → ZMod 2)) :=
    ⟨fun xs r i ↦ B.equivFun (xs i) r, fun f i ↦ B.equivFun.symm fun r ↦ f r i,
      fun _ ↦ funext fun _ ↦ by simp,
      fun _ ↦ funext fun r ↦ funext fun _ ↦ congrFun (B.equivFun.apply_symm_apply _) r⟩
  have hiff (xs : Fin m → Xsub) : sampleSpan xs = ⊤ ↔ LinearIndependent (ZMod 2) (E xs) := by
    have hr1 : sampleSpan xs = ⊤ ↔ LinearMap.range
        (B.equivFun.toLinearMap.comp (Fintype.linearCombination (ZMod 2) xs)) = ⊤ := by
      rw [sampleSpan_def, ← Fintype.range_linearCombination (ZMod 2) xs, LinearMap.range_comp]
      exact ⟨fun h ↦ by rw [h, Submodule.map_top, LinearEquiv.range], fun h ↦ eq_top_iff.mpr
        fun x _ ↦ let ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (h.symm ▸ Submodule.mem_top :
          B.equivFun x ∈ _); (B.equivFun.injective hyx) ▸ hy⟩
    rw [hr1, show B.equivFun.toLinearMap.comp (Fintype.linearCombination (ZMod 2) xs) =
        (Matrix.of (E xs)).mulVecLin from by
      ext c r; simp [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, E,
        Pi.single_apply], linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
      show Set.range (E xs) = Set.range (Matrix.of (E xs)).row from rfl,
      ← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin]
    exact ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_fin_fun],
      fun h ↦ Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h.symm)⟩
  have hcard : (univ.filter (· ∈ {xs : Fin m → Xsub | sampleSpan xs = ⊤})).card =
      ∏ i ∈ range ℓ, (2 ^ m - 2 ^ i) := by
    rw [← card_linearIndependent_fin m ℓ hm, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_bij (fun xs _ ↦ E xs) (fun xs hxs ↦ mem_filter.mpr ⟨mem_univ _,
        (hiff xs).mp (by simpa using (mem_filter.mp hxs).2)⟩) (fun _ _ _ _ h ↦ E.injective h)
      fun f hf ↦ ⟨E.symm f, mem_filter.mpr ⟨mem_univ _, ((hiff (E.symm f)).mpr
        (by simpa using (mem_filter.mp hf).2))⟩, E.apply_symm_apply f⟩
  rw [jointSamplePMF_prob_eq hdim, hcard, show ((∏ i ∈ range ℓ, (2 ^ m - 2 ^ i) : ℕ) : ℝ) =
      ∏ i ∈ range ℓ, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) from (Nat.cast_prod _ _).trans <| prod_congr
      rfl fun i hi ↦ by rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num)
        ((mem_range.mp hi).le.trans hm))]; push_cast; rfl,
    show ((2 ^ (ℓ * m) : ℕ) : ℝ) = ∏ _i ∈ range ℓ, (2 : ℝ) ^ m by
      rw [prod_const, card_range, ← pow_mul, mul_comm]; push_cast; rfl,
    ← div_eq_mul_inv, ← prod_div_distrib]
  exact prod_congr rfl fun i _ ↦ by
    rw [sub_div, div_self (by positivity), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]

/-- **Proposition 14 exact recovery probability (`eq:spanexact`, eq. (33))**:
`0` for `m < ℓ`, and $\prod_{i=0}^{\ell-1}(1 - 2^{i-m})$ for `ℓ ≤ m`. -/
theorem thm14_span_exact {n ℓ m : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) Xsub = ℓ) :
    ((jointSamplePMF Xsub m).toOuterMeasure {xs : Fin m → Xsub | sampleSpan xs = ⊤}).toReal =
      if m < ℓ then 0 else ∏ i ∈ range ℓ, (1 - (2 : ℝ) ^ ((i : ℤ) - (m : ℤ))) := by
  split_ifs with hm <;> [exact thm14_span_exact_lt hdim hm;
    exact thm14_span_exact_ge hdim (le_of_not_gt hm)]

/-- Learned target matrix `T_Γ` formed from the first `k` coordinates of `Γ` (`app:learnlinear`). -/
def learnedTarget {k J ℓ : ℕ} (Γ : Fin ℓ → Fin (k + J) → ZMod 2) :
    Matrix (Fin k) (Fin ℓ) (ZMod 2) := Matrix.of fun i r ↦ Γ r (Fin.castAdd J i)
lemma learnedTarget_def {k J ℓ : ℕ} (Γ : Fin ℓ → Fin (k + J) → ZMod 2) :
    learnedTarget Γ = Matrix.of fun i r ↦ Γ r (Fin.castAdd J i) := by rfl
@[simp] lemma learnedTarget_apply {k J ℓ : ℕ} (Γ : Fin ℓ → Fin (k + J) → ZMod 2)
    (i : Fin k) (r : Fin ℓ) : learnedTarget Γ i r = Γ r (Fin.castAdd J i) := by rfl

/-- Learned linear source bank `v_Γ` formed from the last `J` coordinates of `Γ`. -/
def learnedBank {k J ℓ : ℕ} (Γ : Fin ℓ → Fin (k + J) → ZMod 2) : Fin J → Fin ℓ → ZMod 2 :=
  fun j r ↦ Γ r (Fin.natAdd k j)
lemma learnedBank_def {k J ℓ : ℕ} (Γ : Fin ℓ → Fin (k + J) → ZMod 2) :
    learnedBank Γ = fun j r ↦ Γ r (Fin.natAdd k j) := by rfl
@[simp] lemma learnedBank_apply {k J ℓ : ℕ} (Γ : Fin ℓ → Fin (k + J) → ZMod 2)
    (j : Fin J) (r : Fin ℓ) : learnedBank Γ j r = Γ r (Fin.natAdd k j) := by rfl

/-- Projection onto the `k` target coordinates of `𝔽₂^{k+J}`. -/
def projT (k J : ℕ) : (Fin (k + J) → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
  ⟨⟨fun x i ↦ x (Fin.castAdd J i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
lemma projT_def (k J : ℕ) : (projT k J : (Fin (k + J) → ZMod 2) → (Fin k → ZMod 2)) =
    fun x i ↦ x (Fin.castAdd J i) := by rfl
@[simp] lemma projT_apply (k J : ℕ) (x : Fin (k + J) → ZMod 2) (i : Fin k) :
    projT k J x i = x (Fin.castAdd J i) := by rfl

/-- Projection onto the `S` source coordinates of `𝔽₂^{k+J}`. -/
def projS {k J : ℕ} (S : Finset (Fin J)) : (Fin (k + J) → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
  ⟨⟨fun x j ↦ x (Fin.natAdd k j.1), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
lemma projS_def {k J : ℕ} (S : Finset (Fin J)) :
    (projS S : (Fin (k + J) → ZMod 2) → (S → ZMod 2)) = fun x j ↦ x (Fin.natAdd k j.1) := by rfl
@[simp] lemma projS_apply {k J : ℕ} (S : Finset (Fin J)) (x : Fin (k + J) → ZMod 2) (j : S) :
    projS S x j = x (Fin.natAdd k j.1) := by rfl

/-- Joint projection onto `(target, S-source)` coordinates of `𝔽₂^{k+J}`. -/
def projTS {k J : ℕ} (S : Finset (Fin J)) :
    (Fin (k + J) → ZMod 2) →ₗ[ZMod 2] ((Fin k → ZMod 2) × (S → ZMod 2)) :=
  (projT k J).prod (projS S)
lemma projTS_def {k J : ℕ} (S : Finset (Fin J)) :
    projTS S = (projT k J).prod (projS S) := by rfl
@[simp] lemma projTS_apply {k J : ℕ} (S : Finset (Fin J)) (x : Fin (k + J) → ZMod 2) :
    projTS S x = (projT k J x, projS S x) := by rfl

private noncomputable def basisEquivSubmodule {n ℓ : ℕ}
    {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)} {Γ : Fin ℓ → Fin n → ZMod 2}
    (hli : LinearIndependent (ZMod 2) Γ) (hspan : Submodule.span (ZMod 2) (Set.range Γ) = Xsub) :
    (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] Xsub :=
  LinearEquiv.ofBijective ((Fintype.linearCombination (ZMod 2) Γ).codRestrict Xsub fun α ↦ by
      rw [← hspan, ← Fintype.range_linearCombination]; exact LinearMap.mem_range_self _ α)
    ⟨fun α₁ α₂ h ↦ funext fun r ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (α₁ - α₂)
        (by have h0 : Fintype.linearCombination (ZMod 2) Γ (α₁ - α₂) = 0 := by
              rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
            rw [Fintype.linearCombination_apply] at h0; exact h0) r),
      fun ⟨_, hx⟩ ↦ by rw [← hspan, ← Fintype.range_linearCombination (ZMod 2) Γ] at hx; obtain
        ⟨α, hα⟩ := hx; exact ⟨α, Subtype.ext hα⟩⟩

/-- Representing points of `Xsub` in any basis `Γ` turns uniform latent `α ∈ 𝔽₂^ℓ` into uniform
vectors on `Xsub` (`app:learnlinear`). -/
theorem learned_uniform_eq {k J ℓ : ℕ} {Xsub : Submodule (ZMod 2) (Fin (k + J) → ZMod 2)}
    {Γ : Fin ℓ → Fin (k + J) → ZMod 2} (hli : LinearIndependent (ZMod 2) Γ)
    (hspan : Submodule.span (ZMod 2) (Set.range Γ) = Xsub) :
    (PMF.uniformFintype (Fin ℓ → ZMod 2)).map
        (fun α ↦ Fin.append (learnedTarget Γ *ᵥ α) (fun j ↦ learnedBank Γ j ⬝ᵥ α)) =
      (@PMF.uniformFintype Xsub (Fintype.ofFinite Xsub) ⟨0⟩).map Subtype.val := by
  classical
  let _ : Fintype Xsub := Fintype.ofFinite Xsub; let e := basisEquivSubmodule hli hspan
  have hmap : (fun α ↦ Fin.append (learnedTarget Γ *ᵥ α) (fun j ↦ learnedBank Γ j ⬝ᵥ α)) =
      Subtype.val ∘ e := funext fun α ↦ by
    ext c; change _ = Fintype.linearCombination (ZMod 2) Γ α c
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) c <;>
      simp [Fintype.linearCombination_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
  have he : (PMF.uniformFintype (Fin ℓ → ZMod 2)).map e = PMF.uniformFintype Xsub := by
    ext y; rw [PMF.map_apply, tsum_fintype, sum_eq_single (e.symm y)]
    · simp [PMF.uniformFintype_apply, Fintype.card_congr e.toEquiv]
    · intro α _ hα; simp [show y ≠ e α from fun h ↦ hα (e.eq_symm_apply.mpr h.symm)]
    · exact fun h ↦ absurd (mem_univ _) h
  rw [hmap, ← PMF.map_comp, he]

private def prodFinEquiv {k J : ℕ} {S : Finset (Fin J)} :
    ((Fin k → ZMod 2) × (S → ZMod 2)) ≃ₗ[ZMod 2] (Fin k ⊕ S → ZMod 2) where
  toFun p := Sum.elim p.1 p.2; invFun f := (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
  left_inv _ := by ext <;> simp
  right_inv _ := by ext x; cases x <;> simp
  map_add' _ _ := by ext x; cases x <;> simp
  map_smul' _ _ := by ext x; cases x <;> simp

private lemma projT_comp_lc {k J ℓ : ℕ} (Γ : Fin ℓ → Fin (k + J) → ZMod 2) :
    (projT k J).comp (Fintype.linearCombination (ZMod 2) Γ) = (learnedTarget Γ).mulVecLin := by
  ext; simp [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma projTS_comp_lc {k J ℓ : ℕ} (Γ : Fin ℓ → Fin (k + J) → ZMod 2)
    (S : Finset (Fin J)) : (prodFinEquiv (k := k) (S := S)).toLinearMap.comp
        ((projTS S).comp (Fintype.linearCombination (ZMod 2) Γ)) =
      (Matrix.fromRows (learnedTarget Γ) (bankSubmatrix (learnedBank Γ) S)).mulVecLin := by
  ext α x; cases x <;> simp [prodFinEquiv, Fintype.linearCombination_apply,
    Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma rank_eq_finrank_map_of_comp {n m : ℕ} {ι : Type*}
    {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)} {Γ : Fin m → Fin n → ZMod 2}
    (hspan : Submodule.span (ZMod 2) (Set.range Γ) = Xsub)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (L : (Fin n → ZMod 2) →ₗ[ZMod 2] V)
    (M : Matrix ι (Fin m) (ZMod 2)) (e : V ≃ₗ[ZMod 2] (ι → ZMod 2))
    (hcomp : e.toLinearMap.comp (L.comp (Fintype.linearCombination (ZMod 2) Γ)) = M.mulVecLin) :
    M.rank = Module.finrank (ZMod 2) (Submodule.map L Xsub) := by
  rw [← hspan, ← Fintype.range_linearCombination (ZMod 2) Γ, ← LinearMap.range_comp,
    ← e.finrank_map_eq, ← LinearMap.range_comp, hcomp, Matrix.range_mulVecLin,
    Matrix.rank_eq_finrank_span_cols]

/-- For ANY spanning set `Γ` of `Xsub`, `rho (learnedTarget Γ) (learnedBank Γ) S` equals the
coordinate-projection rank combination depending solely on `Xsub` (`app:learnlinear`). -/
theorem learned_rho_eq_finrank_proj {k J ℓ : ℕ}
    {Xsub : Submodule (ZMod 2) (Fin (k + J) → ZMod 2)} {Γ : Fin ℓ → Fin (k + J) → ZMod 2}
    (hspan : Submodule.span (ZMod 2) (Set.range Γ) = Xsub) (S : Finset (Fin J)) :
    rho (learnedTarget Γ) (learnedBank Γ) S =
      Module.finrank (ZMod 2) (Submodule.map (projT k J) Xsub) +
        Module.finrank (ZMod 2) (Submodule.map (projS S) Xsub) -
        Module.finrank (ZMod 2) (Submodule.map (projTS S) Xsub) :=
  by rw [rho_def, rank_eq_finrank_map_of_comp hspan (projT k J) _ (LinearEquiv.refl _ _)
      (projT_comp_lc Γ), rank_eq_finrank_map_of_comp hspan (projS S) _ (LinearEquiv.refl _ _)
      (by ext; simp [Fintype.linearCombination_apply, dotProduct, Pi.single_apply]),
    rank_eq_finrank_map_of_comp hspan (projTS S) _ prodFinEquiv (projTS_comp_lc Γ S)]

/-- On any basis `Γ` spanning `Xsub` of dimension `ℓ` with target rank `k`,
`(learnedTarget Γ).rank = k` and `nuisanceDim (learnedTarget Γ) (learnedBank Γ) = ℓ - k`. -/
theorem learned_rank_and_nuisanceDim {k J ℓ : ℕ}
    {Xsub : Submodule (ZMod 2) (Fin (k + J) → ZMod 2)} (hdim : Module.finrank (ZMod 2) Xsub = ℓ)
    {Γ : Fin ℓ → Fin (k + J) → ZMod 2} (hspan : Submodule.span (ZMod 2) (Set.range Γ) = Xsub)
    (hT : Module.finrank (ZMod 2) (Submodule.map (projT k J) Xsub) = k) :
    (learnedTarget Γ).rank = k ∧ nuisanceDim (learnedTarget Γ) (learnedBank Γ) = ℓ - k := by
  have hrk : (learnedTarget Γ).rank = k :=
    (rank_eq_finrank_map_of_comp hspan (projT k J) _ (LinearEquiv.refl _ _)
      (projT_comp_lc Γ)).trans hT
  have hjoint : jointSpace (learnedTarget Γ) (learnedBank Γ) = Submodule.span (ZMod 2)
      (Set.range (Matrix.fromRows (learnedTarget Γ) (bankSubmatrix (learnedBank Γ) univ)).row) := by
    rw [jointSpace_def, rowSpaceT_def, ← Submodule.span_union]; congr 1; ext y
    simp only [Set.mem_union, Set.mem_range, Sum.exists]
    exact ⟨Or.imp id fun ⟨j, hj⟩ ↦ ⟨⟨j, mem_univ j⟩,
        by change (bankSubmatrix _ _).row _ = y; rw [bankSubmatrix_row]; exact hj⟩,
      Or.imp id fun ⟨j, hj⟩ ↦ ⟨j.1,
        by change (bankSubmatrix _ _).row _ = y at hj; rw [bankSubmatrix_row] at hj; exact hj⟩⟩
  have hdim_j : Module.finrank (ZMod 2) (jointSpace (learnedTarget Γ) (learnedBank Γ)) = ℓ := by
    rw [hjoint, ← Matrix.rank_eq_finrank_span_row, rank_eq_finrank_map_of_comp hspan (projTS univ)
      _ prodFinEquiv (projTS_comp_lc Γ univ), (Submodule.equivMapOfInjective _ (fun _ _ hxy ↦
        funext (Fin.addCases (fun i ↦ congrFun (congrArg Prod.fst hxy) i) fun j ↦ congrFun
          (congrArg Prod.snd hxy) ⟨j, mem_univ j⟩)) Xsub).finrank_eq.symm.trans hdim]
  exact ⟨hrk, by rw [nuisanceDim_eq_sub_rank, hdim_j, hrk]⟩

private def dualCoordEquiv (ℓ : ℕ) :
    (Fin ℓ → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin ℓ → ZMod 2) where
  toFun y := ⟨⟨(y ⬝ᵥ ·), dotProduct_add y⟩, fun _ _ ↦ by simp [dotProduct, mul_sum, mul_left_comm]⟩
  invFun φ r := φ (Pi.single r 1)
  left_inv _ := funext fun _ ↦ by classical simp [dotProduct, Pi.single_apply]
  right_inv φ := LinearMap.ext fun v ↦ by
    classical
    have hv : v = ∑ r : Fin ℓ, v r • Pi.single r (1 : ZMod 2) := by ext; simp [Pi.single_apply]
    change (fun r ↦ φ (Pi.single r 1)) ⬝ᵥ v = φ v
    (conv_rhs => rw [hv, map_sum]); simp [dotProduct, mul_comm, map_smul, smul_eq_mul]
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_dotProduct]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [dotProduct, mul_sum, mul_assoc]

private noncomputable def basisDualEquiv {n ℓ₁ ℓ₂ : ℕ}
    {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)} {Γ₁ : Fin ℓ₁ → Fin n → ZMod 2}
    (hli₁ : LinearIndependent (ZMod 2) Γ₁) (hspan₁ : Submodule.span (ZMod 2) (Set.range Γ₁) = Xsub)
    {Γ₂ : Fin ℓ₂ → Fin n → ZMod 2} (hli₂ : LinearIndependent (ZMod 2) Γ₂)
    (hspan₂ : Submodule.span (ZMod 2) (Set.range Γ₂) = Xsub) :
    (Fin ℓ₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin ℓ₂ → ZMod 2) :=
  ((dualCoordEquiv ℓ₁).trans (basisEquivSubmodule hli₁ hspan₁).symm.dualMap).trans
    ((basisEquivSubmodule hli₂ hspan₂).dualMap.trans (dualCoordEquiv ℓ₂).symm)

private lemma basisDualEquiv_coord {n ℓ₁ ℓ₂ : ℕ} {Xsub : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {Γ₁ : Fin ℓ₁ → Fin n → ZMod 2} (hli₁ : LinearIndependent (ZMod 2) Γ₁)
    (hspan₁ : Submodule.span (ZMod 2) (Set.range Γ₁) = Xsub) {Γ₂ : Fin ℓ₂ → Fin n → ZMod 2}
    (hli₂ : LinearIndependent (ZMod 2) Γ₂) (hspan₂ : Submodule.span (ZMod 2) (Set.range Γ₂) = Xsub)
    (c : Fin n) : basisDualEquiv hli₁ hspan₁ hli₂ hspan₂ (fun r₁ ↦ Γ₁ r₁ c) = fun r₂ ↦ Γ₂ r₂ c := by
  ext r₂; let e₁ := basisEquivSubmodule hli₁ hspan₁; let e₂ := basisEquivSubmodule hli₂ hspan₂
  let α := e₁.symm (e₂ (Pi.single r₂ 1))
  have h1 : (Fintype.linearCombination (ZMod 2) Γ₁ α) c = Γ₂ r₂ c := by
    change (e₁ α : Fin n → ZMod 2) c = _; rw [e₁.apply_symm_apply]
    change (Fintype.linearCombination (ZMod 2) Γ₂ (Pi.single r₂ 1)) c = _; simp
  rw [show basisDualEquiv hli₁ hspan₁ hli₂ hspan₂ (fun r₁ ↦ Γ₁ r₁ c) r₂ =
      (fun r₁ ↦ Γ₁ r₁ c) ⬝ᵥ α by simp [basisDualEquiv, dualCoordEquiv, e₁, e₂, α],
    ← h1, Fintype.linearCombination_apply, Finset.sum_apply]; simp [dotProduct, mul_comm]

/-- **Basis invariance of the linear-bank profile and QSP invariants (`app:learnlinear`)**:
any two bases `Γ₁, Γ₂` spanning `Xsub` induce the exact same `rho`, `rhoB`, `rank`, `nuisanceDim`,
`nuisanceCost`, and `qspHardCap` for all budgets and target gains simultaneously. -/
theorem learned_basis_invariant {k J ℓ₁ ℓ₂ : ℕ}
    {Xsub : Submodule (ZMod 2) (Fin (k + J) → ZMod 2)}
    {Γ₁ : Fin ℓ₁ → Fin (k + J) → ZMod 2} (hli₁ : LinearIndependent (ZMod 2) Γ₁)
    (hspan₁ : Submodule.span (ZMod 2) (Set.range Γ₁) = Xsub)
    {Γ₂ : Fin ℓ₂ → Fin (k + J) → ZMod 2} (hli₂ : LinearIndependent (ZMod 2) Γ₂)
    (hspan₂ : Submodule.span (ZMod 2) (Set.range Γ₂) = Xsub) :
    (∀ S, rho (learnedTarget Γ₁) (learnedBank Γ₁) S =
        rho (learnedTarget Γ₂) (learnedBank Γ₂) S) ∧
      (∀ b, rhoB (learnedTarget Γ₁) (learnedBank Γ₁) b =
        rhoB (learnedTarget Γ₂) (learnedBank Γ₂) b) ∧
      (learnedTarget Γ₁).rank = (learnedTarget Γ₂).rank ∧
      nuisanceDim (learnedTarget Γ₁) (learnedBank Γ₁) =
        nuisanceDim (learnedTarget Γ₂) (learnedBank Γ₂) ∧
      (∀ κ, nuisanceCost (learnedTarget Γ₁) (learnedBank Γ₁) κ =
        nuisanceCost (learnedTarget Γ₂) (learnedBank Γ₂) κ) ∧
      (∀ κ, qspHardCap (learnedTarget Γ₁) (learnedBank Γ₁) κ =
        qspHardCap (learnedTarget Γ₂) (learnedBank Γ₂) κ) := by
  set T₁ := learnedTarget Γ₁; set v₁ := learnedBank Γ₁
  set T₂ := learnedTarget Γ₂; set v₂ := learnedBank Γ₂
  have hrho (S) : rho T₁ v₁ S = rho T₂ v₂ S := by
    rw [learned_rho_eq_finrank_proj hspan₁ S, learned_rho_eq_finrank_proj hspan₂ S]
  have hrhoB (b) : rhoB T₁ v₁ b = rhoB T₂ v₂ b := by
    rw [rhoB_def, rhoB_def]; exact sup'_congr ⟨∅, by simp⟩ rfl fun S _ ↦ hrho S
  let Φ := basisDualEquiv hli₁ hspan₁ hli₂ hspan₂
  have hΦ_row : Φ ∘ T₁.row = T₂.row := funext fun i ↦ by
    simpa [T₁, T₂, learnedTarget_def] using
      basisDualEquiv_coord hli₁ hspan₁ hli₂ hspan₂ (Fin.castAdd J i)
  have hΦ_bank : Φ ∘ v₁ = v₂ := funext fun j ↦
    basisDualEquiv_coord hli₁ hspan₁ hli₂ hspan₂ (Fin.natAdd k j)
  have hmap_row : Submodule.map Φ.toLinearMap (rowSpaceT T₁) = rowSpaceT T₂ := by
    rw [rowSpaceT_def, rowSpaceT_def, LinearMap.map_span, ← Set.range_comp]
    simp only [LinearEquiv.coe_coe, hΦ_row]
  let Φbar : ((Fin ℓ₁ → ZMod 2) ⧸ rowSpaceT T₁) ≃ₗ[ZMod 2]
      ((Fin ℓ₂ → ZMod 2) ⧸ rowSpaceT T₂) := Submodule.Quotient.equiv _ _ Φ hmap_row
  have hΦbar_vBar (j : Fin J) : Φbar (vBar T₁ v₁ j) = vBar T₂ v₂ j := by
    rw [vBar_apply, vBar_apply]; exact congrArg (rowSpaceT T₂).mkQ (congrFun hΦ_bank j)
  have hmap_joint : Submodule.map Φ.toLinearMap (jointSpace T₁ v₁) = jointSpace T₂ v₂ := by
    rw [jointSpace_def, jointSpace_def, Submodule.map_sup, hmap_row, LinearMap.map_span,
      ← Set.range_comp]; simp only [LinearEquiv.coe_coe, hΦ_bank]
  have helig (U) : eligSet v₂ T₂ (U.map Φbar.toLinearMap) = eligSet v₁ T₁ U := by
    ext j; simp only [mem_eligSet, Submodule.mem_map, LinearEquiv.coe_coe, ← hΦbar_vBar j]
    exact ⟨fun ⟨_, hu, heq⟩ ↦ Φbar.injective heq ▸ hu, fun h ↦ ⟨_, h, rfl⟩⟩
  have hgain (U) : targetGain T₂ v₂ (U.map Φbar.toLinearMap) = targetGain T₁ v₁ U := by
    have hsp : Submodule.span (ZMod 2) (v₂ '' (eligSet v₁ T₁ U : Set (Fin J))) = Submodule.map
        Φ.toLinearMap (Submodule.span (ZMod 2) (v₁ '' (eligSet v₁ T₁ U : Set (Fin J)))) := by
      rw [LinearMap.map_span, Set.image_image]
      change _ = Submodule.span (ZMod 2) ((Φ ∘ v₁) '' _); rw [hΦ_bank]
    rw [targetGain_def, targetGain_def, helig, hsp, Φ.finrank_map_eq, Φbar.finrank_map_eq]
  have hgen (U) : U ∈ genSubspaces T₁ v₁ ↔ U.map Φbar.toLinearMap ∈ genSubspaces T₂ v₂ := by
    have hmap_sp (S : Finset (Fin J)) : Submodule.map Φbar.toLinearMap (Submodule.span (ZMod 2)
        (vBar T₁ v₁ '' (S : Set (Fin J)))) = Submodule.span (ZMod 2)
          (vBar T₂ v₂ '' (S : Set (Fin J))) := by
      rw [LinearMap.map_span, Set.image_image]
      exact congrArg (Submodule.span (ZMod 2)) (Set.image_congr fun j _ ↦ hΦbar_vBar j)
    rw [mem_genSubspaces_iff, mem_genSubspaces_iff]
    exact ⟨fun ⟨S, hS⟩ ↦ ⟨S, hS ▸ hmap_sp S⟩, fun ⟨S, hS⟩ ↦
      ⟨S, Submodule.map_injective_of_injective Φbar.injective (hS.trans (hmap_sp S).symm)⟩⟩
  have hcost (κ) : nuisanceCost T₁ v₁ κ = nuisanceCost T₂ v₂ κ := by
    rw [nuisanceCost_def, nuisanceCost_def]; congr 1; ext; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨U, hU, hκ, hdim⟩ ↦ ⟨U.map Φbar.toLinearMap, (hgen U).mp hU,
      (hgain U).symm ▸ hκ, (Φbar.finrank_map_eq U).trans hdim⟩, fun ⟨U', hU', hκ, hdim⟩ ↦ ?_⟩
    have hmapU : (U'.comap Φbar.toLinearMap).map Φbar.toLinearMap = U' :=
      Submodule.map_comap_eq_self
        (le_top.trans_eq (LinearMap.range_eq_top.mpr Φbar.surjective).symm)
    exact ⟨_, (hgen _).mpr (hmapU.symm ▸ hU'), by rwa [← hgain _, hmapU],
      by rwa [← Φbar.finrank_map_eq _, hmapU]⟩
  exact ⟨hrho, hrhoB,
    by rw [← finrank_rowSpaceT, ← finrank_rowSpaceT, ← hmap_row, Φ.finrank_map_eq],
    by rw [nuisanceDim_def, nuisanceDim_def, ← hmap_joint, ← hmap_row, Φ.finrank_map_eq,
      Φ.finrank_map_eq], hcost, fun κ ↦ by rw [qspHardCap_def, qspHardCap_def, hrhoB J, hcost κ]⟩

/-- **Proposition 14 simultaneous semantic transfer (`thm:learnlinear`, `app:learnlinear`)**:
with $m \ge \ell_0 + \lceil\log_2(1/\delta)\rceil$, exact span recovery holds with probability
$\ge 1 - \delta$, and on the single recovery event ANY empirical basis `Γ` yields invariant `rhoB`,
Theorem 9 accuracies, Theorem 10 QSP optimality, and Corollary 11 nuisance costs and hard caps. -/
theorem thm14_semantic_transfer {k J ℓ ℓ₀ m : ℕ}
    {Xsub : Submodule (ZMod 2) (Fin (k + J) → ZMod 2)} (hdim : Module.finrank (ZMod 2) Xsub = ℓ)
    (hT : Module.finrank (ZMod 2) (Submodule.map (projT k J) Xsub) = k)
    {Γ₀ : Fin ℓ → Fin (k + J) → ZMod 2} (hli₀ : LinearIndependent (ZMod 2) Γ₀)
    (hspan₀ : Submodule.span (ZMod 2) (Set.range Γ₀) = Xsub) (hℓ : ℓ ≤ ℓ₀) {δ : ℝ} (hδ : 0 < δ)
    (hm : ℓ₀ + Nat.ceil (Real.logb 2 (1 / δ)) ≤ m) :
    1 - δ ≤ ((jointSamplePMF Xsub m).toOuterMeasure
        {xs : Fin m → Xsub | sampleSpan xs = ⊤}).toReal ∧
      ∀ xs : Fin m → Xsub, sampleSpan xs = ⊤ → ∀ Γ : Fin ℓ → Fin (k + J) → ZMod 2,
        LinearIndependent (ZMod 2) Γ → Submodule.span (ZMod 2) (Set.range Γ) =
          Submodule.span (ZMod 2) (Set.range fun i ↦ (xs i : Fin (k + J) → ZMod 2)) →
        (learnedTarget Γ).rank = k ∧ nuisanceDim (learnedTarget Γ) (learnedBank Γ) = ℓ - k ∧
        (∀ S, rho (learnedTarget Γ) (learnedBank Γ) S =
          rho (learnedTarget Γ₀) (learnedBank Γ₀) S) ∧
        (∀ b, rhoB (learnedTarget Γ) (learnedBank Γ) b =
          rhoB (learnedTarget Γ₀) (learnedBank Γ₀) b) ∧
        (∀ b, rhoB (learnedTarget Γ) (learnedBank Γ) b = (genSubspaces (learnedTarget Γ)
          (learnedBank Γ)).sup fun U ↦ min (targetGain (learnedTarget Γ) (learnedBank Γ) U)
            (b - Module.finrank (ZMod 2) U)) ∧
        (∀ b n, sSup {x : ℝ | ∃ t : FixedProto (Fin ℓ → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
            t.RespectsBank (linearSourceBank (learnedBank Γ)) [] ∧ t.toProto.qdepth ≤ b ∧
            t.toProto.vdepth ≤ n ∧ x = t.toProto.pAcc (targetAcc (learnedTarget Γ)) exactVerifier
              (PMF.uniformFintype (Fin ℓ → ZMod 2))} = sSup {x : ℝ | ∃ t : FixedProto
            (Fin ℓ → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2), t.RespectsBank (linearSourceBank
              (learnedBank Γ₀)) [] ∧ t.toProto.qdepth ≤ b ∧ t.toProto.vdepth ≤ n ∧ x =
              t.toProto.pAcc (targetAcc (learnedTarget Γ₀)) exactVerifier
                (PMF.uniformFintype (Fin ℓ → ZMod 2))}) ∧
        (∀ C, sSup {x : ℝ | ∃ t : FixedProto (Fin ℓ → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2),
            t.RespectsBank (linearSourceBank (learnedBank Γ)) [] ∧ t.toProto.tdepth ≤ C ∧
            x = t.toProto.pAcc (targetAcc (learnedTarget Γ)) exactVerifier
              (PMF.uniformFintype (Fin ℓ → ZMod 2))} = sSup {x : ℝ | ∃ t : FixedProto
            (Fin ℓ → ZMod 2) (Fin k → ZMod 2) (Fin J) (ZMod 2), t.RespectsBank (linearSourceBank
              (learnedBank Γ₀)) [] ∧ t.toProto.tdepth ≤ C ∧ x = t.toProto.pAcc (targetAcc
              (learnedTarget Γ₀)) exactVerifier (PMF.uniformFintype (Fin ℓ → ZMod 2))}) ∧
        (∀ κ, nuisanceCost (learnedTarget Γ) (learnedBank Γ) κ =
          nuisanceCost (learnedTarget Γ₀) (learnedBank Γ₀) κ) ∧
        (∀ n, qspHardCap (learnedTarget Γ) (learnedBank Γ) (kappa k n) =
          qspHardCap (learnedTarget Γ₀) (learnedBank Γ₀) (kappa k n)) := by
  refine ⟨thm14_sample_complexity hdim hℓ hδ hm, fun xs htop Γ hli hsp ↦ ?_⟩
  have hspan : Submodule.span (ZMod 2) (Set.range Γ) = Xsub :=
    hsp.trans ((sampleSpan_eq_top_iff xs).mp htop)
  obtain ⟨hT_Γ, hnuis_Γ⟩ := learned_rank_and_nuisanceDim hdim hspan hT
  obtain ⟨hT_₀, _⟩ := learned_rank_and_nuisanceDim hdim hspan₀ hT
  obtain ⟨hrho, hrhoB, _, _, hcost, hcap⟩ := learned_basis_invariant hli hspan hli₀ hspan₀
  refine ⟨hT_Γ, hnuis_Γ, hrho, hrhoB, fun b ↦ thm10_qsp _ _ b, fun b n ↦ by
    rw [thm9_rect hT_Γ, thm9_rect hT_₀, hrhoB b], fun C ↦ by
    rw [thm9_total hT_Γ, thm9_total hT_₀]; exact sup'_congr (by simp) rfl fun b _ ↦ by
      rw [hrhoB b], hcost, fun n ↦ hcap (kappa k n)⟩

end LearningAndSemanticTransfer

end Papers.arxiv_2610_12211

end
