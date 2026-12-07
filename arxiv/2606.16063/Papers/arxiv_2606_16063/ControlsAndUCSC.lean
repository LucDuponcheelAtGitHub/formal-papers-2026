module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Contested Cluster
   Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint
   Satisfaction", arXiv:2606.16063, https://arxiv.org/abs/2606.16063. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.TwoCNF
public import CslibFrontier.Logics.Propositional.CSP.Boolean
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryGaussian
public import PaperLib.Computability.Complexity.PolynomialTime.Defs
public import PaperLib.Computability.Complexity.TwoSAT
public import Papers.arxiv_2606_16063.Defs
public import Papers.arxiv_2606_16063.PolyEnum
public import Papers.arxiv_2606_16063.XorGaussian
import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial Controls (XORSAT, 2-SAT), Safe Coordinate Exposers, UCSC, and Polymorphisms

Formalization of Sections 7 and 8 (`main.tex:352-412`) of Karthik Sheshadri, *Contested Cluster
Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint Satisfaction*
(`arXiv:2606.16063`).

## Main definitions

* `Papers.arxiv_2606_16063.XorSystem`, `XorSystem.solSet`, `XorSystem.solAffineSubspace`:
  linear systems over `ZMod 2` and their affine solution subspaces (`main.tex:356-360`).
* `Papers.arxiv_2606_16063.xorUnitProp`: local unit propagation for parity equations
  (`main.tex:366-368`).
* `Papers.arxiv_2606_16063.equalityChain`: the 2-SAT equality chain `F_n` (`main.tex:375-378`).
* `Papers.arxiv_2606_16063.SearchSCE`, `ParametricSCE`: polynomial-time search and parametric safe
  coordinate exposers (Definitions 8.1 and 8.2, `main.tex:385-393`).
* `Papers.arxiv_2606_16063.ResidualSelectorModel`, `ucsc`, `expectedUCSC`: residual selector model
  via `IsLocallyContested` and unavoidable contested selector cost (Definition 8.3,
  `main.tex:395-403`).
* `Papers.arxiv_2606_16063.threeSATSem`: the full 3-SAT Boolean constraint language.

## Main results

* `Papers.arxiv_2606_16063.XorSystem.solSet_eq_affine` and
  `Papers.arxiv_2606_16063.exists_xorsat_freeCoordinates`: affine normal form and free-variable
  bijective parameterization of satisfiable XORSAT systems (`main.tex:356-360,392`).
* `Papers.arxiv_2606_16063.xorsat_freeVar_locallySilent_witness`: Observation 7.1
  (`main.tex:366-368`), demonstrating that XORSAT free variables are non-backbone,
  cluster-addressing, `(1, 0)` cluster-frozen, yet locally silent for unit propagation.
* `Papers.arxiv_2606_16063.twoSAT_forcedFalse_iff`, `twoSAT_forcedTrue_iff`,
  `twoSAT_isNonBackbone_iff`: exact implication-graph characterization of 2-SAT backbone and
  non-backbone variables (`main.tex:372`).
* `Papers.arxiv_2606_16063.equalityChain_eval_iff`, `equalityChain_solSet_card`,
  `equalityChain_isNonBackbone`, `equalityChain_tv_zero`: exact properties of the 2-SAT chain
  `F_n` (`main.tex:375-379`).
* `Papers.arxiv_2606_16063.searchFromSCE_sound_complete`,
  `Papers.arxiv_2606_16063.searchFromSCEBounded_computableInPolyTime`,
  `Papers.arxiv_2606_16063.exists_polyTime_search_of_log_selector`,
  `Papers.arxiv_2606_16063.trivialSearchSCEOfSearch`,
  `Papers.arxiv_2606_16063.twoSATSearchSCE`,
  `Papers.arxiv_2606_16063.xorsatParametricSCE`: SCE polynomial-time search equivalence, 2-SAT
  zero-selector SCE, and XORSAT polynomial-time parametric SCE (`main.tex:385-393`).
* `Papers.arxiv_2606_16063.ucsc_antitone`, `ucsc_eq_zero_iff`, `exists_ucsc_attained`,
  `ucsc_eq_zero_of_empty_decisions`, `xorsat_ucsc_zero`: basic order, attainment, and vanishing
  theorems for `UCSC` (`main.tex:395-403`).
* `Papers.arxiv_2606_16063.xorsat_hasSchaeferPolymorphism` and
  `Papers.arxiv_2606_16063.threeSAT_not_hasSchaeferPolymorphism`: algebraic polymorphism
  separation between 3-XORSAT and full 3-SAT (`main.tex:407-412`).
-/

public section

namespace Papers.arxiv_2606_16063

open Cslib.Logic.PL
open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF ENNReal
open _root_.Computability
open PaperLib.Computability (boolToZMod2 boolToZMod2_xor)

section XORSATControl

/-- Convert between `ZMod 2` and `Bool` (`0 ↔ false`, `1 ↔ true`). -/
def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

@[simp]
theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> decide

@[simp]
theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  fin_cases x <;> rfl

/-- Equivalence between `ZMod 2` and `Bool`. -/
def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun := zmod2ToBool
  invFun := boolToZMod2
  left_inv := boolToZMod2_zmod2ToBool
  right_inv := zmod2ToBool_boolToZMod2

/-- A linear XORSAT system `A *ᵥ x = rhs` over `𝔽₂ = ZMod 2` (`main.tex:356`). -/
@[ext]
structure XorSystem (m n : ℕ) where
  /-- Parity constraint matrix over `ZMod 2`. -/
  A : Matrix (Fin m) (Fin n) (ZMod 2)
  /-- Right-hand side parity vector. -/
  rhs : Fin m → ZMod 2

/-- Solution set `{x | A *ᵥ x = rhs}` of an XORSAT linear system. -/
def XorSystem.solSet {m n : ℕ} (sys : XorSystem m n) : Set (Fin n → ZMod 2) :=
  {x | sys.A.mulVec x = sys.rhs}

/-- Satisfiability of an XORSAT linear system. -/
def XorSystem.Satisfiable {m n : ℕ} (sys : XorSystem m n) : Prop :=
  sys.solSet.Nonempty

/-- The solution set of a satisfiable XORSAT system with particular solution `x₀` is the affine
subspace `x₀ + ker A` (`main.tex:356-359`). -/
theorem XorSystem.solSet_eq_affine {m n : ℕ} (sys : XorSystem m n)
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ sys.solSet) :
    sys.solSet =
      (AffineSubspace.mk' x₀ (LinearMap.ker sys.A.mulVecLin) : Set (Fin n → ZMod 2)) := by
  ext x
  simp only [XorSystem.solSet, Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub]
  constructor
  · intro hx
    rw [hx, hx₀, sub_self]
  · intro hsub
    rw [hx₀] at hsub
    exact sub_eq_zero.mp hsub

/-- **Affine normal form and free-coordinate parameterization (`main.tex:360,392`)**: For any
satisfiable XORSAT system `A x = b` over `𝔽₂`, there exists a set `S ⊆ Fin n` of free coordinates
of size `dim(ker A)` and an affine decoder `decode : (S → ZMod 2) → (Fin n → ZMod 2)` that:
1. maps every assignment `τ : S → ZMod 2` to a solution extending `τ`;
2. recovers every solution `x ∈ solSet` uniquely from its restriction to `S`. -/
theorem exists_xorsat_freeCoordinates {m n : ℕ} (sys : XorSystem m n)
    (hsat : sys.Satisfiable) :
    ∃ (S : Finset (Fin n)) (decode : (S → ZMod 2) → (Fin n → ZMod 2)),
      S.card = Module.finrank (ZMod 2) (LinearMap.ker sys.A.mulVecLin) ∧
      (∀ τ, decode τ ∈ sys.solSet) ∧
      (∀ τ (i : S), decode τ i.1 = τ i) ∧
      (∀ x ∈ sys.solSet, decode (fun i ↦ x i.1) = x) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x₀, hx₀⟩ := hsat
  set W : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker sys.A.mulVecLin
  let ev : Fin n → Module.Dual (ZMod 2) W := fun i ↦ (LinearMap.proj i).comp W.subtype
  have hspan : Submodule.span (ZMod 2) (Set.range ev) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let p : (Fin n → ZMod 2) →ₗ[ZMod 2] W := W.projectionOnto W' hW'
    have hφ : φ = ∑ i : Fin n, φ (p (Pi.single i 1)) • ev i := by
      ext w
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, ev, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearMap.proj_apply]
      have hdecomp : w.1 = ∑ i : Fin n, w.1 i • Pi.single i (1 : ZMod 2) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hpw : p w.1 = w := Submodule.projectionOnto_apply_left hW' w
      calc
        φ w = φ (p w.1) := by rw [hpw]
        _ = φ (p (∑ i : Fin n, w.1 i • Pi.single i 1)) := by rw [← hdecomp]
        _ = ∑ i : Fin n, φ (p (Pi.single i 1)) * w.1 i := by
              simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [hφ]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs_sub, hspan_s, hind_s⟩ := exists_linearIndependent (ZMod 2) (Set.range ev)
  have hspan_top : Submodule.span (ZMod 2) s = ⊤ := hspan_s.trans hspan
  have hidx : ∀ f : s, ∃ i : Fin n, ev i = f.1 := fun f ↦ hs_sub f.2
  choose idx hidx_eq using hidx
  have hfin_s : s.Finite := (Set.finite_range ev).subset hs_sub
  let sFin : Finset (Module.Dual (ZMod 2) W) := hfin_s.toFinset
  have hidx_inj : Function.Injective idx := by
    intro f₁ f₂ h
    apply Subtype.ext
    rw [← hidx_eq f₁, ← hidx_eq f₂, h]
  let S : Finset (Fin n) := Finset.univ.image (fun f : sFin ↦ idx ⟨f.1, hfin_s.mem_toFinset.mp f.2⟩)
  have hScard_s : S.card = sFin.card := by
    have hinj : Function.Injective (fun f : sFin ↦ idx ⟨f.1, hfin_s.mem_toFinset.mp f.2⟩) := by
      intro f₁ f₂ h
      have hsub := hidx_inj h
      exact Subtype.ext (congrArg (Subtype.val : s → Module.Dual (ZMod 2) W) hsub)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  let bDual : Module.Basis s (ZMod 2) (Module.Dual (ZMod 2) W) :=
    Module.Basis.mk hind_s (by simpa only [Subtype.range_coe] using hspan_top.ge)
  have hfinrank_dual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W) = S.card := by
    rw [hScard_s]
    have hcard_eq : Fintype.card sFin = sFin.card := Fintype.card_coe sFin
    let eS : s ≃ sFin := Equiv.subtypeEquivRight fun _ ↦ hfin_s.mem_toFinset.symm
    let bFin : Module.Basis sFin (ZMod 2) (Module.Dual (ZMod 2) W) := bDual.reindex eS
    rw [Module.finrank_eq_card_basis bFin, hcard_eq]
  have hfinrank_W : Module.finrank (ZMod 2) W = S.card := by
    rw [← Subspace.dual_finrank_eq (K := ZMod 2) (V := W), hfinrank_dual]
  let res : W →ₗ[ZMod 2] (S → ZMod 2) := LinearMap.pi fun i : S ↦ ev i.1
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hS0 : ∀ i ∈ S, ev i w = 0 := fun i hi ↦ congr_fun hw ⟨i, hi⟩
    have hs0 : ∀ f ∈ s, f w = 0 := by
      intro f hf
      have hfFin : f ∈ sFin := hfin_s.mem_toFinset.mpr hf
      have hiS : idx ⟨f, hf⟩ ∈ S :=
        Finset.mem_image.mpr ⟨⟨f, hfFin⟩, Finset.mem_univ _, rfl⟩
      have hfeq : ev (idx ⟨f, hf⟩) = f := hidx_eq ⟨f, hf⟩
      rw [← hfeq]
      exact hS0 _ hiS
    have hall : ∀ φ : Module.Dual (ZMod 2) W, φ w = 0 := by
      intro φ
      have hmem : φ ∈ Submodule.span (ZMod 2) s := hspan_top ▸ Submodule.mem_top
      induction hmem using Submodule.span_induction with
      | mem x hx => exact hs0 x hx
      | zero => simp
      | add x y _ _ ihx ihy => simp [ihx, ihy]
      | smul a x _ ihx => simp [ihx]
    apply Subtype.ext
    funext j
    exact hall (ev j)
  have hres_surj : Function.Surjective res := by
    have hdim : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (S → ZMod 2) := by
      rw [hfinrank_W, Module.finrank_pi, Fintype.card_coe]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hres_inj
  let e : W ≃ₗ[ZMod 2] (S → ZMod 2) := LinearEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  let decode : (S → ZMod 2) → (Fin n → ZMod 2) :=
    fun τ ↦ x₀ + (e.symm (τ - fun i : S ↦ x₀ i.1)).1
  refine ⟨S, decode, hfinrank_W.symm, ?_, ?_, ?_⟩
  · intro τ
    rw [XorSystem.solSet, Set.mem_ofPred_eq, Matrix.mulVec_add]
    have hker : sys.A.mulVec (e.symm (τ - fun i : S ↦ x₀ i.1)).1 = 0 :=
      (e.symm (τ - fun i : S ↦ x₀ i.1)).2
    rw [hx₀, hker, add_zero]
  · intro τ i
    simp only [decode, Pi.add_apply]
    have happly : res (e.symm (τ - fun j : S ↦ x₀ j.1)) i = τ i - x₀ i.1 := by
      have heq := e.apply_symm_apply (τ - fun j : S ↦ x₀ j.1)
      exact congr_fun heq i
    change x₀ i.1 + res (e.symm (τ - fun j : S ↦ x₀ j.1)) i = τ i
    rw [happly, add_sub_cancel]
  · intro x hx
    have hsubW : x - x₀ ∈ W := by
      change sys.A.mulVec (x - x₀) = 0
      rw [Matrix.mulVec_sub, hx, hx₀, sub_self]
    have hres_eq : e ⟨x - x₀, hsubW⟩ = (fun i : S ↦ x i.1) - (fun i : S ↦ x₀ i.1) := by
      funext i
      rfl
    dsimp only [decode]
    rw [← hres_eq, e.symm_apply_apply]
    exact add_sub_cancel x₀ x

/-- Local unit propagation on an XORSAT linear system under a partial assignment `ρ`:
equation `r` forces variable `v` iff `A r v = 1` and every other variable `w ≠ v` occurring in
equation `r` (`A r w = 1`) is already assigned by `ρ` (`main.tex:366-368`). -/
def xorEqForces {m n : ℕ} (sys : XorSystem m n) (ρ : Fin n → Option (ZMod 2))
    (r : Fin m) (v : Fin n) : Bool :=
  decide (sys.A r v = 1 ∧ ∀ w : Fin n, w ≠ v → sys.A r w = 1 → (ρ w).isSome)

/-- Output of parity unit propagation on variable `v` under partial assignment `ρ`: emits `none`
(`⊥`) if no equation forces `v`, and the unique parity-implied value if some equation does. -/
def xorUnitProp {m n : ℕ} (sys : XorSystem m n) (ρ : Fin n → Option (ZMod 2))
    (v : Fin n) : Option Bool :=
  match (List.finRange m).find? (fun r ↦ xorEqForces sys ρ r v) with
  | none => none
  | some r =>
      let knownSum : ZMod 2 :=
        ∑ w ∈ Finset.univ.erase v, sys.A r w * (ρ w).getD 0
      some (zmod2ToBool (sys.rhs r - knownSum))

/-- Whenever every equation mentioning `v` has another unassigned variable, parity unit
propagation is locally silent (`xorUnitProp = none`). -/
theorem xorUnitProp_eq_none_of_unassigned {m n : ℕ} (sys : XorSystem m n)
    (ρ : Fin n → Option (ZMod 2)) (v : Fin n)
    (h : ∀ r : Fin m, sys.A r v = 1 → ∃ w : Fin n, w ≠ v ∧ sys.A r w = 1 ∧ ρ w = none) :
    xorUnitProp sys ρ v = none := by
  unfold xorUnitProp
  have hnone : (List.finRange m).find? (fun r ↦ xorEqForces sys ρ r v) = none := by
    rw [List.find?_eq_none]
    intro r _
    simp only [xorEqForces, decide_eq_true_eq, not_and, not_forall]
    intro hAv
    obtain ⟨w, hne, hAw, hρw⟩ := h r hAv
    exact ⟨w, hne, hAw, by simp [hρw]⟩
  rw [hnone]

/-- **Observation 7.1 (`main.tex:366-368`, local silence versus local contestation)**:
On the 3-XORSAT equation `x₀ + x₁ + x₂ = 0` over `𝔽₂` (with free variables `{x₀, x₁}` addressing
all `4` solutions), under uniform solution sampling with the empty local prefix, `x₀` is
non-backbone, `(1, 0)` cluster-frozen (carrying `1` bit of cluster identity), yet locally silent
under parity unit propagation (`xorUnitProp = none`), and hence NOT `(ρ, ε)` locally contested for
any `ρ, ε`. -/
theorem xorsat_freeVar_locallySilent_witness :
    let sys : XorSystem 1 3 := ⟨Matrix.of fun _ _ ↦ (1 : ZMod 2), fun _ ↦ 0⟩
    let sols : (Fin 2 → Bool) → (Fin 3 → Bool) := fun c i ↦
      if i = 0 then c 0 else if i = 1 then c 1 else xor (c 0) (c 1)
    let μ : PMF (Fin 2 → Bool) := uniformOfFintype (Fin 2 → Bool)
    let msg : (Fin 2 → Bool) → Option Bool := fun _ ↦ xorUnitProp sys (fun _ ↦ none) 0
    (∀ c, (fun i ↦ boolToZMod2 (sols c i)) ∈ sys.solSet) ∧
    Function.Injective sols ∧
    IsClusterFrozenSelector μ id sols 0 1 0 ∧
    (∀ ρ ε, ¬ IsLocallyContested μ (fun c ↦ sols c 0) msg ρ ε) := by
  intro sys sols μ msg
  have hsol : ∀ c : Fin 2 → Bool, (fun i ↦ boolToZMod2 (sols c i)) ∈ sys.solSet := by
    intro c
    rw [XorSystem.solSet, Set.mem_ofPred_eq]
    funext r
    fin_cases r
    simp only [sys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, one_mul, sols,
      boolToZMod2, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    cases c 0 <;> cases c 1 <;> rfl
  have hinj : Function.Injective sols := by
    intro c₁ c₂ h
    funext j
    fin_cases j
    · simpa [sols] using congr_fun h 0
    · simpa [sols] using congr_fun h 1
  have hmap0 : (μ.map fun c ↦ sols c 0) = uniformOfFintype Bool := by
    ext b
    simp only [μ, sols, ↓reduceIte, PMF.map_apply, uniformOfFintype_apply, tsum_fintype,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcount : (∑ a : Fin 2 → Bool,
        if b = a 0 then ((2 ^ 2 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        2 * ((4 : ℝ≥0∞)⁻¹) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun a : Fin 2 → Bool ↦ b = a 0).card = 2 := by
        cases b <;> decide
      rw [hc]
      norm_num
    rw [hcount]
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    simp
  have hcf : IsClusterFrozenSelector μ id sols 0 1 0 := by
    rw [isClusterFrozenSelector_iff]
    constructor
    · rw [hmap0, entropy_uniform]
      norm_num
    · have hce : conditionalEntropy (μ.map fun c ↦ (id c, sols c 0)) = 0 := by
        rw [conditionalEntropy]
        have h1 : entropy (μ.map fun c ↦ (id c, sols c 0)) = entropy μ :=
          entropy_map_of_injective μ fun a b h ↦ by simpa using congrArg Prod.fst h
        have h2 : (μ.map fun c ↦ (id c, sols c 0)).map Prod.fst = μ := by
          rw [PMF.map_comp]
          change PMF.map id μ = μ
          exact PMF.map_id μ
        rw [h1, h2, sub_self]
      linarith
  have hsilent : ∀ c ∈ μ.support, msg c = none := by
    intro c _
    exact xorUnitProp_eq_none_of_unassigned sys (fun _ ↦ none) 0 fun r _ ↦
      ⟨1, by decide, by simp [sys], rfl⟩
  exact ⟨hsol, hinj, hcf, fun ρ ε ↦ not_isLocallyContested_of_silent hsilent ρ ε⟩

end XORSATControl

section TwoSATControl

variable {V : Type*}

private theorem implies_cons_unit_iff {φ : CNF V} {ℓ a b : Literal V} :
    CNF.Implies ([ℓ] :: φ) a b ↔ φ.Implies a b ∨ (a = ℓ.negate ∧ b = ℓ) := by
  simp only [CNF.Implies, List.mem_cons, exists_eq_or_imp]
  constructor
  · rintro (⟨h1, h2, _⟩ | h)
    · right
      simp only [List.not_mem_nil, or_false] at h1 h2
      exact ⟨by rw [← negate_negate a, h1], h2⟩
    · exact Or.inl h
  · rintro (h | ⟨rfl, rfl⟩)
    · exact Or.inr h
    · left
      refine ⟨by simp [negate_negate], by simp, fun m hm ↦ Or.inr (by simpa using hm)⟩

private theorem reach_cons_unit_cases {φ : CNF V} {ℓ a b : Literal V}
    (h : Relation.ReflTransGen (CNF.Implies ([ℓ] :: φ)) a b) :
    Relation.ReflTransGen φ.Implies a b ∨
      (Relation.ReflTransGen φ.Implies a ℓ.negate ∧ Relation.ReflTransGen φ.Implies ℓ b) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail c d _ hcd ih =>
    rcases implies_cons_unit_iff.mp hcd with hφ | ⟨rfl, rfl⟩
    · rcases ih with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.tail hφ)
      · exact Or.inr ⟨h1, h2.tail hφ⟩
    · rcases ih with h1 | ⟨h1, _⟩
      · exact Or.inr ⟨h1, .refl⟩
      · exact Or.inr ⟨h1, .refl⟩

/-- **2-SAT forced-literal characterization (`main.tex:372`)**: For any satisfiable 2-CNF formula
`φ`, a literal `ℓ` is falsified by every satisfying assignment iff `ℓ ⇝ ¬ℓ` in the implication
graph `φ.Implies`. -/
theorem twoSAT_forcedLiteral_iff {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 2)
    (hsat : φ.Satisfiable) (ℓ : Literal V) :
    (∀ σ ∈ solSet φ, σ ℓ.1 = !ℓ.2) ↔ Relation.ReflTransGen φ.Implies ℓ ℓ.negate := by
  constructor
  · intro hforced
    by_contra hnoreach
    have hnil : [] ∉ ([ℓ] :: φ) := by
      rw [List.mem_cons]
      rintro (h | h)
      · cases h
      · exact CNF.not_satisfiable_of_nil_mem h hsat
    have hw' : ∀ c ∈ ([ℓ] :: φ), c.length ≤ 2 := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp
      · exact hw c hc'
    have hsat' : CNF.Satisfiable ([ℓ] :: φ) := by
      refine CNF.satisfiable_of_width_le_two hw' hnil fun w hwcycle ↦ ?_
      rcases reach_cons_unit_cases hwcycle.1 with h1 | ⟨h1a, h1b⟩
      · rcases reach_cons_unit_cases hwcycle.2 with h2 | ⟨h2a, h2b⟩
        · exact CNF.not_satisfiable_of_reach h1 h2 hsat
        · exact hnoreach ((h2b.trans h1).trans h2a)
      · rcases reach_cons_unit_cases hwcycle.2 with h2 | ⟨h2a, h2b⟩
        · exact hnoreach ((h1b.trans h2).trans h1a)
        · exact hnoreach (h1b.trans h2a)
    obtain ⟨σ, hσ⟩ := hsat'
    rw [CNF.eval_cons, Bool.and_eq_true] at hσ
    have hσℓ : σ ℓ.1 = ℓ.2 := by
      simpa [Clause.eval_eq_true_iff] using hσ.1
    have hcontra := hforced σ (mem_solSet_iff.mpr hσ.2)
    rw [hσℓ] at hcontra
    cases h : ℓ.2 <;> simp [h] at hcontra
  · intro hreach σ hσ
    by_cases hval : σ ℓ.1 = ℓ.2
    · exfalso
      exact (holds_negate σ ℓ).mp (CNF.eval_of_reach (mem_solSet_iff.mp hσ) hreach hval) hval
    · cases h1 : σ ℓ.1 <;> cases h2 : ℓ.2 <;> simp_all

/-- **Section 7.2 (`main.tex:372`)**: A variable `v` in a satisfiable 2-SAT formula is forced
`false` iff `(v, true) ⇝ (v, false)` in the implication graph. -/
theorem twoSAT_forcedFalse_iff {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 2)
    (hsat : φ.Satisfiable) (v : V) :
    (∀ σ ∈ solSet φ, σ v = false) ↔
      Relation.ReflTransGen φ.Implies (v, true) (v, false) :=
  twoSAT_forcedLiteral_iff hw hsat (v, true)

/-- **Section 7.2 (`main.tex:372`)**: A variable `v` in a satisfiable 2-SAT formula is forced
`true` iff `(v, false) ⇝ (v, true)` in the implication graph. -/
theorem twoSAT_forcedTrue_iff {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 2)
    (hsat : φ.Satisfiable) (v : V) :
    (∀ σ ∈ solSet φ, σ v = true) ↔
      Relation.ReflTransGen φ.Implies (v, false) (v, true) :=
  twoSAT_forcedLiteral_iff hw hsat (v, false)

/-- **Section 7.2 (`main.tex:372`)**: A variable `v` in a satisfiable 2-SAT formula is
non-backbone iff neither `(v, true) ⇝ (v, false)` nor `(v, false) ⇝ (v, true)` holds in the
implication graph. -/
theorem twoSAT_isNonBackbone_iff {φ : CNF V} (hw : ∀ c ∈ φ, c.length ≤ 2)
    (hsat : φ.Satisfiable) (v : V) :
    IsNonBackbone φ v ↔
      ¬ Relation.ReflTransGen φ.Implies (v, true) (v, false) ∧
      ¬ Relation.ReflTransGen φ.Implies (v, false) (v, true) := by
  rw [← not_isBackbone_iff_isNonBackbone, isBackbone_iff_exists_const hsat,
    ← twoSAT_forcedFalse_iff hw hsat v, ← twoSAT_forcedTrue_iff hw hsat v]
  simp only [Bool.exists_bool, not_or]

/-- **2-SAT equality chain `F_n` (`main.tex:375-378`)**:
`F_n = ⋀_{i=0}^{n-2} (¬x_i ∨ x_{i+1}) ∧ (x_i ∨ ¬x_{i+1})`. -/
def equalityChain (n : ℕ) : CNF (Fin n) :=
  (List.finRange (n - 1)).flatMap fun i ↦
    let v₁ : Fin n := ⟨i.1, by omega⟩
    let v₂ : Fin n := ⟨i.1 + 1, by omega⟩
    [[(v₁, false), (v₂, true)], [(v₁, true), (v₂, false)]]

/-- Every clause of `equalityChain n` has width exactly `2` (hence `≤ 2`). -/
theorem equalityChain_width (n : ℕ) : ∀ c ∈ equalityChain n, c.length ≤ 2 := by
  intro c hc
  simp only [equalityChain, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨_, _, rfl | rfl⟩ := hc <;> simp

/-- **Exact solution set of `F_n` (`main.tex:379`)**: An assignment satisfies `equalityChain n`
iff it is identically `false` (`0^n`) or identically `true` (`1^n`). -/
theorem equalityChain_eval_iff {n : ℕ} (σ : Fin n → Bool) :
    σ ∈ solSet (equalityChain n) ↔ σ = (fun _ ↦ false) ∨ σ = (fun _ ↦ true) := by
  cases n with
  | zero =>
    have hnil : equalityChain 0 = [] := rfl
    constructor
    · intro _; left; funext i; exact Fin.elim0 i
    · intro _; rw [mem_solSet_iff, hnil, CNF.eval_nil]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    constructor
    · intro hσ
      have hadj : ∀ (k : ℕ) (hk : k + 1 < m + 1), σ ⟨k, by omega⟩ = σ ⟨k + 1, hk⟩ := by
        intro k hk
        have h1 : [(⟨k, by omega⟩, false), (⟨k + 1, hk⟩, true)] ∈ equalityChain (m + 1) := by
          simp only [equalityChain, List.mem_flatMap]
          exact ⟨⟨k, by omega⟩, List.mem_finRange _, by simp⟩
        have h2 : [(⟨k, by omega⟩, true), (⟨k + 1, hk⟩, false)] ∈ equalityChain (m + 1) := by
          simp only [equalityChain, List.mem_flatMap]
          exact ⟨⟨k, by omega⟩, List.mem_finRange _, by simp⟩
        have hc1 := (Clause.eval_eq_true_iff σ _).mp
          ((CNF.eval_eq_true_iff σ _).mp (mem_solSet_iff.mp hσ) _ h1)
        have hc2 := (Clause.eval_eq_true_iff σ _).mp
          ((CNF.eval_eq_true_iff σ _).mp (mem_solSet_iff.mp hσ) _ h2)
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left] at hc1 hc2
        cases hL : σ ⟨k, by omega⟩ <;> cases hR : σ ⟨k + 1, hk⟩ <;> simp_all
      have hconst : ∀ i : Fin (m + 1), σ i = σ ⟨0, hn⟩ := by
        intro ⟨k, hk⟩
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [← hadj k hk, ih (by omega)]
      cases h0 : σ ⟨0, hn⟩
      · left; funext i; exact (hconst i).trans h0
      · right; funext i; exact (hconst i).trans h0
    · rintro (rfl | rfl)
      · rw [mem_solSet_iff, CNF.eval_eq_true_iff]
        intro c hc
        simp only [equalityChain, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          at hc
        obtain ⟨i, _, rfl | rfl⟩ := hc
        · rw [Clause.eval_eq_true_iff]; exact ⟨(⟨i.1, by omega⟩, false), by simp, rfl⟩
        · rw [Clause.eval_eq_true_iff]; exact ⟨(⟨i.1 + 1, by omega⟩, false), by simp, rfl⟩
      · rw [mem_solSet_iff, CNF.eval_eq_true_iff]
        intro c hc
        simp only [equalityChain, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
          at hc
        obtain ⟨i, _, rfl | rfl⟩ := hc
        · rw [Clause.eval_eq_true_iff]; exact ⟨(⟨i.1 + 1, by omega⟩, true), by simp, rfl⟩
        · rw [Clause.eval_eq_true_iff]; exact ⟨(⟨i.1, by omega⟩, true), by simp, rfl⟩

/-- For `n ≥ 1`, `equalityChain n` has exactly two satisfying assignments: `0^n` and `1^n`
(`main.tex:379`). -/
theorem equalityChain_solSet_card {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun σ : Fin n → Bool ↦ σ ∈ solSet (equalityChain n)).card = 2 := by
  have heq : (Finset.univ.filter fun σ : Fin n → Bool ↦ σ ∈ solSet (equalityChain n)) =
      {fun _ ↦ false, fun _ ↦ true} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact equalityChain_eval_iff σ
  rw [heq, Finset.card_pair]
  intro h
  have h0 := congr_fun h ⟨0, hn⟩
  exact Bool.false_ne_true h0

/-- Every variable `i : Fin n` in `equalityChain n` is non-backbone (`main.tex:374`). -/
theorem equalityChain_isNonBackbone {n : ℕ} (i : Fin n) :
    IsNonBackbone (equalityChain n) i :=
  (isNonBackbone_iff _ i).mpr
    ⟨fun _ ↦ false, (equalityChain_eval_iff _).mpr (Or.inl rfl),
      fun _ ↦ true, (equalityChain_eval_iff _).mpr (Or.inr rfl), Bool.false_ne_true⟩

/-- **Local ambiguity of `F_n` (`main.tex:379`)**: Under uniform sampling over the two solutions
`0^n` and `1^n`, any flip-invariant local neighborhood view `localView` (`localView (0^n) =
localView (1^n)`) has total variation distance `0`, while every variable `i` is a `(1, 0)`
cluster-frozen selector. -/
theorem equalityChain_tv_zero {n : ℕ} {L : Type*} [Fintype L]
    (i : Fin n) (localView : (Fin n → Bool) → L)
    (hsym : localView (fun _ ↦ false) = localView (fun _ ↦ true)) :
    let μ : PMF Bool := uniformOfFintype Bool
    let assign : Bool → Fin n → Bool := fun c _ ↦ c
    IsClusterFrozenSelector μ id assign i 1 0 ∧
    IsLocallyUnreconstructableTV μ (fun c ↦ localView (assign c)) (fun c ↦ assign c i) 0 := by
  classical
  intro μ assign
  constructor
  · rw [isClusterFrozenSelector_iff]
    constructor
    · have hmap : (μ.map fun c ↦ assign c i) = uniformOfFintype Bool := by
        change PMF.map id (uniformOfFintype Bool) = uniformOfFintype Bool
        exact PMF.map_id _
      rw [hmap, entropy_uniform]
      norm_num
    · have hce : conditionalEntropy (μ.map fun c ↦ (id c, assign c i)) = 0 := by
        rw [conditionalEntropy]
        have h1 : entropy (μ.map fun c ↦ (id c, assign c i)) = entropy μ :=
          entropy_map_of_injective μ fun a b h ↦ by simpa using congrArg Prod.fst h
        have h2 : (μ.map fun c ↦ (id c, assign c i)).map Prod.fst = μ := by
          rw [PMF.map_comp]
          change PMF.map id μ = μ
          exact PMF.map_id μ
        rw [h1, h2, sub_self]
      linarith
  · rw [isLocallyUnreconstructableTV_iff]
    have hconst : ∀ c : Bool, localView (assign c) = localView (fun _ ↦ false) := by
      intro c
      cases c
      · rfl
      · exact hsym.symm
    have hcond : ∀ b : Bool,
        conditionalSnd (μ.map fun c ↦ (assign c i, localView (assign c))) b =
          PMF.pure (localView (fun _ ↦ false)) := by
      intro b
      ext l
      have hfst : ((μ.map fun c ↦ (assign c i, localView (assign c))).map Prod.fst) = μ := by
        rw [PMF.map_comp]
        change PMF.map id μ = μ
        exact PMF.map_id μ
      have hb : b ∈ ((μ.map fun c ↦ (assign c i, localView (assign c))).map Prod.fst).support := by
        rw [hfst]
        simp [μ]
      rw [conditionalSnd_apply _ b hb l, hfst]
      have hnum : (μ.map fun c ↦ (assign c i, localView (assign c))) (b, l) =
          if l = localView (fun _ ↦ false) then μ b else 0 := by
        rw [PMF.map_apply, tsum_eq_single b]
        · simp [assign, hconst b]
        · intro c hc
          simp [assign, Prod.mk.injEq, Ne.symm hc]
      rw [hnum]
      by_cases hl : l = localView (fun _ ↦ false)
      · subst hl
        rw [ite_eq_left rfl, PMF.pure_apply_self,
          ENNReal.div_self (by simp [μ]) (PMF.apply_ne_top _ _)]
      · rw [ite_eq_right hl, ENNReal.zero_div, PMF.pure_apply, ite_eq_right hl]
    rw [hcond false, hcond true, dist_self]

end TwoSATControl

section SafeCoordinateExposersAndUCSC

/-- Convert a variable-size `XorInstance` into the fixed-dimension `XorSystem` over `𝔽₂`. -/
def XorInstance.toXorSystem (sys : XorInstance) : XorSystem sys.numEqs sys.numVars where
  A := Matrix.of fun r c ↦ boolToZMod2 (sys.coeff r c)
  rhs := fun r ↦ boolToZMod2 (sys.rhs r)

private lemma mem_toXorSystem_solSet_iff (sys : XorInstance) (σ : Fin sys.numVars → Bool) :
    (fun c ↦ boolToZMod2 (σ c)) ∈ sys.toXorSystem.solSet ↔
      ∀ r : Fin sys.numEqs,
        ∑ c : Fin sys.numVars,
          boolToZMod2 (sys.coeff r c) * boolToZMod2 (σ c) = boolToZMod2 (sys.rhs r) := by
  simp only [XorSystem.solSet, Set.mem_ofPred_eq, funext_iff, Matrix.mulVec, dotProduct,
    XorInstance.toXorSystem, Matrix.of_apply]

/-- For every `sys : XorInstance`, the Gauss–Jordan free-column set `xorFreeCols sys` has
cardinality equal to `dim(ker A)` (`main.tex:392`). -/
theorem xorFreeCols_card_eq_finrank_ker (sys : XorInstance) :
    (xorFreeCols sys).card =
      Module.finrank (ZMod 2) (LinearMap.ker sys.toXorSystem.A.mulVecLin) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let sys0 : XorInstance := ⟨sys.numVars, sys.numEqs, sys.coeff, fun _ ↦ false⟩
  have hfree_eq : xorFreeCols sys0 = xorFreeCols sys := xorFreeCols_zeroRhs sys
  have hA_eq : sys0.toXorSystem.A = sys.toXorSystem.A := rfl
  obtain ⟨_, hdec_some, hdec_rec⟩ := xorDecoderRaw_sound_and_recover sys0
  have hcons0 : PaperLib.Computability.binaryGaussJordanConsistent sys0.numEqs sys0.numVars
      (xorGJState sys0) = true :=
    (xorDecoderRaw_sound_and_recover sys0).1.mpr
      ⟨fun _ ↦ 0, fun r ↦ by simp [sys0]⟩
  have hdec_some_eq : ∀ τ : xorFreeCols sys0 → Bool,
      xorDecoderRaw (sys0, encodeSelectorAssign (xorFreeCols sys0) τ) =
        some ((xorDecoderRaw (sys0, encodeSelectorAssign (xorFreeCols sys0) τ)).getD []) := by
    intro τ
    cases h : xorDecoderRaw (sys0, encodeSelectorAssign (xorFreeCols sys0) τ) with
    | none =>
      rw [xorDecoderRaw_eq_none_iff] at h
      rw [h] at hcons0
      exact absurd hcons0 (by decide)
    | some xs => rfl
  let decodeKer : (xorFreeCols sys0 → Bool) →
      LinearMap.ker sys0.toXorSystem.A.mulVecLin := fun τ ↦
    let xs := (xorDecoderRaw (sys0, encodeSelectorAssign (xorFreeCols sys0) τ)).getD []
    ⟨fun c ↦ boolToZMod2 (xs.getD c.1 false), by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext r
      have hsol := (hdec_some τ xs (hdec_some_eq τ)).2.1 r
      have hrhs : boolToZMod2 (sys0.rhs r) = 0 := rfl
      simp only [XorInstance.toXorSystem, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply]
      rw [← hrhs]
      exact hsol⟩
  have hinj : Function.Injective decodeKer := by
    intro τ₁ τ₂ heq
    funext v
    have hv1 := (hdec_some τ₁ _ (hdec_some_eq τ₁)).2.2 v
    have hv2 := (hdec_some τ₂ _ (hdec_some_eq τ₂)).2.2 v
    have hval := congr_fun (congrArg Subtype.val heq) v.1
    have hbool := Equiv.injective zmod2EquivBool.symm hval
    change _ = _ at hbool
    rw [← hv1, ← hv2, hbool]
  have hsurj : Function.Surjective decodeKer := by
    intro ⟨w, hw⟩
    have hsat : ∀ r : Fin sys0.numEqs,
        ∑ c : Fin sys0.numVars,
          boolToZMod2 (sys0.coeff r c) * boolToZMod2 (zmod2ToBool (w c)) =
          boolToZMod2 (sys0.rhs r) := by
      intro r
      have hr := congr_fun hw r
      have hrhs : boolToZMod2 false = (0 : ZMod 2) := rfl
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, XorInstance.toXorSystem,
        Matrix.of_apply, Pi.zero_apply] at hr
      simp only [sys0, boolToZMod2_zmod2ToBool, hrhs]
      exact hr
    obtain ⟨xs, hxs, hrec⟩ := hdec_rec (fun c ↦ zmod2ToBool (w c)) hsat
    refine ⟨fun v ↦ zmod2ToBool (w v.1), ?_⟩
    apply Subtype.ext
    funext c
    dsimp only [decodeKer]
    rw [hxs, Option.getD_some, hrec c, boolToZMod2_zmod2ToBool]
  have hcard : Fintype.card (xorFreeCols sys0 → Bool) =
      Fintype.card (LinearMap.ker sys0.toXorSystem.A.mulVecLin) :=
    Fintype.card_of_bijective ⟨hinj, hsurj⟩
  have hpow : (2 : ℕ) ^ (xorFreeCols sys0).card =
      (2 : ℕ) ^ Module.finrank (ZMod 2) (LinearMap.ker sys0.toXorSystem.A.mulVecLin) := by
    have h1 : Fintype.card (xorFreeCols sys0 → Bool) = 2 ^ (xorFreeCols sys0).card := by
      simp
    let b := Module.Basis.ofVectorSpace (ZMod 2) (LinearMap.ker sys0.toXorSystem.A.mulVecLin)
    let e : LinearMap.ker sys0.toXorSystem.A.mulVecLin ≃
        (Module.Basis.ofVectorSpaceIndex (ZMod 2)
          (LinearMap.ker sys0.toXorSystem.A.mulVecLin) → ZMod 2) :=
      b.repr.toEquiv.trans Finsupp.equivFunOnFinite
    have h2 : Fintype.card (LinearMap.ker sys0.toXorSystem.A.mulVecLin) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker sys0.toXorSystem.A.mulVecLin) := by
      rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Module.finrank_eq_card_basis b]
    omega
  rw [← hfree_eq, ← hA_eq]
  exact Nat.pow_right_injective (by norm_num) hpow

/-- **Definition 8.1 (`main.tex:385-387`)**: A search *safe coordinate exposer* (SCE) for a class
`C` of instances with satisfaction relation `Sat` provides:
- a polynomial-time preprocessing algorithm outputting the selector set `selectorSet I` (encoded
  via `encodeSelectorSet`), and
- a polynomial-time decoder `decoderRaw (I, τList)` returning either `some xs` (a satisfying
  assignment extending `τ`) or `none` (certifying that no satisfying assignment extends `τ`). -/
structure SearchSCE (Inst : Type) (numVars : Inst → ℕ) (encInst : Inst → List Bool)
    (C : Set Inst) (Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop) where
  /-- Preprocessing map outputting the selector coordinate set `S(I)`. -/
  selectorSet : (I : Inst) → Finset (Fin (numVars I))
  /-- Raw polynomial-time decoder taking `(I, encodeSelectorAssign (selectorSet I) τ)` to
  `Option (List Bool)`. -/
  decoderRaw : Inst × List Bool → Option (List Bool)
  /-- Preprocessing `I ↦ encodeSelectorSet (selectorSet I)` is computable in polynomial time. -/
  selectorSet_polyTime : ComputableInPolyTime encInst (id : List Bool → List Bool)
    (fun I ↦ encodeSelectorSet (selectorSet I))
  /-- Decoder `(I, τList) ↦ decoderRaw (I, τList)` is computable in polynomial time. -/
  decoder_polyTime : ComputableInPolyTime
    (encodeProdList encInst (id : List Bool → List Bool)) encodeOptBits decoderRaw
  /-- Soundness: any returned assignment has length `numVars I`, satisfies `I`, and extends `τ`. -/
  decoder_some : ∀ I ∈ C, ∀ (τ : selectorSet I → Bool) (xs : List Bool),
    decoderRaw (I, encodeSelectorAssign (selectorSet I) τ) = some xs →
    xs.length = numVars I ∧ Sat I (fun v ↦ xs.getD v.1 false) ∧
      ∀ v : selectorSet I, xs.getD v.1.1 false = τ v
  /-- Completeness: returning `none` certifies no satisfying assignment extends `τ`. -/
  decoder_none : ∀ I ∈ C, ∀ (τ : selectorSet I → Bool),
    decoderRaw (I, encodeSelectorAssign (selectorSet I) τ) = none →
    ¬ ∃ σ, Sat I σ ∧ ∀ v : selectorSet I, σ v.1 = τ v

/-- Semantic decoder `D_I : (S(I) → Bool) → Option (Fin (numVars I) → Bool)` induced by
`sce.decoderRaw`. -/
def SearchSCE.decoder {Inst : Type} {numVars : Inst → ℕ} {encInst : Inst → List Bool}
    {C : Set Inst} {Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop}
    (sce : SearchSCE Inst numVars encInst C Sat) (I : Inst)
    (τ : sce.selectorSet I → Bool) : Option (Fin (numVars I) → Bool) :=
  (sce.decoderRaw (I, encodeSelectorAssign (sce.selectorSet I) τ)).map
    fun xs v ↦ xs.getD v.1 false

theorem SearchSCE.decoder_some_assign {Inst : Type} {numVars : Inst → ℕ}
    {encInst : Inst → List Bool} {C : Set Inst}
    {Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop}
    (sce : SearchSCE Inst numVars encInst C Sat) {I : Inst} (hI : I ∈ C)
    {τ : sce.selectorSet I → Bool} {σ : Fin (numVars I) → Bool}
    (h : sce.decoder I τ = some σ) :
    Sat I σ ∧ ∀ v : sce.selectorSet I, σ v.1 = τ v := by
  unfold SearchSCE.decoder at h
  rcases Option.map_eq_some_iff.mp h with ⟨xs, hxs, rfl⟩
  exact (sce.decoder_some I hI τ xs hxs).2

theorem SearchSCE.decoder_none_assign {Inst : Type} {numVars : Inst → ℕ}
    {encInst : Inst → List Bool} {C : Set Inst}
    {Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop}
    (sce : SearchSCE Inst numVars encInst C Sat) {I : Inst} (hI : I ∈ C)
    {τ : sce.selectorSet I → Bool} (h : sce.decoder I τ = none) :
    ¬ ∃ σ, Sat I σ ∧ ∀ v : sce.selectorSet I, σ v.1 = τ v := by
  unfold SearchSCE.decoder at h
  rw [Option.map_eq_none_iff] at h
  exact sce.decoder_none I hI τ h

/-- Search procedure induced by enumerating all `2 ^ |S(I)|` selector assignments of a
`SearchSCE` (`main.tex:389`). -/
def searchFromSCE {Inst : Type} {numVars : Inst → ℕ} {encInst : Inst → List Bool}
    {C : Set Inst} {Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop}
    (sce : SearchSCE Inst numVars encInst C Sat) (I : Inst) :
    Option (Fin (numVars I) → Bool) :=
  ((List.range (2 ^ (sce.selectorSet I).card)).findSome? fun j ↦
    sce.decoderRaw (I, nthSelectorAssign (encodeSelectorSet (sce.selectorSet I)) j)).map
    fun xs v ↦ xs.getD v.1 false

/-- **Enumeration soundness & completeness (`main.tex:389`)**: Enumerating all `2 ^ |S(I)|`
assignments to a `SearchSCE`'s selector set yields a sound and complete search algorithm for `C`. -/
theorem searchFromSCE_sound_complete {Inst : Type} {numVars : Inst → ℕ}
    {encInst : Inst → List Bool} {C : Set Inst}
    {Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop}
    (sce : SearchSCE Inst numVars encInst C Sat) {I : Inst} (hI : I ∈ C) :
    (∀ σ, searchFromSCE sce I = some σ → Sat I σ) ∧
    ((searchFromSCE sce I).isSome ↔ ∃ σ, Sat I σ) := by
  constructor
  · intro σ hσ
    unfold searchFromSCE at hσ
    rcases Option.map_eq_some_iff.mp hσ with ⟨xs, hxs, rfl⟩
    obtain ⟨j, _, hdec⟩ := List.exists_of_findSome?_eq_some hxs
    rw [nthSelectorAssign_eq_encodeSelectorAssign_self] at hdec
    exact (sce.decoder_some I hI _ xs hdec).2.1
  · constructor
    · intro hsome
      obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hsome
      unfold searchFromSCE at hσ
      rcases Option.map_eq_some_iff.mp hσ with ⟨xs, hxs, rfl⟩
      obtain ⟨j, _, hdec⟩ := List.exists_of_findSome?_eq_some hxs
      rw [nthSelectorAssign_eq_encodeSelectorAssign_self] at hdec
      exact ⟨_, (sce.decoder_some I hI _ xs hdec).2.1⟩
    · rintro ⟨σ, hσ⟩
      let τ : sce.selectorSet I → Bool := fun v ↦ σ v.1
      obtain ⟨j, hj_lt, hj_eq⟩ := nthSelectorAssign_eq_encodeSelectorAssign (sce.selectorSet I) τ
      have hne : sce.decoderRaw (I, nthSelectorAssign (encodeSelectorSet (sce.selectorSet I)) j) ≠
          none := fun hnone ↦ by
        rw [hj_eq] at hnone
        exact sce.decoder_none I hI τ hnone ⟨σ, hσ, fun _ ↦ rfl⟩
      unfold searchFromSCE
      rw [Option.isSome_map]
      apply Option.isSome_iff_ne_none.mpr
      intro hnone
      have hmem : j ∈ List.range (2 ^ (sce.selectorSet I).card) := List.mem_range.mpr hj_lt
      exact hne (List.findSome?_eq_none_iff.mp hnone j hmem)

/-- Polynomial-time bounded enumeration procedure corresponding to `searchFromSCE` when the
enumeration budget `2 ^ |S(I)|` is capped against `q.eval (encInst I).length` (`main.tex:389`). -/
def searchFromSCEBounded {Inst : Type} {numVars : Inst → ℕ} {encInst : Inst → List Bool}
    {C : Set Inst} {Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop}
    (sce : SearchSCE Inst numVars encInst C Sat) (q : Polynomial ℕ) (I : Inst) :
    Option (List Bool) :=
  let mask := encodeSelectorSet (sce.selectorSet I)
  let card := ((List.range mask.length).filter fun u ↦ mask.getD u false).length
  let bound := cappedPow2 card (q.eval (encInst I).length)
  (List.range bound).findSome? fun j ↦
    sce.decoderRaw (I,
      (List.range mask.length).map fun i ↦
        mask.getD i false &&
          decide ((j / cappedPow2 ((List.range i).filter fun u ↦ mask.getD u false).length
            (q.eval (encInst I).length)) % 2 = 1))

private lemma iterUnary_findSome_eq {α : Type} (f : α × ℕ → Option (List Bool)) (x : α) :
    ∀ k : ℕ,
      iterUnary (fun p : (α × ℕ) × List Bool ↦
          if p.2.headD false then p.2 else encodeOptBits (f p.1))
        (fun _ ↦ [false]) x k =
        encodeOptBits ((List.range k).findSome? fun j ↦ f (x, j))
  | 0 => by simp
  | k + 1 => by
    rw [iterUnary_succ, iterUnary_findSome_eq f x k, List.range_succ, List.findSome?_append]
    rcases hprev : (List.range k).findSome? fun j ↦ f (x, j) with _ | xs
    · cases hfxk : f (x, k) <;> simp [hfxk, List.findSome?]
    · simp

/-- `searchFromSCEBounded sce q` is unconditionally computable in polynomial time. -/
theorem searchFromSCEBounded_computableInPolyTime {Inst : Type} {numVars : Inst → ℕ}
    {encInst : Inst → List Bool} {C : Set Inst}
    {Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop}
    (sce : SearchSCE Inst numVars encInst C Sat) (q : Polynomial ℕ) :
    ComputableInPolyTime encInst encodeOptBits (searchFromSCEBounded sce q) := by
  let hmask := sce.selectorSet_polyTime
  let encU := encodeProdList encInst unaryUnit
  have hlenMask : ComputableInPolyTime encInst unaryUnit
      (fun I ↦ (encodeSelectorSet (sce.selectorSet I)).length) :=
    hmask.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hmaskU : ComputableInPolyTime encU (id : List Bool → List Bool)
      (fun p : Inst × ℕ ↦ encodeSelectorSet (sce.selectorSet p.1)) :=
    (computableInPolyTime_fst encInst unaryUnit).comp hmask
  have hcard : ComputableInPolyTime encInst unaryUnit
      (fun I ↦ ((List.range (encodeSelectorSet (sce.selectorSet I)).length).filter fun u ↦
        (encodeSelectorSet (sce.selectorSet I)).getD u false).length) :=
    hlenMask.count_lt
      ((hmaskU.prodMk (computableInPolyTime_snd encInst unaryUnit)).comp
        computableInPolyTime_list_getD)
  have hbound : ComputableInPolyTime encInst unaryUnit
      (fun I ↦ cappedPow2
        ((List.range (encodeSelectorSet (sce.selectorSet I)).length).filter fun u ↦
          (encodeSelectorSet (sce.selectorSet I)).getD u false).length
        (q.eval (encInst I).length)) :=
    computableInPolyTime_cappedPow2 hcard q
  let assignFn : Inst × ℕ → List Bool := fun p ↦
    let mask := encodeSelectorSet (sce.selectorSet p.1)
    (List.range mask.length).map fun i ↦
      mask.getD i false &&
        decide ((p.2 / cappedPow2 ((List.range i).filter fun u ↦ mask.getD u false).length
          (q.eval (encInst p.1).length)) % 2 = 1)
  have hassign : ComputableInPolyTime encU (id : List Bool → List Bool) assignFn :=
    computableInPolyTime_nthSelectorAssign hmask q
  let fDec : Inst × ℕ → Option (List Bool) := fun p ↦ sce.decoderRaw (p.1, assignFn p)
  have hfDec : ComputableInPolyTime encU encodeOptBits fDec :=
    ((computableInPolyTime_fst encInst unaryUnit).prodMk hassign).comp sce.decoder_polyTime
  have hinit : ComputableInPolyTime encInst (id : List Bool → List Bool) (fun _ ↦ [false]) :=
    computableInPolyTime_const encInst _ [false]
  let encStep := encodeProdList encU (id : List Bool → List Bool)
  let stepFn : (Inst × ℕ) × List Bool → List Bool := fun q' ↦
    if q'.2.headD false then q'.2 else encodeOptBits (fDec q'.1)
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) stepFn := by
    have hst : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q' ↦ q'.2) :=
      computableInPolyTime_snd _ _
    have hhead : ComputableInPolyTime encStep encodeBool (fun q' ↦ q'.2.headD false) :=
      (hst.comp computableInPolyTime_list_headD).of_eq fun _ ↦ rfl
    have hfDecRaw : ComputableInPolyTime encU (id : List Bool → List Bool)
        (fun p ↦ encodeOptBits (fDec p)) := by
      rcases computableInPolyTime_iff.mp hfDec with ⟨M⟩
      exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩
    have hfDecStep : ComputableInPolyTime encStep (id : List Bool → List Bool)
        (fun q' ↦ encodeOptBits (fDec q'.1)) :=
      (computableInPolyTime_fst encU (id : List Bool → List Bool)).comp hfDecRaw
    exact ComputableInPolyTime.ite hhead hst hfDecStep
  rcases hbound.exists_output_length_poly with ⟨Bbound, hBbound⟩
  rcases hfDec.exists_output_length_poly with ⟨Bdec, hBdec⟩
  let S : Polynomial ℕ := Bdec.comp (Polynomial.X + Bbound) + Polynomial.C 1
  have hiter := hbound.iterate_unary hinit hstep S fun I j hj ↦ by
    have hprev : ∀ k ≤ j, (iterUnary stepFn (fun _ ↦ [false]) I k).length ≤
        S.eval (encInst I).length := by
      intro k hk
      induction k with
      | zero =>
        rw [iterUnary_zero]
        simp [S]
      | succ k ih =>
        rw [iterUnary_succ]
        dsimp only [stepFn]
        split_ifs
        · exact ih (Nat.le_of_lt hk)
        · have hk_lt_bound : k < cappedPow2
              ((List.range (encodeSelectorSet (sce.selectorSet I)).length).filter fun u ↦
                (encodeSelectorSet (sce.selectorSet I)).getD u false).length
              (q.eval (encInst I).length) :=
            lt_of_lt_of_le hk hj
          have hk_le_B : k ≤ Bbound.eval (encInst I).length := by
            have hb := hBbound I
            simp only [length_unaryUnit] at hb
            omega
          have hd := hBdec (I, k)
          simp only [length_encodeProdList, length_unaryUnit, encU] at hd
          have hmono : Bdec.eval ((encInst I).length + k) ≤
              Bdec.eval ((encInst I).length + Bbound.eval (encInst I).length) :=
            Bdec.monotone_eval_nat (Nat.add_le_add_left hk_le_B _)
          have hS : Bdec.eval ((encInst I).length + Bbound.eval (encInst I).length) ≤
              S.eval (encInst I).length := by
            simp only [S, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X,
              Polynomial.eval_C]
            omega
          exact hd.trans (hmono.trans hS)
    exact hprev j le_rfl
  have hraw : ComputableInPolyTime encInst (id : List Bool → List Bool)
      (fun I ↦ encodeOptBits (searchFromSCEBounded sce q I)) := by
    refine hiter.of_eq fun I ↦ ?_
    rw [iterUnary_findSome_eq fDec I]
    rfl
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩

/-- **Logarithmic-selector polynomial-time search (`main.tex:389`)**: If a `SearchSCE` satisfies
`|S(I)| = O(log |I|)` (namely `2 ^ |S(I)| ≤ q.eval (encInst I).length` for some polynomial `q`),
then enumerating all `2 ^ |S(I)|` selector assignments yields a polynomial-time sound and complete
search algorithm for `C`. -/
theorem exists_polyTime_search_of_log_selector {Inst : Type} {numVars : Inst → ℕ}
    {encInst : Inst → List Bool} {C : Set Inst}
    {Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop}
    (sce : SearchSCE Inst numVars encInst C Sat)
    (hlog : ∃ q : Polynomial ℕ,
      ∀ I ∈ C, 2 ^ (sce.selectorSet I).card ≤ q.eval (encInst I).length) :
    ∃ search : Inst → Option (List Bool),
      ComputableInPolyTime encInst encodeOptBits search ∧
      (∀ I ∈ C, ∀ xs, search I = some xs →
        xs.length = numVars I ∧ Sat I (fun v ↦ xs.getD v.1 false)) ∧
      (∀ I ∈ C, (search I).isSome ↔ ∃ σ, Sat I σ) := by
  obtain ⟨q, hq⟩ := hlog
  refine ⟨searchFromSCEBounded sce q, searchFromSCEBounded_computableInPolyTime sce q, ?_, ?_⟩
  · intro I hI xs hxs
    have hcapI : 2 ^ (sce.selectorSet I).card ≤ q.eval (encInst I).length := hq I hI
    unfold searchFromSCEBounded at hxs
    dsimp only at hxs
    obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some hxs
    rw [map_cappedPow2_eq_nthSelectorAssign (sce.selectorSet I) _ hcapI j,
      nthSelectorAssign_eq_encodeSelectorAssign_self] at hj
    exact ⟨(sce.decoder_some I hI _ xs hj).1, (sce.decoder_some I hI _ xs hj).2.1⟩
  · intro I hI
    have hcapI : 2 ^ (sce.selectorSet I).card ≤ q.eval (encInst I).length := hq I hI
    have hcard : ((List.range (encodeSelectorSet (sce.selectorSet I)).length).filter fun u ↦
        (encodeSelectorSet (sce.selectorSet I)).getD u false).length =
        (sce.selectorSet I).card :=
      count_encodeSelectorSet (sce.selectorSet I)
    have hbound_eq : cappedPow2
        ((List.range (encodeSelectorSet (sce.selectorSet I)).length).filter fun u ↦
          (encodeSelectorSet (sce.selectorSet I)).getD u false).length
        (q.eval (encInst I).length) = 2 ^ (sce.selectorSet I).card := by
      rw [hcard, cappedPow2_eq_pow hcapI]
    have hsame : searchFromSCEBounded sce q I =
        (List.range (2 ^ (sce.selectorSet I).card)).findSome? fun j ↦
          sce.decoderRaw (I, nthSelectorAssign (encodeSelectorSet (sce.selectorSet I)) j) := by
      unfold searchFromSCEBounded
      dsimp only
      rw [hbound_eq]
      congr 1
      ext j
      rw [map_cappedPow2_eq_nthSelectorAssign (sce.selectorSet I) _ hcapI j]
    rw [hsame]
    have hsc := (searchFromSCE_sound_complete sce hI).2
    unfold searchFromSCE at hsc
    rwa [Option.isSome_map] at hsc

/-- **Trivial zero-selector SCE (`main.tex:389`)**: Any polynomial-time sound and complete
search procedure for a class `C` immediately yields a `SearchSCE` with empty selector set
`S(I) = ∅`. -/
def trivialSearchSCEOfSearch {Inst : Type} {numVars : Inst → ℕ} {encInst : Inst → List Bool}
    {C : Set Inst} {Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop}
    (hnum : ComputableInPolyTime encInst unaryUnit numVars)
    (search : Inst → Option (List Bool))
    (hpoly : ComputableInPolyTime encInst encodeOptBits search)
    (hsound : ∀ I ∈ C, ∀ xs, search I = some xs →
      xs.length = numVars I ∧ Sat I (fun v ↦ xs.getD v.1 false))
    (hcomp : ∀ I ∈ C, search I = none → ¬ ∃ σ, Sat I σ) :
    SearchSCE Inst numVars encInst C Sat where
  selectorSet _ := ∅
  decoderRaw p := search p.1
  selectorSet_polyTime :=
    ((hnum.prodMk (computableInPolyTime_const encInst encodeBool false)).comp
      computableInPolyTime_list_replicate).of_eq fun I ↦ (encodeSelectorSet_empty (numVars I)).symm
  decoder_polyTime :=
    (computableInPolyTime_fst encInst (id : List Bool → List Bool)).comp hpoly
  decoder_some I hI _ xs hxs :=
    ⟨(hsound I hI xs hxs).1, (hsound I hI xs hxs).2,
      fun v ↦ absurd v.2 (Finset.notMem_empty v.1)⟩
  decoder_none I hI _ hnone := fun ⟨σ, hσ, _⟩ ↦ hcomp I hI hnone ⟨σ, hσ⟩

/-- **2-SAT zero-selector SCE (`main.tex:379,389`)**: Implication-graph condensation
(`decTwoSAT` and `solveTwoSAT`) yields a polynomial-time `SearchSCE` for all `TwoSATInstance`s
with `S(Φ) = ∅`. -/
def twoSATSearchSCE :
    SearchSCE TwoSATInstance TwoSATInstance.numVars encodeTwoSAT Set.univ
      (fun Φ σ ↦ ∀ c ∈ Φ.clauses, c.Satisfies σ) :=
  trivialSearchSCEOfSearch
    computableInPolyTime_numVars_twoSAT
    (fun Φ ↦ if decTwoSAT Φ then some (solveTwoSAT Φ) else none)
    (by
      have hsome : ComputableInPolyTime encodeTwoSAT (id : List Bool → List Bool)
          (fun Φ ↦ true :: solveTwoSAT Φ) :=
        ((computableInPolyTime_const encodeTwoSAT encodeBool true).prodMk
          computableInPolyTime_solveTwoSAT).comp computableInPolyTime_list_cons
      have hraw : ComputableInPolyTime encodeTwoSAT (id : List Bool → List Bool)
          (fun Φ ↦ encodeOptBits (if decTwoSAT Φ then some (solveTwoSAT Φ) else none)) :=
        (ComputableInPolyTime.ite computableInPolyTime_decTwoSAT hsome
          (computableInPolyTime_const encodeTwoSAT _ [false])).of_eq fun Φ ↦ by
          split_ifs <;> rfl
      rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
      exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩)
    (fun Φ _ xs hxs ↦ by
      split_ifs at hxs with hdec
      obtain rfl := Option.some.inj hxs
      have hsat : Φ.IsSatisfiable := (decTwoSAT_eq_true_iff Φ).mp hdec
      exact ⟨length_solveTwoSAT Φ, solveTwoSAT_satisfies_of_isSatisfiable hsat⟩)
    (fun Φ _ hnone hsat ↦ by
      split_ifs at hnone with hdec
      have htrue : decTwoSAT Φ = true := (decTwoSAT_eq_true_iff Φ).mpr hsat
      exact hdec htrue)

/-- **Definition 8.2 (`main.tex:391-393`)**: A *parametric safe coordinate exposer* extends a
polynomial-time `SearchSCE` with an equivalence relation `rel I` on assignments (equality for all
solutions, or cluster equivalence for all clusters) so that selector assignments address all
equivalence classes without duplication. -/
structure ParametricSCE (Inst : Type) (numVars : Inst → ℕ) (encInst : Inst → List Bool)
    (C : Set Inst) (Sat : (I : Inst) → (Fin (numVars I) → Bool) → Prop)
    extends SearchSCE Inst numVars encInst C Sat where
  /-- Allowed equivalence relation on solutions (e.g. equality or cluster identity). -/
  rel : (I : Inst) → Setoid (Fin (numVars I) → Bool)
  /-- Surjectivity: every satisfying assignment is equivalent to some decoded selector choice. -/
  addresses_all : ∀ I ∈ C, ∀ σ, Sat I σ →
    ∃ (τ : selectorSet I → Bool) (σ' : Fin (numVars I) → Bool),
      toSearchSCE.decoder I τ = some σ' ∧ (rel I).r σ' σ
  /-- No duplication beyond `rel`: distinct selector assignments map to inequivalent solutions. -/
  no_duplication : ∀ I ∈ C, ∀ (τ₁ τ₂ : selectorSet I → Bool) σ₁ σ₂,
    toSearchSCE.decoder I τ₁ = some σ₁ → toSearchSCE.decoder I τ₂ = some σ₂ →
      (rel I).r σ₁ σ₂ → τ₁ = τ₂

/-- **XORSAT Parametric SCE (`main.tex:392`)**: Executable polynomial-time Gauss–Jordan elimination
yields a computable `ParametricSCE` (with equality as equivalence relation) for all `XorInstance`s
(returning `none` when inconsistent and `some σ` otherwise). -/
def xorsatParametricSCE :
    ParametricSCE XorInstance XorInstance.numVars encodeXor Set.univ
      (fun sys σ ↦ (fun c ↦ boolToZMod2 (σ c)) ∈ sys.toXorSystem.solSet) where
  selectorSet := xorFreeCols
  decoderRaw := xorDecoderRaw
  selectorSet_polyTime := computableInPolyTime_xorFreeCols
  decoder_polyTime := computableInPolyTime_xorDecoderRaw
  decoder_some := fun sys _ τ xs hxs ↦ by
    have h := (xorDecoderRaw_sound_and_recover sys).2.1 τ xs hxs
    refine ⟨h.1, ?_, h.2.2⟩
    rw [mem_toXorSystem_solSet_iff]
    exact h.2.1
  decoder_none := fun sys _ τ hnone ⟨σ, hσ, hτ⟩ ↦ by
    have hcons :
        PaperLib.Computability.binaryGaussJordanConsistent sys.numEqs sys.numVars
          (xorGJState sys) = true := by
      rw [(xorDecoderRaw_sound_and_recover sys).1]
      rw [mem_toXorSystem_solSet_iff] at hσ
      exact ⟨fun c ↦ boolToZMod2 (σ c), hσ⟩
    rw [xorDecoderRaw_eq_none_iff] at hnone
    rw [hnone] at hcons
    exact Bool.false_ne_true hcons
  rel := fun _ ↦ ⟨Eq, ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩⟩
  addresses_all := fun sys _ σ hσ ↦ by
    rw [mem_toXorSystem_solSet_iff] at hσ
    obtain ⟨xs, hxs, hrec⟩ := (xorDecoderRaw_sound_and_recover sys).2.2 σ hσ
    refine ⟨fun v ↦ σ v.1, fun v ↦ xs.getD v.1 false, ?_, ?_⟩
    · simp only [SearchSCE.decoder, hxs, Option.map_some]
    · funext c; exact hrec c
  no_duplication := fun sys _ τ₁ τ₂ σ₁ σ₂ h₁ h₂ heq ↦ by
    unfold SearchSCE.decoder at h₁ h₂
    rcases Option.map_eq_some_iff.mp h₁ with ⟨xs₁, hxs₁, rfl⟩
    rcases Option.map_eq_some_iff.mp h₂ with ⟨xs₂, hxs₂, rfl⟩
    have hv1 := (xorDecoderRaw_sound_and_recover sys).2.1 τ₁ xs₁ hxs₁ |>.2.2
    have hv2 := (xorDecoderRaw_sound_and_recover sys).2.1 τ₂ xs₂ hxs₂ |>.2.2
    funext v
    have hc := congr_fun heq v.1
    rw [← hv1 v, ← hv2 v, hc]

/-- The selector set size of `xorsatParametricSCE` equals `dim(ker A)` (`main.tex:392`). -/
theorem xorsatParametricSCE_selectorSet_card (sys : XorInstance) :
    (xorsatParametricSCE.selectorSet sys).card =
      Module.finrank (ZMod 2) (LinearMap.ker sys.toXorSystem.A.mulVecLin) :=
  xorFreeCols_card_eq_finrank_ker sys

/-- Residual selector decision model induced after applying a preprocessing/decoding procedure:
a finite set `decisions : Finset V` of residual branching coordinates together with the posterior
distribution `μ : PMF Ω`, true coordinate values `val : Ω → V → Bool`, local propagation process
`msg : Ω → V → Option Bool`, and local contestation thresholds `(ρ, ε)`. -/
structure ResidualSelectorModel (V Ω : Type*) where
  /-- Residual selector decisions remaining after preprocessing. -/
  decisions : Finset V
  /-- Posterior distribution over residual executions/solutions. -/
  μ : PMF Ω
  /-- True coordinate values along execution `ω`. -/
  val : Ω → V → Bool
  /-- Local propagation transcript along execution `ω` on decision coordinate `v`. -/
  msg : Ω → V → Option Bool
  /-- Firing-probability threshold `ρ` for local contestation. -/
  ρ : ℝ
  /-- Bias margin `ε` for local contestation. -/
  ε : ℝ

/-- Number of residual selector decisions remaining locally contested (`IsLocallyContested`) after
preprocessing (`main.tex:398-400`). -/
noncomputable def ResidualSelectorModel.contestedCount {V Ω : Type*}
    (M : ResidualSelectorModel V Ω) : ℕ := by
  classical
  exact (M.decisions.filter fun v ↦
    IsLocallyContested M.μ (fun ω ↦ M.val ω v) (fun ω ↦ M.msg ω v) M.ρ M.ε).card

/-- **Definition 8.3 (`main.tex:395-401`)**: Unavoidable contested selector cost `UCSC_A(F)` as the
minimum number of residual selector decisions remaining locally contested across procedures `P ∈ A`
(valued in `ℕ∞` to guard against the empty-class totalization `sInf ∅ = 0`). -/
noncomputable def ucsc {Proc V Ω : Type*} (A : Set Proc)
    (residual : Proc → ResidualSelectorModel V Ω) : ℕ∞ :=
  ⨅ P ∈ A, ((residual P).contestedCount : ℕ∞)

/-- Distributional expected UCSC over a finite instance distribution `D` (`main.tex:402`). -/
noncomputable def expectedUCSC {Inst : Type*} [Fintype Inst]
    (D : PMF Inst) (ucscVal : Inst → ℕ) : ℝ :=
  ∑ F : Inst, (D F).toReal * (ucscVal F : ℝ)

/-- Expanding the allowed preprocessing class `A₁ ⊆ A₂` can only decrease `UCSC`. -/
theorem ucsc_antitone {Proc V Ω : Type*} {A₁ A₂ : Set Proc} (h : A₁ ⊆ A₂)
    (residual : Proc → ResidualSelectorModel V Ω) :
    ucsc A₂ residual ≤ ucsc A₁ residual :=
  biInf_mono h

/-- `UCSC_A(F) = 0` holds iff some allowed procedure `P ∈ A` eliminates all residual locally
contested selector decisions (`main.tex:405`). -/
theorem ucsc_eq_zero_iff {Proc V Ω : Type*} (A : Set Proc)
    (residual : Proc → ResidualSelectorModel V Ω) :
    ucsc A residual = 0 ↔ ∃ P ∈ A, (residual P).contestedCount = 0 := by
  constructor
  · intro h0
    by_contra hnone
    push Not at hnone
    have hge : (1 : ℕ∞) ≤ ucsc A residual := by
      refine le_iInf₂ fun P hP ↦ ?_
      have hpos : 1 ≤ (residual P).contestedCount := Nat.pos_of_ne_zero (hnone P hP)
      exact_mod_cast hpos
    rw [h0] at hge
    exact absurd hge (by decide)
  · rintro ⟨P, hP, h0⟩
    refine le_antisymm ?_ bot_le
    calc
      ucsc A residual ≤ ((residual P).contestedCount : ℕ∞) := iInf₂_le P hP
      _ = 0 := by simp [h0]

/-- Whenever `A` is nonempty, `UCSC_A(F)` is attained by some procedure `P ∈ A`. -/
theorem exists_ucsc_attained {Proc V Ω : Type*} {A : Set Proc} (hA : A.Nonempty)
    (residual : Proc → ResidualSelectorModel V Ω) :
    ∃ P ∈ A, ((residual P).contestedCount : ℕ∞) = ucsc A residual := by
  have : Nonempty A := hA.to_subtype
  obtain ⟨⟨P, hP⟩, hmin⟩ :=
    ENat.exists_eq_iInf (f := fun x : A ↦ ((residual x.1).contestedCount : ℕ∞))
  refine ⟨P, hP, ?_⟩
  rw [hmin, ucsc, iInf_subtype]

/-- Any class `A` containing a procedure with empty residual decision set (`decisions = ∅`, such
as `twoSATSearchSCE` or `trivialSearchSCEOfSearch`) achieves `UCSC = 0` (`main.tex:379,389`). -/
theorem ucsc_eq_zero_of_empty_decisions {Proc V Ω : Type*} (A : Set Proc)
    (residual : Proc → ResidualSelectorModel V Ω)
    (hP : ∃ P ∈ A, (residual P).decisions = ∅) :
    ucsc A residual = 0 := by
  obtain ⟨P, hPA, hdec⟩ := hP
  rw [ucsc_eq_zero_iff]
  refine ⟨P, hPA, ?_⟩
  simp [ResidualSelectorModel.contestedCount, hdec]

/-- Any procedure whose residual free-variable decisions are locally silent under `msg` (as for
XORSAT free coordinates under `xorUnitProp`, Observation 7.1) achieves zero residual contested cost
and therefore `UCSC = 0` (`main.tex:366-368,392`). -/
theorem xorsat_ucsc_zero {Proc V Ω : Type*} (A : Set Proc)
    (residual : Proc → ResidualSelectorModel V Ω)
    (hsilent : ∃ P ∈ A, ∀ v ∈ (residual P).decisions,
      ∀ ω ∈ (residual P).μ.support, (residual P).msg ω v = none) :
    ucsc A residual = 0 := by
  obtain ⟨P, hPA, hs⟩ := hsilent
  rw [ucsc_eq_zero_iff]
  refine ⟨P, hPA, ?_⟩
  classical
  rw [ResidualSelectorModel.contestedCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv
  exact not_isLocallyContested_of_silent (hs v hv) (residual P).ρ (residual P).ε

/-- **3-XORSAT polymorphism (`main.tex:409-411`)**: The 3-XORSAT constraint language
(`Cslib.Logic.PL.CSP.paritySem` at arity `3`) admits the ternary affine/parity polymorphism and
therefore satisfies `Cslib.Logic.PL.CSP.HasSchaeferPolymorphism`. -/
theorem xorsat_hasSchaeferPolymorphism :
    Cslib.Logic.PL.CSP.HasSchaeferPolymorphism (fun _ : Bool ↦ 3)
      Cslib.Logic.PL.CSP.paritySem := by
  right; right; right; right; right
  intro b a ha
  simp only [Cslib.Logic.PL.CSP.booleanRelation, Set.mem_ofPred_eq, List.ofFn_succ, List.ofFn_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Cslib.Logic.PL.CSP.paritySem_three,
    beq_iff_eq] at ha ⊢
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have hpar : ∀ x y z : Bool, Cslib.parity 3 ![x, y, z] = (x ^^ y ^^ z) := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  have hvec : ∀ i : Fin 3, (fun j : Fin 3 ↦ a j i) = ![a 0 i, a 1 i, a 2 i] := by
    intro i; funext j; fin_cases j <;> rfl
  rw [hvec 0, hvec 1, hvec 2, hpar, hpar, hpar]
  have hrearr :
      ((a 0 0 ^^ a 1 0 ^^ a 2 0) ^^ (a 0 1 ^^ a 1 1 ^^ a 2 1) ^^ (a 0 2 ^^ a 1 2 ^^ a 2 2)) =
      ((a 0 0 ^^ a 0 1 ^^ a 0 2) ^^ (a 1 0 ^^ a 1 1 ^^ a 1 2) ^^ (a 2 0 ^^ a 2 1 ^^ a 2 2)) := by
    apply zmod2EquivBool.symm.injective
    change boolToZMod2 _ = boolToZMod2 _
    simp only [boolToZMod2_xor]
    ring
  rw [hrearr, h0, h1, h2]
  cases b <;> rfl

/-- The full 3-SAT Boolean constraint language indexed by all `8` clause sign patterns
`p : Fin 3 → Bool`: a tuple `bits` satisfies clause `p` iff at least one coordinate matches `p`. -/
def threeSATSem (p : Fin 3 → Bool) (bits : List Bool) : Bool :=
  match bits with
  | [b₀, b₁, b₂] => (b₀ == p 0) || (b₁ == p 1) || (b₂ == p 2)
  | _ => false

/-- **Full 3-SAT lacks all six Schaefer polymorphisms (`main.tex:411`)**: the algebraic signature
of the normal-form barrier separating 3-SAT from tractable Schaefer languages. -/
theorem threeSAT_not_hasSchaeferPolymorphism :
    ¬ Cslib.Logic.PL.CSP.HasSchaeferPolymorphism (fun _ : Fin 3 → Bool ↦ 3) threeSATSem := by
  rintro (h0 | h1 | hand | hor | hmaj | hpar)
  · have h := h0 (fun _ ↦ true) (fun _ _ ↦ true) (fun _ ↦ by
      simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem])
    simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · have h := h1 (fun _ ↦ false) (fun _ _ ↦ false) (fun _ ↦ by
      simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem])
    simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · let a : Fin 2 → Fin 3 → Bool := ![![true, false, false], ![false, true, false]]
    have ha : ∀ j, a j ∈ Cslib.Logic.PL.CSP.booleanRelation
        (fun _ ↦ 3) threeSATSem (fun _ ↦ true) :=
      fun j ↦ by fin_cases j <;> simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem]
    have h := hand (fun _ ↦ true) a ha
    simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · let a : Fin 2 → Fin 3 → Bool := ![![false, true, true], ![true, false, true]]
    have ha : ∀ j, a j ∈ Cslib.Logic.PL.CSP.booleanRelation
        (fun _ ↦ 3) threeSATSem (fun _ ↦ false) :=
      fun j ↦ by fin_cases j <;> simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem]
    have h := hor (fun _ ↦ false) a ha
    simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · let a : Fin 3 → Fin 3 → Bool :=
      ![![true, false, false], ![false, true, false], ![false, false, true]]
    have ha : ∀ j, a j ∈ Cslib.Logic.PL.CSP.booleanRelation
        (fun _ ↦ 3) threeSATSem (fun _ ↦ true) :=
      fun j ↦ by fin_cases j <;> simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem]
    have h := hmaj (fun _ ↦ true) a ha
    have hval : (fun i : Fin 3 ↦ Cslib.majority 3 (fun j ↦ a j i)) = fun _ ↦ false := by
      funext i; fin_cases i <;> decide
    rw [hval] at h
    simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h
  · let a : Fin 3 → Fin 3 → Bool :=
      ![![true, false, false], ![false, true, false], ![true, true, false]]
    have ha : ∀ j, a j ∈ Cslib.Logic.PL.CSP.booleanRelation
        (fun _ ↦ 3) threeSATSem (fun _ ↦ true) :=
      fun j ↦ by fin_cases j <;> simp [a, Cslib.Logic.PL.CSP.booleanRelation, threeSATSem]
    have h := hpar (fun _ ↦ true) a ha
    have hval : (fun i : Fin 3 ↦ Cslib.parity 3 (fun j ↦ a j i)) = fun _ ↦ false := by
      funext i; fin_cases i <;> decide
    rw [hval] at h
    simp [Cslib.Logic.PL.CSP.booleanRelation, threeSATSem] at h

end SafeCoordinateExposersAndUCSC

end Papers.arxiv_2606_16063
